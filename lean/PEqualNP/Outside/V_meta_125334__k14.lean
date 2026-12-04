import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125334__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α → α → Finset α) (uop:α → Finset α) (goal:α)
def build:ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))
def reachAv:ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)
def stepOk (A:Finset α) (z:α):Prop:=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def liveStep (s:Finset α) (z:α) (s':Finset α):Prop:=
  ∃ A rest:Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace:List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'
variable {bop uop goal}
theorem build_mono {k n:ℕ} {av:Finset α} (h:build bop uop goal k av) (hle:k ≤ n) :
    build bop uop goal n av:=by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem build_subset {k:ℕ} {av1 av2:Finset α} (h:build bop uop goal k av1) (hsub:av1 ⊆ av2) :
    build bop uop goal k av2:=by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u:ℕ} {av0 av1 av2:Finset α}
    (h:reachAv bop uop u av0 av1) (hsub:av2 ⊆ av1):reachAv bop uop u av0 av2:=by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_build {u m:ℕ} {av0 av:Finset α}
    (hr:reachAv bop uop u av0 av) (hb:build bop uop goal m av) :
    build bop uop goal (u + m) av0:=by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem reachAv_snoc_noop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av:=Or.inl h
theorem reachAv_snoc_bop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (hab:a ≠ b) (hz:z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem reachAv_snoc_uop {u:ℕ} {av0 av:Finset α} (h:reachAv bop uop u av0 av)
    {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av):=by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u:ℕ} {av0 s s':Finset α} {z:α}
    (hr:reachAv bop uop u av0 s) (hs:liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s':=by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub:rest ⊆ s:=hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    have hb:b ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha:a ∈ s:=hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k:ℕ} {av:Finset α} (h:build bop uop goal k av) :
    ∃ zs:List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s:=by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩:=ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:=({a, b}:Finset α) ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩:=ih tail
      by_cases sub:t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem:z ∈ t:=by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout:z ∉ av:=fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:=t.erase z
        have hrest:rest ⊆ av:=by
          intro u hu; have hu':=Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s:Finset α:={a} ∪ rest
        have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb:=ih htl
    have hsub:insert z rest ⊆ insert z s:=Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)
theorem liveTrace_card {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop:∀ a, ∀ z ∈ uop a, D z → D a)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s):∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩:=ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTrace_tight (D:α → Prop) (hd:D goal)
    (hbop:∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs:List α} {s:Finset α} (h:liveTrace bop uop goal zs s) (hc:s.card = zs.length + 1) :
    ∃ w ∈ s, D w:=by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (Finset.mem_union_right _ hm)
    have ht:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:=Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1:=Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard':(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩:=ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ) (goal:ℕ)
def liveStepPor (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop:=
  ∃ A rest:Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor:ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s:=by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2:Finset ℕ} {z1 z2:ℕ}
    (h1:liveStep bop uop s0 z1 s1) (h2:liveStep bop uop s1 z2 s2)
    (hnot:¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2):=by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne:z1 ≠ z2:=fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond:¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):=fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2:z1 ∉ A2:=fun hm => hcond (Or.inr (Or.inl hm))
  have hlt:z2 < z1:=by
    have hle:z2 ≤ z1:=Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2:z1 ∈ r2:=by
    have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q:=r2.erase z1
  have hz1_nQ:z1 ∉ Q:=Finset.notMem_erase z1 r2
  have hr2_eq:r2 = insert z1 Q:=(Finset.insert_erase hz1_r2).symm
  have hz1_nr1:z1 ∉ r1:=fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq:r1 = A2 ∪ Q:=by
    ext x
    have hmem:x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):=by
      have:insert z1 r1 = A2 ∪ insert z1 Q:=by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx:x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0:z2 ∈ s0
  · left
    have hz2_nr1:z2 ∉ r1:=fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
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
def listLex:List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl:∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx:List ℕ) {xs ys:List ℕ} (h:listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):=by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min:∀ (t:ℕ) (P:List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs:=by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx:xs = []:=List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd:∃ a:ℕ, ∃ tl:List ℕ, tl.length = t ∧ P (a :: tl):=by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0:=Nat.find hex_hd
    have ha0:∃ tl:List ℕ, tl.length = t ∧ P (a0 :: tl):=Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩:=ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop:ℕ → ℕ → Finset ℕ) (uop:ℕ → Finset ℕ):List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q:List ℕ} {s0 s1 s2:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p:List ℕ} {s0 s1 s2:Finset ℕ} {z:ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2:=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q:List ℕ} {s0 s1:Finset ℕ}
    (h1:traceReach bop uop p s0 s1) (h2:liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0:=by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p:List ℕ} {av0 s0 s:Finset ℕ}
    (hsub:s0 ⊆ av0) (h:traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s:=by
  have h0:reachAv bop uop 0 av0 s0:=hsub
  have go:∀ (p:List ℕ) (u:ℕ) (s1 s2:Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2:=by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr':=liveStep_reachAv hr hst
      have res:=ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
    (hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex:∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx:List ℕ) (pfx:List ℕ) (s:Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:=by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2:liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:=by
      cases hpeq:pfx.reverse with
      | nil =>
        have hp:pfx = []:=List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp:pfx = prev_rev.reverse ++ [z1]:=by
          have:=congrArg List.reverse hpeq; simpa using this
        have hlast:pfx.getLastD 0 = z1:=by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit:∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s:=by
          rw [hp] at hreach
          have go:∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s:=by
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
              obtain ⟨s_prev, htr_p, hst1⟩:=ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩:=hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av:reachAv bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short:liveTrace bop uop goal (z1 :: sfx) s':=⟨s_next, hst_short, htr_tl⟩
          have hb_tl:build bop uop goal (1 + sfx.length) s':=by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all:build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩:=compress_trace hb_all
          have hlt_t:zs'.length < t:=by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:=prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys:liveTrace bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys:ys.length = t:=by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex:listLex ys full_zs:=by
            have heq:full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):=by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach':traceReach bop uop (pfx ++ [z2]) s0 s_next:=traceReach_snoc hreach hst2
    have heq':(pfx ++ [z2]) ++ sfx = full_zs:=by simpa [List.append_assoc] using heq_full
    have hlast':(pfx ++ [z2]).getLastD 0 = z2:=by simp
    have htl_por:=ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem exists_min_por {k:ℕ} {av0:Finset ℕ} (h:build bop uop goal k av0) :
    ∃ zs:List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s:=by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩:=compress_trace h
  have hex:∃ t:ℕ, ∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t:=Nat.find hex
  have ht_le:t ≤ k:=le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec:∃ zs:List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s:=Nat.find_spec hex
  have hmin_len:∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s:=by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩:=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor:=suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem all_first {β:Type} (L:List β) (f:β → Bool) (c:ℕ)
    (h1:(L.take c).all f = true) (h2:(L.drop c).all f = true):L.all f = true:=by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β:Type} (L:List β) (f:β → Bool) (s c:ℕ)
    (h1:((L.drop s).take c).all f = true) (h2:(L.drop (s + c)).all f = true) :
    (L.drop s).all f = true:=by
  have h2':((L.drop s).drop c).all f = true:=by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β:Type} (L:List α) (g:α → β) (f:β → Bool)
    (h:(L.map g).all f = true):L.all (fun x => f (g x)) = true:=by
  simpa [List.all_map] using h
theorem Nz {α:Type} {P:α → Prop}:∀ x ∈ ([]:List α), P x:=fun _ h => nomatch h
theorem ball_cons {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α:Type} {f:α → ℕ} {goal:ℕ} {ws:List α}
    (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal:=by
  have hc:=List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (hab:a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):=by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩:=List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩:=ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b:ℕ):Nat.land a b = a &&& b:=rfl
lemma lor_eq (a b:ℕ):Nat.lor a b = a ||| b:=rfl
lemma xor_eq (a b:ℕ):Nat.xor a b = a ^^^ b:=rfl
theorem brec {α:Type} (f t:α) (c:Bool) :
    (Bool.rec (motive:=fun _ => α) f t c) = if c = true then t else f:=by
  cases c <;> rfl
def laneVal (x l:ℕ):ℕ:=(x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l:ℕ):laneVal x l = (x / 64 ^ l) % 64:=by
  unfold laneVal
  have h63:(63:ℕ) = 2 ^ 6 - 1:=by decide
  have h64:(64:ℕ) ^ l = 2 ^ (6 * l):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x:ℕ):laneVal x 0 = x % 64:=by rw [laneVal_eq]; simp
lemma laneVal_succ (x l:ℕ):laneVal x (l + 1) = laneVal (x / 64) l:=by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l:ℕ):laneVal x l < 64:=by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l:ℕ} (hx:x < 64 ^ L) (hl:L ≤ l):laneVal x l = 0:=by
  rw [laneVal_eq]
  have hle:64 ^ L ≤ 64 ^ l:=Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l:ℕ):laneVal (x &&& y) l = laneVal x l &&& laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l:ℕ):laneVal (x ||| y) l = laneVal x l ||| laneVal y l:=by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63:ℕ).testBit r <;> rfl
lemma laneVal_add_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0:x % 64 + y % 64 < 64:=by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64:=fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hdiv:(x + y) / 64 = x / 64 + y / 64:=by omega
    have hmod:(x + y) % 64 = x % 64 + y % 64:=by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have:64 ^ (L + 1) = 64 * 64 ^ L:=by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed:∀ (L x y:ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l:=by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0:x = 0:=by simp at hx; omega
    have hy0:y = 0:=by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy':y / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0:y % 64 ≤ x % 64:=by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail:∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l:=fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
    have hge_div:y / 64 ≤ x / 64:=by
      by_contra hlt
      have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
      have:∀ (k a b:ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a:=by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha':a / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb':b / 64 < 64 ^ k:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd:b % 64 ≤ a % 64:=by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv:(x - y) / 64 = x / 64 - y / 64:=by omega
    have hmod:(x - y) % 64 = x % 64 - y % 64:=by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def pkG:ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * pkG L
def packedBInit (K:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L:ℕ):pkG L < 64 ^ L:=by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold pkG; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l:ℕ) (hl:l < L):laneVal (pkG L) l = 32:=by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold pkG
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv:(32 + 64 * pkG L) / 64 = pkG L:=by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff:∀ (L x:ℕ), x < 64 ^ L →
    (x &&& pkG L = pkG L ↔ ∀ l < L, 32 ≤ laneVal x l):=by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0:x = 0:=by simp at hx; omega
    subst hx0; simp [pkG]
  | succ L ih =>
    intro x hx
    have hx':x / 64 < 64 ^ L:=Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit:∀ a b:ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):=by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr:r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64:(64:ℕ) = 2 ^ 6:=by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr:r < 6
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have h1:=congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64:(64:ℕ) = 2 ^ 6:=by decide
          have hr':r = (r - 6) + 6:=by omega
          have h1:=congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold pkG
    have hm:(32 + 64 * pkG L) % 64 = 32:=by omega
    have hd:(32 + 64 * pkG L) / 64 = pkG L:=by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32:∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v):=by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K:ℕ) (Lz:List (ℕ × ℕ))
    (hK:K ≤ 30) (hLb:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K Lz < 64 ^ Lz.length ∧
    ∀ l < Lz.length, laneVal (packedBInit K Lz) l = 32 + K - (Lz.getD l (0, 0)).2:=by
  induction Lz with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp:=hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩:=ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval:32 + K - p.2 < 64:=by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv:((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest:=by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L:ℕ} (hx:x < 64 ^ L):x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):=by
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):=by
  rcases (by omega:aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega:ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega:ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega:bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:=by
  rcases (by omega:u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega:v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega:x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega:y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L:ℕ} (hx:x < 64 ^ L) (hy:y < 64 ^ L):x ||| y < 64 ^ L:=by
  have h64:(64:ℕ) ^ L = 2 ^ (6 * L):=by
    have:(64:ℕ) = 2 ^ 6:=by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b:ℕ):Finset ℕ:=({a &&& b, a ||| b}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a:ℕ):Finset ℕ:=({M ^^^ a}:Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b:ℕ):bopM M a b = bopM M b a:=by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b:ℕ):(a &&& b) &&& M = (a &&& M) &&& (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b:ℕ):(a ||| b) &&& M = (a &&& M) ||| (b &&& M):=by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M':ℕ} (hsub:M' &&& M = M') (a:ℕ):(M ^^^ a) &&& M' = M' ^^^ (a &&& M'):=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x:ℕ} (h:x &&& M = x):x &&& M = x:=h
lemma lor_M_of_sub {M x:ℕ} (h:x &&& M = x):x ||| M = M:=by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:=congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hb:inAvailM M' av (b &&& M'))
    (hz:z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0:z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1:z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he:a &&& M' = b &&& M'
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
          · by_cases he:a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M':ℕ} (hsub:M' &&& M = M') (av:Finset ℕ) {a z:ℕ}
    (ha:inAvailM M' av (a &&& M')) (hz:z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a'):=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0:M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1:M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w:ℕ):Bool:=decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w:ℕ):isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):=by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' Tz:ℕ} (hsub:M' &&& M = M')
    (ht0:Tz &&& M' ≠ 0) (ht1:Tz &&& M' ≠ M') :
    ∀ (zs:List ℕ) (s:Finset ℕ) (av:Finset ℕ),
      liveTrace (bopM M) (uopM M) Tz zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (Tz &&& M') m av:=by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {Tz} at htr; subst htr
    have hnf:isFlatOn M' Tz = false:=by
      cases h:isFlatOn M' Tz
      · rfl
      · rcases (isFlatOn_iff M' Tz).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc:({Tz}:Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅:=by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv Tz (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest:∀ w ∈ rest, inAvailM M' av (w &&& M'):=fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem:b ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hb_inv:=hinv b hb_mem
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
        rw [hs, Finset.filter_union]
        have hu:=Finset.card_union_le (({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair:(({a, b}:Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0):=by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0):=by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat:isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true:=by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv:isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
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
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa:isFlatOn M' a <;> cases hfb:isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:=hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩:=htriv
        have hfa':isFlatOn M' a = false:=Bool.eq_false_iff.mpr hfa
        have hfb':isFlatOn M' b = false:=Bool.eq_false_iff.mpr hfb
        have hfz':isFlatOn M' z = false:=Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem:a ∈ s:=hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:=hinv a ha_mem
      have hzeq:z = M ^^^ a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq:isFlatOn M' z = isFlatOn M' a:=by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:=congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:=congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s:(s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu:=Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s':((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0):=by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa:isFlatOn M' a = true
      · have hz_in:inAvailM M' av (z &&& M'):=by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' av (w &&& M'):=fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv':∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M'):=by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩:=ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc:List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l:List Bool) (i:ℕ):(enc l).testBit i = l.getD i false:=by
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
def loOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.1)
def hiOf (Pz:List (ℕ × ℕ)) (w:ℕ):ℕ:=enc (Pz.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α:Type} (l:List α) (f:α → Bool) (r:ℕ) :
    (l.map f).getD r false = if h:r < l.length then f l[r] else false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (loOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].1 else false:=by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (Pz:List (ℕ × ℕ)) (w r:ℕ) :
    (hiOf Pz w).testBit r = if h:r < Pz.length then w.testBit Pz[r].2 else false:=by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a &&& b) = loOf Pz a &&& loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):loOf Pz (a ||| b) = loOf Pz a ||| loOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a &&& b) = hiOf Pz a &&& hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (Pz:List (ℕ × ℕ)) (a b:ℕ):hiOf Pz (a ||| b) = hiOf Pz a ||| hiOf Pz b:=by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz, M.testBit pq.1 = true) (a:ℕ) :
    loOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ loOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr:r < Pz.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M:ℕ} {Pz:List (ℕ × ℕ)} (hM:∀ pq ∈ Pz, M.testBit pq.2 = true) (a:ℕ) :
    hiOf Pz (M ^^^ a) = (2 ^ Pz.length - 1) ^^^ hiOf Pz a:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr:r < Pz.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M Tz:ℕ) (cells:List ℕ):List (ℕ × ℕ):=
  (cells.filter fun b => M.testBit b && Tz.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !Tz.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M Tz:ℕ) (cells:List ℕ) :
    ∀ pq ∈ mkPairs M Tz cells,
      M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W:Type:=((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w:W):ℕ:=w.1.1.1
abbrev W.lo (w:W):ℕ:=w.1.1.2
abbrev W.hi (w:W):ℕ:=w.1.2.1
abbrev W.s0 (w:W):ℕ:=w.1.2.2
abbrev W.s1 (w:W):ℕ:=w.2.1.1
abbrev W.a (w:W):ℕ:=w.2.1.2
abbrev W.b (w:W):ℕ:=w.2.2.1
abbrev W.c (w:W):ℕ:=w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7:ℕ)
theorem W.tt_mk:W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0:=rfl
theorem W.lo_mk:W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1:=rfl
theorem W.hi_mk:W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2:=rfl
theorem W.s0_mk:W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3:=rfl
theorem W.s1_mk:W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4:=rfl
theorem W.a_mk:W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5:=rfl
theorem W.b_mk:W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6:=rfl
theorem W.c_mk:W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7:=rfl
end Wmk
abbrev St:Type:=ℕ × ℕ × List W
abbrev St.ls (s:St):ℕ:=s.1
abbrev St.pz (s:St):ℕ:=s.2.1
abbrev St.ws (s:St):List W:=s.2.2
section FastEval
def st (n:ℕ) (f:ℕ → Bool):Bool:=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α:Type} (n:ℕ) (f:ℕ → α):α:=
  Nat.rec (motive:=fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n:ℕ) (f:ℕ → Bool):st n f = f n:=by cases n <;> rfl
theorem stT_eq {α:Type} (n:ℕ) (f:ℕ → α):stT n f = f n:=by cases n <;> rfl
def orB (x y:Bool):Bool:=Bool.rec (motive:=fun _ => Bool) y true x
theorem orB_eq (x y:Bool):orB x y = (x || y):=by cases x <;> rfl
def porOk (ls a b s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s:ℕ):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s):porOk ls a b s = true:=by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s:ℕ) (h:ls = 0 ∨ ls = a ∨ ls < s):porOk1 ls a s = true:=by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble:Nat.ble s ls = false:=by
      cases hb:Nat.ble s ls
      · rfl
      · have:=Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d:Bool) (w:W):ℕ:=Bool.rec (motive:=fun _ => ℕ) w.s0 w.s1 d
def ncuts (d:Bool) (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d:Bool):ncuts d [] = 0:=rfl
theorem ncuts_cons (d:Bool) (w:W) (ws:List W):ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws:=rfl
theorem ncuts_append (d:Bool) (l1 l2:List W):ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:=by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d:Bool) (ws:List W) (r:ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r):=by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (mQ:ℕ) (ws:List W):ℕ → ℕ → Bool:=
  List.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) mQ)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:=fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:=fun _ => Bool)
               (Bool.rec (motive:=fun _ => Bool)
                 (orB
                   (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                   (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ)))
                 (Bool.rec (motive:=fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) mQ))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:=fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) mQ))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) mQ))))
    ws
def disjPair (mQ:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool) (disjPairGo mQ ws 0 0) true (Nat.beq (ncuts false ws) mQ)
def memW (z:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive:=fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z:ℕ) (ws:List W):memW z ws = (ws.map W.tt).contains z:=by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive:=fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq:Nat.beq z x.tt = (z == x.tt):=rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z:ℕ) (ws:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool)
      (Bool.rec (motive:=fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z:ℕ} {ws:List W} (h0:z ≠ 0) (h1:z ≠ cell) (hm:z ∉ ws.map W.tt) :
    isFreshW cell z ws = true:=by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0:Nat.beq z 0 = false:=by
    cases h:Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1:Nat.beq z cell = false:=by
    cases h:Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm:(ws.map W.tt).contains z = false:=by
    cases h:(ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc:List W) (k:List W → Bool):Bool:=
  List.rec (motive:=fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs:List W):∀ acc k, revK xs acc k = k (xs.reverse ++ acc):=by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (Tz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool) (Nat.beq a.tt Tz) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (Tz:ℕ) (ws:List W):isGoalW Tz ws = (ws.map W.tt == [Tz]):=by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) Tz) (Nat.beq (Nat.lor a.tt b.tt) Tz))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (cell Tz Uz:ℕ) (ws:List W):Bool:=
  List.rec (motive:=fun _ => Bool) false
    (fun a t _ => List.rec (motive:=fun _ => Bool)
      (orB (Nat.beq a.tt Tz) (Nat.beq a.tt Uz))
      (fun b t2 _ => List.rec (motive:=fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt Tz)
           (orB (Nat.beq b.tt Tz)
           (orB (Nat.beq ab Tz)
           (orB (Nat.beq aob Tz)
           (orB (Nat.beq ab Uz)
           (orB (Nat.beq aob Uz)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) Tz)
                (orB (Nat.beq (Nat.lor na b.tt) Tz)
                (orB (Nat.beq (Nat.land a.tt nb) Tz)
                     (Nat.beq (Nat.lor a.tt nb) Tz))))))))))
        (fun c t3 _ => List.rec (motive:=fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt Tz)
             (orB (Nat.beq b.tt Tz)
             (orB (Nat.beq c.tt Tz)
             (orB (Nat.beq (Nat.land ab c.tt) Tz)
             (orB (Nat.beq (Nat.lor aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor ab c.tt) Tz)
             (orB (Nat.beq (Nat.land aob c.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) Tz)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) Tz)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) Tz)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws:List W):lenW ws = ws.length:=by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls z:ℕ) (c:List W):Bool:=
  Bool.rec (motive:=fun _ => Bool)
    (Bool.rec (motive:=fun _ => Bool) (next ls z c) (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (disjPair mQ c)) chkS)
    (Bool.rec (motive:=fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) mQ))
    chkT
def bOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt x y zc pz0:ℕ):Bool:=
  (st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ false (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) mQ))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive:=fun _ => Bool) false
              (Bool.rec (motive:=fun _ => Bool) false
                (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) mQ))
              (Nat.beq (Nat.land pzb Gz) Gz))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))))
def bOneL (cell mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) (tt:ℕ):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (bOneG mQ Gz d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def bOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool):Bool:=
  st (Bool.rec (motive:=fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (bOneL cell mQ Gz d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (sa:ℕ) (pre:List W) (rem mid:List W) (pmCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:=fun _ => Bool)
          (Bool.rec (motive:=fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOneG (mQ Gz:ℕ) (d:Bool) (maxNext sz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (a:W) (preCut:ℕ) (pre post:List W) (tt pz0:ℕ):Bool:=
  (st (Nat.xor mQ a.lo) fun zlo =>
   st (Nat.xor mQ a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:=fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive:=fun _ => Bool) false
          (Bool.rec (motive:=fun _ => Bool) false
            (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ mQ))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:=fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:=fun _ => Bool) false
              (callChk mQ (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:=fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza Gz) Gz))
          (Nat.ble (Nat.succ sz) maxNext)))
def uOneL (cell mQ Gz:ℕ) (d:Bool) (maxNext sz pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W) (tt:ℕ):Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:=fun _ => Bool) false
      (Bool.rec (motive:=fun _ => Bool) false
        (uOneG mQ Gz d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 Gz) Gz)
def uOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (a:W) (preCut:ℕ) (pre post:List W):Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:=fun _ => Bool) false
      (uOneL cell mQ Gz d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)
def uAux (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool) (ws:List W)
    (rem pre:List W) (preCut:ℕ):Bool:=
  List.rec (motive:=fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:=fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (cell Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (ws:List W):Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW Tz ws)
        (Bool.rec (motive:=fun _ => Bool)
          (orB (bOuter cell mQ Gz true maxNext sz ls pz next ws ws [] 0)
               (uAux cell mQ Gz true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:=fun _ => Bool) false (bOuter cell mQ Gz false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) mQ))
          (Nat.beq sz (Nat.succ maxNext)))
def noptF (cell Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell Tz Uz ws)
            (fun k2 _ => stepF cell Tz mQ Gz (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post:List W):List W:=pre.reverse ++ (mid.reverse ++ post)
def keepChk (mQ:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List W):List St:=
  if chkT then (if Nat.beq (ncuts false c) mQ then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair mQ c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (mQ:ℕ) (chkT chkS:Bool) (next:ℕ → ℕ → List W → Bool) (ls pz:ℕ) (c:List W) :
    callChk mQ chkT chkS next ls pz c = (keepChk mQ chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws):=by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) mQ <;> cases disjPair mQ c <;> simp
def kidsBOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W)
    (a b:W) (sa sb pmCut:ℕ) (r post:List W) (isOr:Bool):List St:=
  let tt:=if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:=if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:=if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:=Nat.lor x y
  let pz0:=Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:=if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:=Nat.xor zlo zhi
  let zs0:=Nat.land zlo zs1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ mQ then keepChk mQ false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza Gz) Gz && Nat.beq (Nat.lor baseZ sa) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:=Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb Gz) Gz && Nat.beq (Nat.lor baseZ sb) mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:=Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb:=wsep d b
    let r:=rOfW pre mid post
    kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa:=wsep d a
    kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell mQ Gz d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W) (a:W) (preCut:ℕ) (r post:List W):List St:=
  let tt:=Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:=Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 Gz) Gz then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:=Nat.xor mQ a.lo
  let zhi:=Nat.xor mQ a.hi
  let zs0:=Nat.land a.hi a.s1
  let nw:W:=⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ:=Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ mQ
   then keepChk mQ (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:=Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza Gz) Gz
   then keepChk mQ (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (ws:List W):List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell mQ Gz d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def kidsL (cell mQ Gz:ℕ) (nk:ℕ) (st0:St):List St:=
  let sz:=lenW st0.ws
  let maxNext:=Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) mQ then kidsBOuter cell mQ Gz false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell mQ Gz true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma if_bool_any {α:Type} (c:Bool) (l:List α) (f:α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):=by
  cases c <;> simp
theorem bOne_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a b:W) (sa sb pmCut:ℕ) (pre mid post:List W) (isOr:Bool) :
    bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) Gz) Gz
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (sa:ℕ) (pre:List W) :
    ∀ rem mid pmCut,
      bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell mQ Gz d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:=fun _ => Bool)
        (Bool.rec (motive:=fun _ => Bool) (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell mQ Gz d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell mQ Gz d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      bOuter cell mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:=fun _ => Bool)
        (bOuter cell mQ Gz d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell mQ Gz d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell mQ Gz d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) (a:W) (preCut:ℕ) (pre post:List W) :
    uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws):=by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd:∀ (b1:Bool) (c:Bool), (if b1 = true then c else false) = (b1 && c):=by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) Gz) Gz
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]
theorem uAux_eq (cell mQ Gz:ℕ) (d:Bool) (maxNext sz ls pz:ℕ) (next:ℕ → ℕ → List W → Bool)
    (ws:List W) :
    ∀ rem pre preCut,
      uAux cell mQ Gz d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell mQ Gz d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws):=by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:=fun _ => Bool)
      (uAux cell mQ Gz d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell mQ Gz d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell mQ Gz d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell Tz mQ Gz:ℕ) (nk:ℕ) (next:ℕ → ℕ → List W → Bool) (st0:St) :
    stepF cell Tz mQ Gz nk next st0.ls st0.pz st0.ws =
      (isGoalW Tz st0.ws || (kidsL cell mQ Gz nk st0).any (fun s => next s.ls s.pz s.ws)):=by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) mQ <;> simp
theorem expand_refute (cell Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ Gz (k + 2))).all
      (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell Tz mQ Gz (k + 2) (noptF cell Tz Uz mQ Gz (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng:isGoalW Tz s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ Gz (k + 2) s).any (fun c => noptF cell Tz Uz mQ Gz (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ Gz (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
def sumC (ws:List W):ℕ:=
  List.rec (motive:=fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (mQ Gz Iz k:ℕ) (l:List W):Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub Iz (sumC l)) Gz) Gz &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) mQ &&
  (if Nat.beq l.length k then disjPair mQ l else true)
end FastEval
section Soundness
def bitLane (x L:ℕ) (P:ℕ → Prop):Prop:=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
def WWF (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Prop:=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf Pz w.tt) ∧ (w.hi = hiOf Pz w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = 0) ∧
  bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {w:W}
theorem WWF.sub (h:WWF M Pz Lz w):w.tt &&& M = w.tt:=h.1
theorem WWF.hlo (h:WWF M Pz Lz w):w.lo = loOf Pz w.tt:=h.2.1
theorem WWF.hhi (h:WWF M Pz Lz w):w.hi = hiOf Pz w.tt:=h.2.2.1
theorem WWF.hs1 (h:WWF M Pz Lz w):w.s1 = w.lo ^^^ w.hi:=h.2.2.2.1
theorem WWF.hs0 (h:WWF M Pz Lz w):w.s0 = w.lo &&& w.s1:=h.2.2.2.2.1
theorem WWF.ha (h:WWF M Pz Lz w):bitLane w.a Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = 0):=h.2.2.2.2.2.1
theorem WWF.hb (h:WWF M Pz Lz w):bitLane w.b Lz.length (fun l => w.tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1):=h.2.2.2.2.2.2.1
theorem WWF.hc (h:WWF M Pz Lz w):w.c = w.a ||| w.b:=h.2.2.2.2.2.2.2
end WWFacc
lemma WWF_c_bitLane {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) :
    bitLane w.c Lz.length (fun l => isFlatOn (Lz.getD l (0, 0)).1 w.tt = true):=by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩:=hw.ha.2 l hl
  have ⟨hb1, hbP⟩:=hw.hb.2 l hl
  obtain ⟨h1, h2⟩:=bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s0.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 && !w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    (w.hi &&& w.s1).testBit r = if h:r < Pz.length then (!w.tt.testBit Pz[r].1 && w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (hw:WWF M Pz Lz w) (r:ℕ) :
    w.s1.testBit r = if h:r < Pz.length then (w.tt.testBit Pz[r].1 != w.tt.testBit Pz[r].2) else false:=by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit Pz[r].1 <;> cases w.tt.testBit Pz[r].2 <;> rfl
  · rfl
lemma WWF_and {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt &&& b.tt
    let lo:=a.lo &&& b.lo
    let hi:=a.hi &&& b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a ||| b.a
    let xb:=a.b &&& b.b
    WWF M Pz Lz ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) :
    let tt:=a.tt ||| b.tt
    let lo:=a.lo ||| b.lo
    let hi:=a.hi ||| b.hi
    let s1:=lo ^^^ hi
    let s0:=lo &&& s1
    let xa:=a.a &&& b.a
    let xb:=a.b ||| b.b
    WWF M Pz Lz ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩:=ha.ha.2 l hl; have ⟨v1, vP⟩:=hb.ha.2 l hl
    obtain ⟨h1, h2⟩:=bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩:=ha.hb.2 l hl; have ⟨v1, vP⟩:=hb.hb.2 l hl
    obtain ⟨h1, h2⟩:=bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a:W}
    (hM_p:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub:∀ p ∈ Lz, p.1 &&& M = p.1)
    (ha:WWF M Pz Lz a) :
    let mQ:=2 ^ Pz.length - 1
    let lo:=mQ ^^^ a.lo
    let hi:=mQ ^^^ a.hi
    WWF M Pz Lz ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:=by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub:=congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ Pz.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr:r < Pz.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit Pz[r].1 <;> cases a.tt.testBit Pz[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩:=ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {a b:W}
    (ha:WWF M Pz Lz a) (hb:WWF M Pz Lz b) (isOr:Bool) :
    ∀ l < Lz.length,
      let za:=if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:=za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l:=by
  intro l hl
  have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
  have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q:ℕ) (hp:M.testBit p = true) (hq:M.testBit q = true)
    (a z:ℕ) (hz:z ∈ uopM M a) (hd:z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:=by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z:ℕ) (hz:z ∈ bopM M a b)
    (hd:z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):=by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {zs:List ℕ} {ws:List W} (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ Pz.length - 1:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 ≠ Tz.testBit Pz[r].2:=by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩:=liveTrace_separates (fun w => w.testBit Pz[r].1 ≠ w.testBit Pz[r].2)
      hgd (bopM_sep M Pz[r].1 Pz[r].2) (uopM_sep M Pz[r].1 Pz[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k + 1) :
    ncuts false ws = 2 ^ Pz.length - 1:=by
  have hcard_le:=liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq:zs.length = k:=by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr:=hp _ (List.getElem_mem hr)
    have hgd:Tz.testBit Pz[r].1 = true ∧ Tz.testBit Pz[r].2 = false:=⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
      hgd (bopM_mon M Pz[r].1 Pz[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1:ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M Tz:ℕ} {Pz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false) :
    ∀ (zs:List ℕ) (s:Finset ℕ), liveTrace (bopM M) (uopM M) Tz zs s → s.card = zs.length →
    ∃ R S:Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr:r < Pz.length),
        (∃ w ∈ R, w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false) ∨
        (∃ w ∈ S, w.testBit Pz[r].1 = false ∧ w.testBit Pz[r].2 = true):=by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {Tz} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:=liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':s = insert a (insert b rest):=by rw [hs]; ext x; simp
      by_cases hreuse:a ∈ rest ∨ b ∈ rest
      · have hrc:rest.card ≥ zs.length:=by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have:=Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:=Finset.card_insert_le a rest; omega
        have ht_eq:(insert z rest).card = zs.length + 1:=by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr:=hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩:=hreuse
        have hsc:s.card = rest.card + 2:=by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq:(insert z rest).card = zs.length:=by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩:=ih (insert z rest) htl ht_eq
        have hsubR:R'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS:S'.erase z ⊆ rest:=fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR:z ∈ R'
        · have hzS:z ∉ S':=Finset.disjoint_left.mp hdisj hzR
          have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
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
            · by_cases hwz:w = z
              · subst hwz
                rcases bopM_mon M Pz[r].1 Pz[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS:z ∈ S'
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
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
              · by_cases hwz:w = z
                · subst hwz
                  rcases bopM_anti M Pz[r].1 Pz[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest:R' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest:S' ⊆ rest:=fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs':s = insert a rest:=by rw [hs]; ext x; simp
      have ha_nr:a ∉ rest:=by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc:s.card = rest.card + 1:=by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq:(insert z rest).card = zs.length + 1:=by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq:z = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr:=hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩:=liveTrace_tight (fun w => w.testBit Pz[r].1 = true ∧ w.testBit Pz[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M Pz[r].1 Pz[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1:a.testBit Pz[r].1 <;> cases ha2:a.testBit Pz[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (rest:List W) (hwf:∀ w ∈ rest, WWF M Pz Lz w)
    (R S:Finset ℕ) (r0 sA:ℕ)
    (hR:R ⊆ (rest.map W.tt).toFinset) (hS:S ⊆ (rest.map W.tt).toFinset)
    (hcov:∀ r (hr:r < Pz.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
      (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true))
    (hhi:∀ r, Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ Pz.length - 1) = true:=by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr:r < Pz.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr)
    have h3:rest.any (fun w => (wsep true w).testBit r) = false:=by
      cases hq:rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩:=List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} :
    ∀ (ws:List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M Pz Lz w) →
    ∀ (R S:Finset ℕ) (r0 sA:ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr:r < Pz.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
        (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true)) →
      (∀ r, Pz.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ Pz.length - 1) ws r0 sA = true:=by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0:R = ∅:=Finset.subset_empty.mp (by simpa using hR)
    have hS0:S = ∅:=Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr:r < Pz.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩:=hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd':w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ Pz.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ Pz.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ Pz.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone:Nat.beq (Nat.lor r0 sA) (2 ^ Pz.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er:∀ (A:Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:=by
        intro A hA u hu
        have hu':=Finset.mem_erase.mp hu
        have hm:=List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1:∀ r, Pz.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1:∀ r, Pz.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:=by
        intro r hr; have ⟨h1, h2⟩:=hhi r hr
        have hlt:¬ r < Pz.length:=by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R:w.tt ∉ S → ∀ r (hr:r < Pz.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw:u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S:w.tt ∉ R → ∀ r (hr:r < Pz.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw:u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1:Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r:Nat.lor r0 w.s0 = r0:=Nat.beq_eq.mp hr1
        have hcov':∀ r (hr:r < Pz.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw:u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw:u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1:Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s:Nat.lor sA (Nat.land w.hi w.s1) = sA:=Nat.beq_eq.mp hs1
          have hcov':∀ r (hr:r < Pz.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit Pz[r].1 = true ∧ u.testBit Pz[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit Pz[r].1 = false ∧ u.testBit Pz[r].2 = true):=by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw:u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw:u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS:w.tt ∈ S
          · right
            have hwR:w.tt ∉ R:=Finset.disjoint_right.mp hdisj hwS
            have hRrest:R ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest:S ⊆ (rest.map W.tt).toFinset:=fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf:=suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M Tz:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    {k:ℕ} {zs:List ℕ} {ws:List W} (hnd:(ws.map W.tt).Nodup)
    (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k) (hc:ws.length = k) :
    disjPair (2 ^ Pz.length - 1) ws = true:=by
  unfold disjPair; rw [brec]
  by_cases h0:Nat.beq (ncuts false ws) (2 ^ Pz.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight:zs.length + 1 = k
    · exfalso
      have hcut0:=ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq:zs.length = k:=by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩:=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 1) :
    reach1W Tz (M ^^^ Tz) ws = true:=by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩:=singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {Tz} at htl
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0:rest = ∅:=by
      have hc:=congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg:z = Tz:=Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs':(ws.map W.tt).toFinset = {a, b}:=by simpa using hs
      have hlen:ws.length = 2:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs:({x.tt, y.tt}:Finset ℕ) = {a, b}:=by simpa using hs'
        have hxy:(x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):=by
          have hx:x.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          have hy:y.tt ∈ ({a, b}:Finset ℕ):=hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs':(ws.map W.tt).toFinset = {a}:=by simpa using hs
      obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae:a = M ^^^ z:=by
        have:=congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M Tz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hsub:∀ w ∈ ws, w.tt &&& M = w.tt) (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (h:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ 2) :
    reach2W M Tz (M ^^^ Tz) ws = true:=by
  have hcomp_and_or:∀ a:ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:=by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:=congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1:zs.length ≤ 1
  · have hr1:=reach1W_complete hnd h h1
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
  · have hlen2:zs.length = 2:=by omega
    have hcard_ws:=liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {Tz} at htl
      have hzr2:z2 ∉ rest2:=fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20:rest2 = ∅:=by
        have hc:=congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g:z2 = Tz:=Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1':insert z1 rest1 = A2:=by simpa using hs1
      have hzr1:z1 ∉ rest1:=fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne:ws ≠ []:=by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp):a ∈ (∅:Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs:({x.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb:b ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa:x.tt = a:=by
            have ha:a ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub:rest1 ⊆ {a}:=by
            intro u hu; have:u ∈ ({x.tt}:Finset ℕ):=hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2:({u, v}:Finset ℕ) ⊆ {z1, a}:=hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu:u = z1 ∨ u = a:=by simpa using hsub2 (by simp)
            have hv:v = z1 ∨ v = a:=by simpa using hsub2 (by simp)
            have huv_pair:(u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):=by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:Tz = M ^^^ z1:=by
              have:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt:x.tt = Tz:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy:x.tt ≠ y.tt:=by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs:({x.tt, y.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy:∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:=fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy:(a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):=by
            have ha:=hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:=hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op:z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:=by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb:∀ p q:ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:=fun p q => by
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
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:z1 = M ^^^ Tz:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:=congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy:a = x.tt ∨ a = y.tt:=hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq:z1 = M ^^^ a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv:z1 = u ∨ z1 = v:=by
              have:z1 ∈ ({u, v}:Finset ℕ):=hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother:∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):=by
              rcases hz1_uv with rfl | rfl
              · have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1, v}:Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u, z1}:Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩:=hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz:Tz = z1 &&& w ∨ Tz = z1 ||| w:=by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza:=hcomp_and_or x.tt (hsub x (by simp))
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
              have hza:=hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq:z1 = u:=Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq:Tz = M ^^^ z1:=by
              have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat:a = Tz:=by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3:x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:=by
          have h1:=List.nodup_cons.mp hnd
          have h2:=List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs:({x.tt, y.tt, w.tt}:Finset ℕ) = A1 ∪ rest1:=by simpa using hs0
        have hcard3:(A1 ∪ rest1).card = 3:=by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard:rest1.card = 1:=by
              have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩:=Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair:(u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):=by
              have h1:u ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              have h2:v ∈ ({z1, c}:Finset ℕ):=hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc:({a, b, c}:Finset ℕ) = {x.tt, y.tt, w.tt}:=by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc:a ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {a} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc:b ≠ c:=by
              intro he; subst he
              have:({a, b}:Finset ℕ) ∪ {b} = {a, b}:=by ext q; simp
              rw [this] at hcard3; have:=Finset.card_insert_le a {b}; simp at this; omega
            have hperm3:(c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):=by
              have ha:a ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hb:b ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
              have hc':c ∈ ({x.tt, y.tt, w.tt}:Finset ℕ):=habc ▸ by simp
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
            have htz:Tz = z1 &&& c ∨ Tz = z1 ||| c:=by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3:∀ p q r:ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:=fun p q r => by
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
            have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0:rest1.card = 0:=by omega
            have hu:=Finset.card_union_le ({a, b}:Finset ℕ) rest1
            have h2:=Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard:rest1.card ≤ 1:=by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2:(insert z1 rest1).card = 2:=by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1:(insert z1 rest1).card = 1:=by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:=Finset.card_union_le ({a}:Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws:List W) (l:ℕ):ℕ:=(ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    {l:ℕ} (hl:l < Lz.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (Lz.getD l (0, 0)).1 t = true)).card:=by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd':=List.nodup_cons.mp hnd
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht:=ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩:=(WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm:w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (Lz.getD l (0, 0)).1 t = true):=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf:isFlatOn (Lz.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0:laneVal w.c l = 0:=by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInv (avF:ℕ → Finset ℕ) (Lz:List (ℕ × ℕ)) (k pz:ℕ) (ws:List W):Prop:=
  pz < 64 ^ Lz.length ∧
  ∀ l < Lz.length,
    let M_l:=(Lz.getD l (0, 0)).1
    let lb_l:=(Lz.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u:ℕ, ∃ av:Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avF M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (hinv:LaneInv avF Lz k pz ws)
    (htr:liveTrace (bopM M) (uopM M) Tz zs (ws.map W.tt).toFinset) (hle:zs.length ≤ k) :
    pz &&& pkG Lz.length = pkG Lz.length:=by
  rw [laneVal_guard_iff Lz.length pz hinv.1]
  intro l hl
  have hmem:Lz.getD l (0, 0) ∈ Lz:=by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩:=hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
  have hav_fs:∀ t ∈ (ws.map W.tt).toFinset, inAvailM (Lz.getD l (0, 0)).1 av (t &&& (Lz.getD l (0, 0)).1):=by
    intro t ht; obtain ⟨w, hw, rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩:=liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:=reachAv_build hr_av hb_m
  have hge_lb:(Lz.getD l (0, 0)).2 ≤ u + m:=by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc:=sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws pre:List W} {a b:W} :
    ∀ (l1 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      (c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell mQ Gz d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:=by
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
lemma mem_kidsBOuter_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a b:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (l1 post:List W) (c:St),
      (c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell mQ Gz d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:=by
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
lemma mem_kidsU_app {cell mQ Gz:ℕ} {d:Bool} {maxNext sz ls pz:ℕ} {ws:List W} {a:W} :
    ∀ (l0 acc:List W) (accCut:ℕ) (post:List W) (c:St),
      c ∈ kidsUOne cell mQ Gz d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell mQ Gz d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:=by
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
lemma sumLaneC_perm {l1 l2:List W} (hp:l1.Perm l2) (l:ℕ):sumLaneC l1 l = sumLaneC l2 l:=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {k pz:ℕ} {ws r:List W} {a b nw:W} (isOr:Bool)
    (hwf_a:WWF M Pz Lz a) (hwf_b:WWF M Pz Lz b)
    (hnw_tt:nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c:nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop:nw.tt ∈ bopM M a.tt b.tt)
    (hperm:ws.Perm (a :: b :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length, 32 ≤ laneVal pz l)
    (keepA keepB:Bool) :
    let pz0:=(pz + (a.c &&& b.c)) - nw.c
    let pz':=match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws:=match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hbc_bl:=WWF_c_bitLane hwf_b
  have habc_lt:a.c &&& b.c < 64 ^ Lz.length:=lt_64_pow_land_left hac_bl.1
  have hzc_lt:nw.c < 64 ^ Lz.length:=by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1:∀ l < Lz.length, laneVal nw.c l ≤ 1:=by
    intro l hl; rw [hnw_c]
    have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
    have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1:∀ l < Lz.length, laneVal (a.c &&& b.c) l ≤ 1:=by
    intro l hl; rw [laneVal_land]
    have h1:=(hac_bl.2 l hl).1; have h2:=(hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd:=laneVal_add_packed Lz.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have:=(hinv.2 l hl).1; have:=habc_le1 l hl; omega)
  have hsub0:=laneVal_sub_packed Lz.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
  have hcl:=flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props:∀ l < Lz.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l:=by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62:=(hinv.2 l hl).1
    have h32:=hge32 l hl
    have hcz:=hzc_le1 l hl
    have hle_cz:laneVal (a.c &&& b.c) l ≤ laneVal nw.c l:=by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0, 0)).1
      let lb_l:=(Lz.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hb_in:b ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩:=hpz0_props l hl
    have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
    by_cases hboth0:laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (Lz.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
        · have hab0:laneVal (a.c &&& b.c) l = 0:=by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone:laneVal a.c l = 1 ∨ laneVal b.c l = 1:=by omega
      have hz_in:inAvailM (Lz.getD l (0, 0)).1 av (nw.tt &&& (Lz.getD l (0, 0)).1):=by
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
      · have hrel:=(bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:=laneVal_sub_packed Lz.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
    have hsab:=laneVal_sub_packed Lz.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
    have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hL_sub:∀ p ∈ Lz, p.1 &&& M = p.1)
    {k pz:ℕ} {ws r:List W} {a nw:W}
    (hwf_a:WWF M Pz Lz a)
    (hnw_tt:nw.tt = M ^^^ a.tt) (hnw_c:nw.c = a.c)
    (hz_uop:nw.tt ∈ uopM M a.tt)
    (hperm:ws.Perm (a :: r))
    (hinv:LaneInv avF Lz (k + 1) pz ws)
    (hge32:∀ l < Lz.length, 32 ≤ laneVal pz l)
    (keepA:Bool) :
    let pz0:=pz - a.c
    let pz':=if keepA then pz0 - a.c else pz0
    let cws:=if keepA then nw :: a :: r else nw :: r
    LaneInv avF Lz k pz' cws ∧
    (pz0 < 64 ^ Lz.length ∧ ∀ l < Lz.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l):=by
  have hac_bl:=WWF_c_bitLane hwf_a
  have hsub0:=laneVal_sub_packed Lz.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
  have hstep_lane:∀ l (hl:l < Lz.length),
      let M_l:=(Lz.getD l (0, 0)).1
      let lb_l:=(Lz.getD l (0, 0)).2
      ∃ u':ℕ, ∃ av':Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avF M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k:=by
    intro l hl
    have hmem:Lz.getD l (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩:=hinv.2 l hl
    have ha_in:a ∈ ws:=hperm.mem_iff.mpr (by simp)
    have hr_in:∀ x ∈ r, x ∈ ws:=fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws:sumLaneC ws l = laneVal a.c l + sumLaneC r l:=by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr:sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0:laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (Lz.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
    · have hca1':laneVal a.c l = 1:=by omega
      have hz_in:inAvailM (Lz.getD l (0, 0)).1 av (nw.tt &&& (Lz.getD l (0, 0)).1):=by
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
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:=(hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩:=hstep_lane l hl
    have h62:=(hinv.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc:sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l:=by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1))
    {k ls pz:ℕ} {zs:List ℕ} {ws:List W}
    (hnd:(ws.map W.tt).Nodup) (hwf:∀ w ∈ ws, WWF M Pz Lz w)
    (hinv:LaneInv avF Lz (k + 3) pz ws)
    (hpor:livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset)
    (hle:zs.length ≤ k + 3) (hng:ws.map W.tt ≠ [Tz]) :
    ∃ c ∈ kidsL M (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M Pz Lz w) ∧
        LaneInv avF Lz (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
  have htr:=livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr:=livePor_to_trace htl_por
    have hzr:z ∉ rest:=fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle':zs'.length ≤ k + 2:=by simp only [List.length_cons] at hle; omega
    have htr_card:=liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32:∀ l < Lz.length, 32 ≤ laneVal pz l:=
      (laneVal_guard_iff Lz.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let mQ:=2 ^ Pz.length - 1
    let gd:=pkG Lz.length
    have hmem_chk:∀ (chkT chkS:Bool) (cls cpz:ℕ) (cws:List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk mQ chkT chkS cls cpz cws:=by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd:=disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, mQ]
      · have h0:=ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, mQ]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem:b_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩:=List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩:=List.mem_map.mp hb_mem
      have hwab:wa ≠ wb:=fun he => hab_tt (congrArg W.tt he)
      have go:∀ {d:Bool} {a b:W} {l0 l1 post:List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt}:Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws:List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = mQ) →
          ∃ c ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M Pz Lz w) ∧
              LaneInv avF Lz (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) Tz c.ls zs' (c.ws.map W.tt).toFinset:=by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r:=l0 ++ l1 ++ post
        have hperm:ws.Perm (a :: b :: r):=by
          rw [hws]
          have p1:(l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))):=List.perm_middle
          have p2:(l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)):=by
            simpa [List.append_assoc] using (List.perm_middle (l₁:=l0 ++ l1) (a:=b) (l₂:=post))
          exact p1.trans (p2.cons a)
        have hnd_abr:((a :: b :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr:a.tt ∉ r.map W.tt:=fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr:b.tt ∉ r.map W.tt:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab':a.tt ≠ b.tt:=fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len:ws.length = r.length + 2:=by simpa using hperm.length_eq
        have hwf_a:WWF M Pz Lz a:=hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b:WWF M Pz Lz b:=hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r:∀ w ∈ r, WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:=Finset.mem_filter.mp hz'
        have hfr:isFreshW M z ws = true:=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b:porOk ls a.tt b.tt z = true:=porOk_of ls a.tt b.tt z hpor_ab
        have hz_op:∃ isOr:Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:=by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩:=hz_op
        let zlo:=if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:=if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:=zlo ^^^ zhi
        let zs0:=zlo &&& zs1
        let za:=if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:=if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:=za ||| zb
        let nw:W:=⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw:WWF M Pz Lz nw:=by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:=by
          intro v
          have hbase:(ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he:v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt}:Finset ℕ) ∪ rest:=by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
            have h2:v ≠ b.tt:=fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA:Bool:=decide (a.tt ∈ rest)
        let keepB:Bool:=decide (b.tt ∈ rest)
        let pz0:=(pz + (a.c &&& b.c)) - nw.c
        have hli:=laneInv_binary_step (nw:=nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:=hli.1
        have hpz0_lt:=hli.2.1
        have h_cws_def:∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M Pz Lz w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:=by
          have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
          have hz_na:z ≠ a.tt:=fun he => hout (hset ▸ by simp [he])
          have hz_nb:z ≠ b.tt:=fun he => hout (hset ▸ by simp [he])
          cases hka:keepA <;> cases hkb:keepB
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: r).map W.tt).Nodup:=List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c:((nw :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c:(nw :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c:((nw :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2:v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c:(nw :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∉ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c:((nw :: a :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c:(nw :: a :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
            have hb':b.tt ∈ rest:=by simpa [keepB] using hkb
            have hnd_c:((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c:((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:=by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1:v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2:v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c:(nw :: a :: b :: r).length ≤ k + 3:=by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩:=h_cws_def
        have hstep_inv':LaneInv avF Lz (k + 2) cpz cws:=by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd:pz0 &&& gd = gd:=by
          rw [laneVal_guard_iff Lz.length pz0 hpz0_lt]
          intro l hl
          have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le:laneVal cpz l ≤ laneVal pz0 l:=by
            rw [hcpz_eq]
            have hac_bl:=WWF_c_bitLane hwf_a; have hbc_bl:=WWF_c_bitLane hwf_b
            have h31:∀ j < Lz.length, 31 ≤ laneVal pz0 j:=by
              intro j hj
              have hq:laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j:=(hli.2.2 j hj).2
              have:=hge32 j hj
              have:=(WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed Lz.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:=laneVal_sub_packed Lz.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
              have hsab:=laneVal_sub_packed Lz.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut:ncuts d cws = mQ:=hcut_c cws hnc hwfc hfc
        have hbase_cut:Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:=by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin:⟨z, cpz, cws⟩ ∈ kidsBOne M mQ gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:=by
          unfold kidsBOne
          have hpor':porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0':Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:=by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr':isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:=by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0:Nat.beq (Nat.land pz0 gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
          have hbase_eq:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:=by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq:(⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩:W) = nw:=by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if:(if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:=by
            cases isOr <;> simp [hz_eq]
          have hpz0_if:Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:=by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if:Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:=by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka:keepA <;> cases hkb:keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b:Nat.ble (Nat.sub ws.length 1) (k + 3) = true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b:Nat.beq (wsep d nw ||| ncuts d r) mQ = true:=by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            have hcut_b:Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) mQ = true:=by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws ws [] 0:=by
          have htmp:⟨z, cpz, cws⟩ ∈ kidsBOuter M mQ gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:=by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq:rOfW (l0.reverse ++ []) l1.reverse post = r:=by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t:ws.length = k + 4:=Nat.beq_eq.mp htight
        have hcut_child:∀ (cws:List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M Pz Lz w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = mQ:=by
          intro cws hnc hwfc hfc
          have hwr:ws.length ≤ rest.card + 2:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1:=Finset.card_union_le ({wa.tt, wb.tt}:Finset ℕ) rest
            have h2:=Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen:cws.length = k + 3:=by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:=ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair:ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:=by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩:=split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩:=go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem:a_tt ∈ ws.map W.tt:=List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩:=List.mem_map.mp ha_mem
      have hz_props:=Finset.mem_filter.mp hz
      have hzeq:z = M ^^^ a.tt:=Finset.mem_singleton.mp hz_props.1
      have hws_le:ws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have:=Finset.card_union_le ({a.tt}:Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr:isFreshW M z ws = true:=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u:porOk1 ls a.tt z = true:=porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩:=List.append_of_mem ha_in
      let r:=l0 ++ post
      have hperm:ws.Perm (a :: r):=by rw [hws]; exact List.perm_middle
      have hnd_ar:((a :: r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr:a.tt ∉ r.map W.tt:=(List.nodup_cons.mp hnd_ar).1
      have hr_nd:(r.map W.tt).Nodup:=(List.nodup_cons.mp hnd_ar).2
      have hr_len:ws.length = r.length + 1:=by simpa using hperm.length_eq
      have hwf_a:WWF M Pz Lz a:=hwf a ha_in
      have hwf_r:∀ w ∈ r, WWF M Pz Lz w:=fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw:W:=⟨⟨⟨z, mQ ^^^ a.lo⟩, ⟨mQ ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw:WWF M Pz Lz nw:=by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne:∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:=by
        intro v
        have hbase:(ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:=by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he:v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne:v ≠ a.tt:=fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA:Bool:=decide (a.tt ∈ rest)
      have hli:=laneInv_unary_step (nw:=nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:=hli.1
      have hpz0_lt:=hli.2.1
      have hz_nr:z ∉ r.map W.tt:=fun hm => hzr (henne z |>.mp hm).1
      have hz_na:z ≠ a.tt:=fun he => hout (hs ▸ by simp [he])
      let cws:=if keepA then nw :: a :: r else nw :: r
      let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c:(cws.map W.tt).Nodup:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc:∀ w ∈ cws, WWF M Pz Lz w:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc:(cws.map W.tt).toFinset = insert z rest:=by
        cases hka:keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha':a.tt ∉ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha':a.tt ∈ rest:=by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1:v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c:cws.length ≤ k + 3:=by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd:cpz &&& gd = gd:=laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd:(pz - a.c) &&& gd = gd:=by
        rw [laneVal_guard_iff Lz.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:=(laneVal_guard_iff Lz.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka:keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:=WWF_c_bitLane hwf_a
          have hsa:=laneVal_sub_packed Lz.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut:ncuts true cws = mQ:=ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut:Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:=by
        simp [r, ncuts_append]
      have hun:⟨z, cpz, cws⟩ ∈ kidsUOne M mQ gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:=by
        unfold kidsUOne
        have hpor':porOk1 ls a.tt (Nat.xor M a.tt) = true:=by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0':Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:=Nat.beq_eq.mpr hpz0_gd
        have hfr':isFreshW M (Nat.xor M a.tt) ws = true:=by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq:(⟨⟨⟨Nat.xor M a.tt, Nat.xor mQ a.lo⟩, ⟨Nat.xor mQ a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩:W) = nw:=by
          simp [nw, hzeq]
        have hbase_eq:Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:=by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka:keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b:Nat.ble ws.length (k + 3) = true:=Nat.ble_eq.mpr hws_le
          have hcut_b:Nat.beq (wsep true nw ||| ncuts true r) mQ = true:=by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b:Nat.ble (Nat.succ ws.length) (k + 3) = true:=Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b:Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:=Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws ws [] 0:=by
        have htmp:⟨z, cpz, cws⟩ ∈ kidsU M mQ gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:=by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap:Nat.beq ws.length (k + 4) = false:=by
        cases hb:Nat.beq ws.length (k + 4)
        · rfl
        · have:=Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M Pz Lz w) →
      LaneInv avF Lz k pz ws →
      livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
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
        change stepF M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws = true
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (noptF M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [Tz]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt:ℕ):List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatA tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0, 0)).1 = 0):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit:(if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt:ℕ) (Lz:List (ℕ × ℕ)) :
    bitLane (packFlatB tt Lz) Lz.length (fun l => tt &&& (Lz.getD l (0, 0)).1 = (Lz.getD l (0, 0)).1):=by
  induction Lz with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit:(if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have:=ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):=by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd:((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:=by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {ws:List W} (hwf:∀ w ∈ ws, WWF M Pz Lz w) (hlen:ws.length ≤ 63) :
    sumC ws < 64 ^ Lz.length ∧
    ∀ l < Lz.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length:=by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w:=hwf w (by simp)
    have hwf_r:∀ x ∈ rest, WWF M Pz Lz x:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩:=ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:=WWF_c_bitLane hwf_w
    have hadd:=laneVal_add_packed Lz.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM:ℕ:=36
def gMF:ℕ:=68719476735
def gTF:ℕ:=6661853679
lemma hCELL_def:gMF = 2 ^ NM - 1:=by decide +kernel
lemma testBit_CELL (r:ℕ):gMF.testBit r = decide (r < NM):=by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells:List (Fin 6 × Fin 6):=[(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]
def oneRow (p:Fin 6 × Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def X_FULL:List (List Bool):=allCells.map oneRow
def INP_ALL:List ℕ:=[63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M:ℕ):Finset ℕ:=(INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k:ℕ):Prop:=¬ build (bopM M) (uopM M) (gTF &&& M) k (avM M)
def checkW (M:ℕ) (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:W):Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf Pz w.tt) && Nat.beq w.hi (hiOf Pz w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt Lz) && Nat.beq w.b (packFlatB w.tt Lz) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (Pz:List (ℕ × ℕ)) (Lz:List (ℕ × ℕ)) (w:ℕ):W:=
  let lo:=loOf Pz w
  let hi:=hiOf Pz w
  let s1:=Nat.xor lo hi
  let s0:=Nat.land lo s1
  let a:=packFlatA w Lz
  let b:=packFlatB w Lz
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def dedupNat:List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M Tz:ℕ) (Lz:List (ℕ × ℕ)):List W:=
  let Pz:=mkPairs M Tz (List.range NM)
  let raw:=(INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW Pz Lz)
def checkNode (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  INP_ALL.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M:ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)} {w:W}
    (h:checkW M Pz Lz w = true):WWF M Pz Lz w:=by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩:=h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt Lz
  · rw [hb]; exact packFlatB_bitLane w.tt Lz
def step (w:List Bool) (g:Gate):List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W:List (List Bool)) (i:ℕ):ℕ:=enc (W.map fun w => w.getD i false)
theorem getD_map_row (W:List (List Bool)) (i r:ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W:List (List Bool)) (i r:ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:=by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W:List (List Bool)} {r:ℕ} (h:r < W.length):W.getD r [] ∈ W:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W:List (List Bool)} {r:ℕ} (h:W.length ≤ r):W.getD r [] = []:=by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w:List Bool} {g:Gate} {i:ℕ} (hi:i ≠ w.length) :
    (step w g).getD i false = w.getD i false:=by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w:List Bool} {g:Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false):=by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W:List (List Bool)) (g:Gate) (r:ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:=by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h:r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) (g:Gate) {i:ℕ}
    (hi:i ≠ L):beh (W.map (fun w => step w g)) i = beh W i:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L) {i:ℕ}
    (hi:L ≤ i):beh W i = 0:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h:r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W:List (List Bool)} (hN:W.length = NM) (i r:ℕ) (hr:NM ≤ r) :
    (beh W i).testBit r = false:=by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x &&& gMF = x:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x:ℕ} (hx:∀ r, NM ≤ r → x.testBit r = false):x ||| gMF = gMF:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h:r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g:Gate):Prop:=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (g:Gate) (z:ℕ)
    (hz:∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z:=by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h:r < W.length
  · simp only [h, ↓reduceIte]
    have:=getD_step_eq (w:=W.getD r []) (g:=g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W:List (List Bool)} {L:ℕ} (hl:∀ w ∈ W, w.length = L)
    (hN:W.length = NM) (av:Finset ℕ) (hinv:∀ i, inAvailM gMF av (beh W i))
    (g:Gate) (hg:okGateN g) :
    ∃ z, (inAvailM gMF av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM gMF a b) ∨
        (∃ a ∈ av, z ∈ uopM gMF a)) ∧
      beh (W.map (fun w => step w g)) L = z:=by
  obtain ⟨op, inputs⟩:=g
  obtain ⟨hop, hlen⟩:=hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:=beh_ltNM hN
  have hmk:∀ r, NM ≤ r → gMF.testBit r = false:=fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk':∀ r, r < NM → gMF.testBit r = true:=fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨gMF, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i &&& beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0:beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1:beh W i ||| beh W j = gMF
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he:beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨gMF ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0:gMF ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1:gMF ^^^ beh W i = gMF
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs:List Gate) (W:List (List Bool)):List (List Bool):=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs:List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w):=by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs:List Gate) (hg:∀ g ∈ gs, okGateN g)
    (ht0:gTF ≠ 0) (ht1:gTF ≠ gMF) :
    ∀ (L:ℕ) (W:List (List Bool)) (av:Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM gMF av (beh W i)) → ∀ o, beh (stepAll gs W) o = gTF →
      build (bopM gMF) (uopM gMF) gTF gs.length av:=by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩:=gate_stepM hl hN av hinv g (hg g (by simp))
    have hl':∀ w ∈ W.map (fun w => step w g), w.length = L + 1:=by
      intro w hw; obtain ⟨w0, hw0, rfl⟩:=List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN':(W.map (fun w => step w g)).length = NM:=by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv':∀ i, inAvailM gMF av (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv':∀ i, inAvailM gMF (insert z av) (beh (W.map (fun w => step w g)) i):=by
        intro i; by_cases hi:i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len:X_FULL.length = NM:=by decide +kernel
lemma hX_wlen:∀ w ∈ X_FULL, w.length = 12:=by decide +kernel
lemma hTARGET_proper:gTF ≠ 0 ∧ gTF ≠ gMF ∧ gTF &&& gMF = gTF:=by decide +kernel
lemma hINP_cov:(List.range 12).all (fun i =>
    let x:=beh X_FULL i
    Nat.beq x 0 || Nat.beq x gMF || (INP_ALL.map (fun u => Nat.land u gMF)).contains x) = true:=by decide +kernel
lemma hGOAL_eq:enc (allCells.map (fun p => (6661853679:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
def swapGateWord (i j w:Nat):Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k:Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k):=by
  by_cases eqij:i = j
  · subst j
    simp [swapGateWord]
  by_cases ki:k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h:w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  by_cases kj:k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h:w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex:List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs:List (Nat × Nat)) (w k:Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k):=by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs:List (Nat × Nat)):Function.Injective (permGateWord xs):=by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:=(permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z:Nat => z.testBit j) eq
theorem permGateWord_and (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs:List (Nat × Nat)) (a b:Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs:List (Nat × Nat)):permGateWord xs 0 = 0:=by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_build (xs:List (Nat × Nat)) (m g:Nat) (k:Nat) (s:Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)):=by
  let f:=permGateWord xs
  have fi:Function.Injective f:=permGateWord_inj xs
  have z0:f 0 = 0:=permGateWord_zero xs
  have proper {x:Nat} (hn:x ≠ 0 ∧ x ≠ m):f x ≠ 0 ∧ f x ≠ f m:=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (gTF &&& M) k (avMA M A)
def maskList:List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am:ℕ):List ℕ:=maskList INP_ALL am
theorem subRefuteFrom_all {M k:ℕ} (h:SubRefute M k):SubRefuteFrom M INP_ALL k:=h
theorem subRefute_of_all {M k:ℕ} (h:SubRefuteFrom M INP_ALL k):SubRefute M k:=h
theorem avMA_mono {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A, a ∈ A'):avMA M A ⊆ avMA M A':=by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩:=hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A, a ∈ A')
    (h':SubRefuteFrom M A' k):SubRefuteFrom M A k:=
  fun hb => h' (build_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k:ℕ} {A A':List ℕ} (h:A.all (fun a => A'.contains a) = true)
    (h':SubRefuteFrom M A' k):SubRefuteFrom M A k:=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L:List ℕ):∀ (am a:ℕ), a ∈ maskList L am → a ∈ L:=by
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
theorem subRefuteFrom_of_full (am:ℕ) {M k:ℕ} (h:SubRefute M k):SubRefuteFrom M (inpA am) k:=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am:ℕ) {Lz:List (ℕ × ℕ)} (h:∀ p ∈ Lz, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ Lz, SubRefuteFrom p.1 (inpA am) (p.2 - 1):=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K:ℕ} {A:List ℕ} (h:RootFree M A K []) :
    SubRefuteFrom M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
    (hA:A.all (fun a => a == w || A'.contains a) = true)
    (h1:RootFree M A' K req) (h2:RootFree M A K (w :: req)):RootFree M A K req:=by
  intro zs S hle hS hreq hpor
  by_cases hw:w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA:=hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩:=hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb:=List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M:ℕ) (req:List ℕ) (l:List W):Bool:=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ):List W:=
  let Pz:=mkPairs M Tz (List.range NM)
  let raw:=(A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW Pz Lz)
def checkNodeA (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem transportA (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (hM:permGateWord xs M = M')
    (hT:permGateWord xs (gTF &&& M) = gTF &&& M')
    (hA:(avMA M A).image (permGateWord xs) = avMA M' A')
    (h:SubRefuteFrom M' A' k):SubRefuteFrom M A k:=by
  intro hb
  have hb':=permGateWord_build xs M (gTF &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
def checkNodeS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land gTF M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land gTF p.1) 0 && !Nat.beq (Nat.land gTF p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A =
      (checkNodeS M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem dedupNat_mem:∀ (xs acc:List ℕ) (y:ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:=by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc:acc.contains x = true
    · have hx:x ∈ acc:=List.contains_iff_mem.mp hc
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
theorem dedupNat_nodup:∀ (xs acc:List ℕ), acc.Nodup → (dedupNat xs acc).Nodup:=by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc:acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (Pz Lz:List (ℕ × ℕ)) (w:ℕ):(mkW Pz Lz w).tt = w:=rfl
theorem map_tt_mkW (Pz Lz:List (ℕ × ℕ)) :
    ∀ L:List ℕ, (L.map (mkW Pz Lz)).map W.tt = L:=by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M Tz:ℕ) (Lz:List (ℕ × ℕ)) (A:List ℕ) :
    (mkInpwA M Tz Lz A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) []:=
  map_tt_mkW _ _ _
theorem checkW_mkW {M:ℕ} {Pz Lz:List (ℕ × ℕ)} {y:ℕ} (hy:Nat.land y M = y)
    (h0:Nat.beq y 0 = false) (h1:Nat.beq y M = false) :
    checkW M Pz Lz (mkW Pz Lz y) = true:=by
  have e:checkW M Pz Lz (mkW Pz Lz y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf Pz y) (loOf Pz y) && Nat.beq (hiOf Pz y) (hiOf Pz y) &&
      Nat.beq (Nat.xor (loOf Pz y) (hiOf Pz y)) (Nat.xor (loOf Pz y) (hiOf Pz y)) &&
      Nat.beq (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y)))
        (Nat.land (loOf Pz y) (Nat.xor (loOf Pz y) (hiOf Pz y))) &&
      Nat.beq (packFlatA y Lz) (packFlatA y Lz) && Nat.beq (packFlatB y Lz) (packFlatB y Lz) &&
      Nat.beq (Nat.lor (packFlatA y Lz) (packFlatB y Lz))
        (Nat.lor (packFlatA y Lz) (packFlatB y Lz))):=rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M Tz:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ} {w:W}
    (hw:w ∈ mkInpwA M Tz Lz A) :
    ∃ x ∈ A, w = mkW (mkPairs M Tz (List.range NM)) Lz (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:=by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩:=hw
  have h:=(dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩:=h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeS M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeA M Tz Uz mQ Gz Iz K Lz (mkInpwA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α:Type} {P:α → Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x:=ball_cons ha hl
theorem rootFree_of_subRefuteFrom {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:SubRefuteFrom M A K) :
    RootFree M A K req:=by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def unpackSwF:ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: unpackSwF n (Nat.div h 4096)
abbrev unpackSw (h:ℕ):List (ℕ × ℕ):=unpackSwF 96 h

def chkTr (xs:List (ℕ × ℕ)) (M M':ℕ) (A A':List ℕ):Bool:=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land gTF M)) (Nat.land gTF M') &&
  decide ((avMA M A).image (permGateWord xs) = avMA M' A')
theorem transportP (xs:List (ℕ × ℕ)) {M M' k:ℕ} {A A':List ℕ}
    (h:chkTr xs M M' A A' = true) (hs:SubRefuteFrom M' A' k):SubRefuteFrom M A k:=by
  unfold chkTr at h
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, decide_eq_true_eq] at h
  exact transportA xs h.1.1 h.1.2 h.2 hs

theorem andL {a b:Bool} (h:(a && b) = true):a = true:=(Bool.and_eq_true a b).mp h |>.1
theorem andR {a b:Bool} (h:(a && b) = true):b = true:=(Bool.and_eq_true a b).mp h |>.2

theorem weakA {M k:ℕ} {A A':List ℕ} (h:A.all (fun a => A'.contains a) = true)
    (hs:SubRefuteFrom M A' k):SubRefuteFrom M A k:=subRefuteFrom_mono h hs

theorem expandR (cell Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ Gz (k + 2))).all
      (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !noptF cell Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=
  expand_refute cell Tz Uz mQ Gz k L h1 h2
theorem rootFree_reqMono {M K:ℕ} {A req req':List ℕ} (h:req.all (fun r => req'.contains r) = true)
    (h1:RootFree M A K req):RootFree M A K req':=
  fun zs S hle hS hreq hpor =>
    h1 zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp h r hr))) hpor
theorem maskList_sublist:∀ (L:List ℕ) (am:ℕ), (maskList L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [maskList]
    split_ifs
    · exact (maskList_sublist xs (am / 2)).cons₂ x
    · exact (maskList_sublist xs (am / 2)).cons x
lemma inpAll_cell_nodup:(INP_ALL.map (· &&& gMF)).Nodup:=by decide +kernel
def chkKill (Ms Ks K:ℕ) (A:List ℕ):Bool:=
  Nat.beq (Nat.land Ms gMF) Ms && !Nat.beq (Nat.land gTF Ms) 0 &&
  !Nat.beq (Nat.land gTF Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem killP {Ms Ks K m:ℕ} (h:chkKill Ms Ks K (inpA m) = true) (hL:SubRefuteFrom Ms (inpA m) Ks) :
    RootFree gMF (inpA m) K (inpA m):=by
  unfold chkKill at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩:=h
  have hsub:Ms &&& gMF = Ms:=Nat.eq_of_beq_eq_true hsubb
  have ht0:gTF &&& Ms ≠ 0:=fun he => by simp [land_eq, he] at ht0b
  have ht1:gTF &&& Ms ≠ Ms:=fun he => by simp [land_eq, he] at ht1b
  have hlen:K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks:=
    Nat.le_of_ble_eq_true hlenb
  have hcm:∀ u:ℕ, (u &&& gMF) &&& Ms = u &&& Ms:=fun u => by
    rw [Nat.and_assoc, Nat.and_comm gMF Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr:=livePor_to_trace hpor
  have hinv:∀ w ∈ S, inAvailM Ms (avMA Ms (inpA m)) (w &&& Ms):=by
    intro w hw
    have hav:=hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩:=hav
    rw [hcm u]
    by_cases h0:u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1:u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩:=liveTrace_proj_submat (M:=gMF) (M':=Ms)
    (Tz:=gTF &&& gMF) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard:((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => isFlatOn Ms w = true)).card:=by
    have hsl:(((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& gMF)).Sublist (INP_ALL.map (· &&& gMF)):=
      (List.filter_sublist.trans (maskList_sublist INP_ALL m)).map _
    have hnd:=inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f:=(· &&& gMF)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩:=List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩:=List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (isFlatOn_iff _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK:mc ≤ Ks:=by omega
  have hb2:=build_mono hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeA M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, SubRefuteFrom p.1 A (p.2 - 1))
    (hR:∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l),
      ∀ zs:List ℕ, zs.length ≤ K →
        ¬ livePor (bopM M) (uopM M) (gTF &&& M) 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req:=by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = gTF &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (Lz.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0, 0)).1 = u &&& (Lz.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0, 0)).1 = (Lz.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ Pz:=by
          simp only [Pz, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F:ℕ:=2 ^ (mkPairs gMF gTF (List.range NM)).length - 1
theorem coverTop {K:ℕ} {masks:List ℕ}
    (hcov:(checkNodeS gMF gTF (Nat.xor gMF gTF) m60F 0 0 K [] &&
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all
      (fun (s:St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& gMF)))) = true)
    (every:∀ m ∈ masks, RootFree gMF (inpA m) K (inpA m)):SubRefuteFrom gMF INP_ALL K:=by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩:=hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req:=[]) (checkNodeA_mk (A:=INP_ALL) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl':=List.mem_filter.mp hl
  have hok:okRoot m60F 0 0 K l = true:=((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub:=List.mem_sublists.mp hl'.1
  have hmem:(⟨0, Nat.sub 0 (sumC l), l⟩:St) ∈
      (((mkInpwA gMF gTF [] INP_ALL).sublists.filter (okRoot m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))):=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩:=List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e:l.map W.tt = (inpA m).map (· &&& gMF):=beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx':=hx
    obtain ⟨w, hw, rfl⟩:=List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩:=mem_mkInpwA (hlsub.subset hw)
    have htt:w.tt = y &&& gMF:=by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [land_eq, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [land_eq, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev bank (m a k:Nat):=SubRefuteFrom m (inpA a) k
abbrev root (a:Nat):=RootFree gMF (inpA a) 13 (inpA a)
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 13:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute gMF 13) (C:Circuit) (hF:∀ g ∈ C.gates, okGateN g) (hs:C.size ≤ 13)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (6661853679:ℕ).testBit (6 * u.val + v.val)) C):False:=by
  have hinv:∀ i, inAvailM gMF (avM gMF) (beh X_FULL i):=by
    intro i; by_cases h:i < 12
    · have hm:=List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0:beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1:beh X_FULL i = gMF
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩:=List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin:beh (stepAll C.gates X_FULL) C.output = gTF:=by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:=build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM gMF) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:SubRefute gMF 13) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (6661853679:ℕ).testBit (6 * u.val + v.val)) C):14 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_125334__k14_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125334__k14_aux
namespace PEqualNP.Outside.V_meta_125334__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E:Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: stepOk (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ stepOk (bopM E) (uopM E) (a.image f) w:=by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E:=by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y:=by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ stepOk (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w:=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [restrict_and,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [restrict_or,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [restrict_xor sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), liveTrace (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ liveTrace (bopM E) (uopM E) y vs (s.image f):=by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [liveTrace]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr:r ⊆ s:=by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=6661853679+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=6661853679 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=6661853679+68719476736*j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y%(68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def sFV (Q:Nat) (M:ℕ) (A:List ℕ) (k:ℕ):Prop:=
  ¬ build (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def rFV (Q:Nat) (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop:=
  ∀ (zs:List ℕ) (S:Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem subRefuteFrom_of_rootFreeV {M K:ℕ} {A:List ℕ} (h:rFV Q M A K []) :
    sFV Q M A K:=by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩:=exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def checkNodeAV (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M Pz Lz) &&
  A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = Q &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (Lz.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0, 0)).1 = u &&& (Lz.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0, 0)).1 = (Lz.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ Pz:=by
          simp only [Pz, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1:=noptF_complete (avF:=fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (Iz - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0, Nat.sub Iz (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nilV (M:ℕ) (p:List W → Bool) (L:List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p:=by
  have h:(fun l => reqIn M [] l && p l) = p:=by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatAV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeV (req:=[]) hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
def checkNodeSV (Q:Nat) (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)):Bool:=
  let Pz:=mkPairs M Tz (List.range NM)
  Nat.beq (Nat.land M gMF) M &&
  Nat.beq Tz (Nat.land Q M) && !Nat.beq Tz 0 && !Nat.beq Tz M &&
  Nat.beq Uz (Nat.xor M Tz) &&
  Nat.beq mQ (2 ^ Pz.length - 1) &&
  Nat.beq Gz (pkG Lz.length) &&
  Nat.beq Iz (packedBInit K Lz) &&
  Nat.ble K 15 &&
  Lz.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M Tz Uz mQ Gz Iz K:ℕ) (Lz:List (ℕ × ℕ)) (inpw:List W)
    (A:List ℕ) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A =
      (checkNodeSV Q M Tz Uz mQ Gz Iz K Lz &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M Tz (List.range NM)) Lz) &&
      A.all (fun x => let y:=Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)):=rfl
theorem checkNodeA_mkV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (h:checkNodeSV Q M Tz Uz mQ Gz Iz K Lz = true) :
    checkNodeAV Q M Tz Uz mQ Gz Iz K Lz (mkInpwA M Tz Lz A) A = true:=by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩:=mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M Tz Lz A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0:Nat.beq (Nat.land x M) 0
    · cases h1:Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩:=mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem ePV {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    (hchk:checkNodeSV Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:(((mkInpwA M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !noptF M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAV (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125334__k14_aux
namespace PEqualNP.Outside.V_meta_125334__k14_aux
abbrev V (M T:Nat) (A:List Nat) (k:Nat):=
 ¬build (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool:=
 let f:=permGateWord (unpackSw code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (unpackSw code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop:=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤13 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (13≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vkill d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vkill,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv:∀ w ∈ U.toFinset, inAvailM m (avMA m U) (w &&& m):=by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=liveTrace_proj_submat sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (build_mono hb (by omega))
lemma extension (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:gMF &&& Ext d=gMF)
    (ok:(inpA a).all (fun w=> f (w &&& gMF) &&& gMF == w &&& gMF)=true)
    (eq: (avMA gMF (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es:S = avMA gMF (inpA a):=by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& gMF=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (livePor_to_trace tr) hok
 have et:gTF &&& gMF=gTF:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125334__k14_aux
namespace PEqualNP.Outside.V_meta_125334__k14_aux
abbrev Entry:=Nat × Nat × List Nat
def validB (M T:Nat) (b:Entry):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ sFV T b.1 b.2.2 b.2.1
def verifyB (M T:Nat) (b:Entry):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(mkPairs m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && checkNodeSV T m t (m ^^^ t) q 0 0 k [] &&
 (((mkInpwA m t [] b.2.2).sublists.filter (okRoot q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !noptF m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:Entry} (h:verifyB M T b=true):validB M T b:=by
 simp only [verifyB,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,ePV hk Nz hv⟩
def evB (b:Entry) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (isFlatOn b.1)).length)) &&
 words.all (fun x=>isFlatOn b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → liveTrace (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:Entry} (h:validB M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,inAvailM b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (isFlatOn_iff _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (isFlatOn b.1)).toFinset=xs.toFinset.filter (fun w=>isFlatOn b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (isFlatOn b.1))
  change (xs.filter (isFlatOn b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=liveTrace_proj_submat hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (build_mono hv (by omega))
inductive TreeB where
| leaf:Entry → TreeB
| bZ:Nat → TreeB → TreeB → TreeB
def treeOK (M T:Nat):TreeB → Bool
| .leaf b => verifyB M T b
| .bZ _ l r => treeOK M T l && treeOK M T r
def pickB (x:Nat):TreeB → Entry
| .leaf b => b
| .bZ n l r => if x < Nat.shiftLeft 1 n then pickB x l else pickB x r
lemma goodPick {M T} (t:TreeB) (x:Nat) (h:treeOK M T t=true):validB M T (pickB x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | bZ a l r il ir =>
  simp only [treeOK,Bool.and_eq_true] at h
  simp only [pickB];split
  · exact il h.1
  · exact ir h.2
def selectB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=> if x=0 then false else evB (pickB x t) k ws
lemma safePick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (selectB t key):=by
 intro k ws zs nd tr hl
 unfold selectB
 rw [st_eq]
 split
 · rfl
 · exact safeB (goodPick t _ h) k ws zs nd tr hl
def packedB (rep mask p q r s lb:Nat) (k:Nat) (ws:List W):Nat:=
 stT (Nat.shiftLeft rep 39) fun hi=>
 stT (Nat.shiftLeft rep 10) fun gate=>
 Nat.land gate (List.rec (motive:=fun _=>Nat)
   (Nat.add lb (Nat.mul rep (Nat.sub 1024 k)))
   (fun w _ prev =>
    stT (Nat.land mask (Nat.mul w.tt rep)) fun v=>
    stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
    stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun allowed=>
    Nat.sub (Nat.add prev (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor flat allowed))) 34)) ws)
def listB:TreeB → List Entry
 | .leaf x => [x]
 | .bZ _ a b => listB a ++ listB b
def packB (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 40)) l
def marker (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>
 stT (packB (fun b=>b.2.1) a) fun k=>packedB rep m p q r s k
def vetoF (f:Nat → List W → Bool) (cell Tz Uz mQ Gz:ℕ):ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW Tz ws)
    (fun k ih =>
      Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W Tz Uz ws)
        (fun k1 _ =>
          Nat.rec (motive:=fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell Tz Uz ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (stepF cell Tz mQ Gz (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M Tz:ℕ} {avF:ℕ → Finset ℕ} {Pz:List (ℕ × ℕ)} {Lz:List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (ht0:Tz ≠ 0) (ht1:Tz ≠ M)
    (hp:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false)
    (hL_ok:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avF p.1)) :
    ∀ (k ls pz:ℕ) (zs:List ℕ) (ws:List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M Pz Lz w) →
      LaneInv avF Lz k pz ws →
      livePor (bopM M) (uopM M) Tz ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vetoF f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) k ls pz ws = true:=by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0:zs = []:=List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩:=singleton_list_map hnd hpor
    simp [vetoF, isGoalW_eq, hx]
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
        change Bool.rec (motive:=fun _=>Bool) (stepF M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (vetoF f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (livePor_to_trace hpor) hle]
        dsimp only
        have hst:=stepF_eq M Tz (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)
          (vetoF f M Tz (M ^^^ Tz) (2 ^ Pz.length - 1) (pkG Lz.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg:ws.map W.tt = [Tz]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩:=step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A req:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    rFV Q M A K req:=by
  unfold checkNodeAV at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩:=hchk
  have ht0:Tz ≠ 0:=fun he => by simp [he] at ht0_b
  have ht1:Tz ≠ M:=fun he => by simp [he] at ht1_b
  let Pz:=mkPairs M Tz (List.range NM)
  have hpairs:∀ pq ∈ Pz, M.testBit pq.1 = true ∧ Tz.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ Tz.testBit pq.2 = false:=valid_mkPairs M Tz (List.range NM)
  have hL_props:∀ p ∈ Lz, p.1 &&& M = p.1 ∧ Tz &&& p.1 ≠ 0 ∧ Tz &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (Tz &&& p.1) (p.2 - 1) (avMA p.1 A):=by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩:=hL_chk p hp
    have htp_eq:Tz &&& p.1 = Q &&& p.1:=by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd:∀ p ∈ Lz, 1 ≤ p.2 ∧ p.2 ≤ 16 + K:=by
    intro p hp
    have hc:=hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:=inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub:l ∈ inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
  have hl_nd:(l.map W.tt).Nodup:=by
    have hsubl:(l.map W.tt).Sublist (inpw.map W.tt):=List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l:∀ w ∈ l, WWF M Pz Lz w:=fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs:(l.map W.tt).toFinset = S:=by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av:=hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩:=List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor':livePor (bopM M) (uopM M) Tz 0 zs (l.map W.tt).toFinset:=hl_fs ▸ hpor
  have htr':=livePor_to_trace hpor'
  have hcard_l:l.length ≤ K + 1:=by
    have:=liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi:=packedBInit_props K Lz (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have:=(hL_bnd p hp).2; omega⟩)
  have hsc:=sumC_props hwf_l (by omega)
  have hsub_bi:=laneVal_sub_packed Lz.length (packedBInit K Lz) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:=hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
  have hinv_l:LaneInv (fun M' => avMA M' A) Lz K (Iz - sumC l) l:=by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem:Lz.getD idx (0, 0) ∈ Lz:=by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:=hL_props _ hmem
    have hlb:=hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl:=(hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (Lz.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw:w ∈ inpw:=(List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩:=List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm:w.tt &&& (Lz.getD idx (0, 0)).1 = u &&& (Lz.getD idx (0, 0)).1:=by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0:u &&& (Lz.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1:u &&& (Lz.getD idx (0, 0)).1 = (Lz.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l:(Iz - sumC l) &&& Gz = Gz:=by
    rw [hguard]
    exact laneInv_guard (avF:=fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne:l.isEmpty = false:=by
    cases hl:l
    · exfalso
      have h1:=ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos:0 < Pz.length:=by
        have hpos:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = true:=by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg:∃ b < NM, M.testBit b = true ∧ Tz.testBit b = false:=by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb':b < NM
          · by_cases hMb:M.testBit b = true
            · have htb:Tz.testBit b = true:=by
                cases h:Tz.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0:M.testBit b = false:=Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb:M.testBit b = false:=by
              have:=congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩:=hpos
        obtain ⟨q, hq1, hq2, hq3⟩:=hneg
        have hmem:(p, q) ∈ Pz:=by
          simp only [Pz, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow:1 < 2 ^ Pz.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok:okRoot mQ Gz Iz K l = true:=by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen:Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l:reqIn M req l = true:=by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS:=hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root:l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot mQ Gz Iz K l):=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1:=vetoF_complete (avF:=fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (Iz - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2:=List.all_eq_true.mp hRoots ⟨0, Nat.sub Iz (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vetoF f M Tz Uz mQ Gz K 0 (Iz - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {inpw:List W}
    {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeAV Q M Tz Uz mQ Gz Iz K Lz inpw A = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:((inpw.sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=by
  refine subRefuteFrom_of_rootFreeV (prove_rootFreeVX (req:=[]) safe hchk hL ?_)
  rw [filter_reqIn_nilV]; exact hRoots
theorem ePX {M Tz Uz mQ Gz Iz K:ℕ} {Lz:List (ℕ × ℕ)} {A:List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M Tz f) (hchk:checkNodeSV Q M Tz Uz mQ Gz Iz K Lz = true)
    (hL:∀ p ∈ Lz, sFV Q p.1 A (p.2 - 1))
    (hRoots:(((mkInpwA M Tz Lz A).sublists.filter (okRoot mQ Gz Iz K)).map
      (fun l => (⟨0, Nat.sub Iz (sumC l), l⟩:St))).all
      (fun (s:St) => !vetoF f M Tz Uz mQ Gz K s.ls s.pz s.ws) = true) :
    sFV Q M A K:=
  prove_submatAVX safe (checkNodeA_mkV hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125334__k14_aux
namespace PEqualNP.Outside.V_meta_125334__k14_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (13≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
abbrev qa0:List Nat:=[15,240,61440,21845,26214]
abbrev qa1:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa2:List Nat:=[56,448,73,146]
abbrev qa3:List Nat:=[240,3840,61440,4369,8738,17476,34952]
abbrev qa4:List Nat:=[56,448,73,146,292]
abbrev qa5:List Nat:=[15,240,3840,983040,69905,279620,559240]
abbrev qa6:List Nat:=[15,240,1365,1638]
abbrev qa7:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa8:List Nat:=[31,992,31744,33825,67650,270600,541200]
abbrev qa9:List Nat:=[15,240,61440,983040,349525,419430]
abbrev qa10:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa11:List Nat:=[15,240,3840,983040,349525,419430]
abbrev qa12:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa13:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa14:List Nat:=[15,3840,61440,21845,26214]
abbrev qa15:List Nat:=[31,992,31744,32505856,1040187392,173184165,207820998,277094664]
abbrev qa16:List Nat:=[12,48,21]
abbrev qa17:List Nat:=[15,240,273,1092,2184]
abbrev qa18:List Nat:=[15,240,3840,983040,69905,139810,279620]
abbrev qa19:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa20:List Nat:=[56,448,73,292]
abbrev qa21:List Nat:=[31,992,31744,32505856,1082401,4329604,8659208,17318416]
abbrev qa22:List Nat:=[56,448,3584,585,1170,2340]
abbrev qa23:List Nat:=[15,3840,1365,1638]
abbrev qa24:List Nat:=[31,992,31744,169125,202950,270600]
abbrev qa25:List Nat:=[31,992,31744,33825,67650,135300,541200]
abbrev qa26:List Nat:=[56,448,3584,1170,2340]
abbrev qa27:List Nat:=[15,240,3840,61440,4369,17476,34952]
abbrev qa28:List Nat:=[15,240,3840,983040,69905,139810,559240]
abbrev qa29:List Nat:=[63,4032,258048,1056964608,17043521,34087042,136348168,272696336,545392672]
abbrev qa30:List Nat:=[240,3840,273,546,1092,2184]
abbrev qa31:List Nat:=[240,3840,61440,4369,8738,17476]
abbrev qa32:List Nat:=[15,3840,273,1092,2184]
abbrev qa33:List Nat:=[240,3840,61440,983040,69905,139810,279620,559240]
abbrev qa34:List Nat:=[7,56,73,292]
abbrev qa35:List Nat:=[17179871317,17040034,8634044416,1476429056,2153267208,1073954819,36784046116,12885427344,34908160,673186376]
abbrev qa36:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa37:List Nat:=[15,3840,61440,983040,69905,139810,559240]
abbrev qa38:List Nat:=[15,240,3840,983040,69905,139810,279620,559240]
abbrev qa39:List Nat:=[7,448,146,219]
abbrev qa40:List Nat:=[31,992,31744,32505856,1040187392,34636833,69273666,138547332,277094664]
abbrev qa41:List Nat:=[15,240,3840,61440,8738,17476,34952]
abbrev qa42:List Nat:=[15,3840,61440,983040,69905,139810,279620,559240]
abbrev qa43:List Nat:=[15,240,61440,4369,8738,17476,34952]
abbrev qa44:List Nat:=[15,240,3840,21845,26214]
abbrev qa45:List Nat:=[15,3840,273,546,2184]
abbrev qa46:List Nat:=[31,992,31744,1015808,1082401,2164802,4329604,17318416]
abbrev qa47:List Nat:=[56,448,146,292]
abbrev qa48:List Nat:=[31,992,31744,1015808,33825,135300,270600,541200]
abbrev qa49:List Nat:=[240,3840,61440,8738,17476,34952]
abbrev qa50:List Nat:=[15,240,61440,983040,139810,279620,559240]
abbrev qa51:List Nat:=[15,240,3840,1365,1638]
abbrev qa52:List Nat:=[31,992,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa53:List Nat:=[7,56,73,146]
abbrev qa54:List Nat:=[15,240,273,546,1092]
abbrev qa55:List Nat:=[240,3840,273,1092,2184]
abbrev qa56:List Nat:=[7,448,3584,28672,9362,18724]
abbrev qa57:List Nat:=[15,240,3840,983040,139810,279620,559240]
abbrev qa58:List Nat:=[31,992,1015808,33825,67650,270600,541200]
abbrev qa59:List Nat:=[15,240,3840,4369,8738,17476,34952]
abbrev qa60:List Nat:=[7,56,448,28672,4681,18724]
abbrev qa61:List Nat:=[15,240,273,546,1092,2184]
abbrev qa62:List Nat:=[240,3840,61440,4369,17476,34952]
abbrev qa63:List Nat:=[15,3840,61440,8738,17476,34952]
abbrev qa64:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,8659208]
abbrev qa65:List Nat:=[15,85,102]
abbrev qa66:List Nat:=[31,992,5285,6342,8456]
abbrev qa67:List Nat:=[56,448,3584,585,1170]
abbrev qa68:List Nat:=[15,240,3840,273,546,2184]
abbrev qa69:List Nat:=[56,448,3584,585,2340]
abbrev qa70:List Nat:=[15,240,3840,8738,17476,34952]
abbrev qa71:List Nat:=[240,3840,546,1092,2184]
abbrev qa72:List Nat:=[7,448,3584,585,1170,2340]
abbrev qa73:List Nat:=[7,56,146,292]
abbrev qa74:List Nat:=[7,56,448,1170,2340]
abbrev qa75:List Nat:=[7,448,3584,585,1170]
abbrev qa76:List Nat:=[56,448,3584,28672,4681,9362]
abbrev qa77:List Nat:=[15,240,61440,4369,8738,17476]
abbrev qa78:List Nat:=[992,31744,1015808,33825,67650,270600,541200]
abbrev qa79:List Nat:=[7,56,3584,2925,3510]
abbrev qa80:List Nat:=[31,992,1015808,32505856,5412005,6494406,8659208]
abbrev qa81:List Nat:=[15,240,3840,61440,21845,26214]
abbrev qa82:List Nat:=[31,992,31744,32505856,5412005,6494406,8659208]
abbrev qa83:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa84:List Nat:=[7,56,3584,585,1170]
abbrev qa85:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa86:List Nat:=[7,56,448,73,146]
abbrev qa87:List Nat:=[15,240,3840,273,1092,2184]
abbrev qa88:List Nat:=[15,3840,61440,4369,8738,17476,34952]
abbrev qa89:List Nat:=[2050,8200,26624]
abbrev qa90:List Nat:=[15,240,61440,8738,13107,17476]
abbrev qa91:List Nat:=[7,56,448,3584,585,1170]
abbrev qa92:List Nat:=[15,240,61440,983040,69905,139810,279620]
abbrev qa93:List Nat:=[15,240,61440,983040,69905,139810,559240]
abbrev qa94:List Nat:=[15,240,273,546,2184]
abbrev qa95:List Nat:=[7,448,3584,1170,2340]
abbrev qa96:List Nat:=[7,56,3584,585,2340]
abbrev qa97:List Nat:=[15,240,3840,546,1092,2184]
abbrev qa98:List Nat:=[7,56,448,3584,1170,2340]
abbrev qa99:List Nat:=[7,448,3584,28672,4681,9362,18724]
abbrev qa100:List Nat:=[7,56,448,28672,9362,18724]
abbrev qa101:List Nat:=[31,992,1057,2114,8456,16912]
abbrev qa102:List Nat:=[7,56,448,28672,4681,9362]
abbrev qa103:List Nat:=[15,3840,61440,13107,8738,17476]
abbrev qa104:List Nat:=[31,992,1015808,169125,202950,270600]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=68719476735
abbrev qn2:Nat:=1073741823
abbrev qn3:Nat:=34359738367
abbrev qn4:Nat:=72381559
abbrev qn5:Nat:=16142408951
abbrev qn6:Nat:=9223372036854775807
abbrev qn7:Nat:=34905131040
abbrev qn8:Nat:=4294967295
abbrev qn9:Nat:=2233928386592
abbrev qn10:Nat:=18446744073709551615
abbrev qn11:Nat:=17179871236
abbrev qn12:Nat:=633825300114114700748351602687
abbrev qn13:Nat:=79228162514264337593543950335
abbrev qn14:Nat:=1152921504606846975
abbrev qn15:Nat:=139620524162
abbrev qn16:Nat:=2181570690
abbrev qn17:Nat:=274878164992
abbrev qn18:Nat:=1056964608
abbrev qn19:Nat:=67645734912
abbrev qn20:Nat:=1090785345
abbrev qn21:Nat:=4363141380
abbrev qn22:Nat:=8726282760
abbrev qn23:Nat:=17452565520
abbrev qn24:Nat:=17179869252
abbrev qn25:Nat:=36515610628
abbrev qn26:Nat:=69810262081
abbrev qn27:Nat:=279241048324
abbrev qn28:Nat:=558482096648
abbrev qn29:Nat:=1116964193296
abbrev qn30:Nat:=767725404864
abbrev qn31:Nat:=68719476799
abbrev qn32:Nat:=137438957504
abbrev qn33:Nat:=1100568592384
abbrev qn34:Nat:=2266668990464
abbrev qn35:Nat:=36028797018963967
abbrev qn36:Nat:=17179869249
abbrev qn37:Nat:=620622774464
abbrev qn38:Nat:=3710851964982
abbrev qn39:Nat:=549772328960
abbrev qn40:Nat:=206158626848
abbrev qn41:Nat:=481036536880
abbrev qn42:Nat:=55616679987
abbrev qn43:Nat:=34368127012
abbrev qn44:Nat:=18014398509481983
abbrev qn45:Nat:=2405769031680
abbrev qn46:Nat:=2886922838016
abbrev qn47:Nat:=2442762651840
abbrev qn48:Nat:=2269890216128
abbrev qn49:Nat:=2611977805824
abbrev qn50:Nat:=1954679881728
abbrev qn51:Nat:=1104007921664
abbrev qn52:Nat:=1884417013440
abbrev qn53:Nat:=1326071153856
abbrev qn54:Nat:=2594160443440
abbrev qn55:Nat:=2267742928928
abbrev qn56:Nat:=1306240485538
abbrev qn57:Nat:=1168231301152
abbrev qn58:Nat:=1443109208098
abbrev qn59:Nat:=2854014681122
abbrev qn60:Nat:=3267405691107
abbrev qn61:Nat:=3369993333393829974333376885877453834204643052817571560137951281151
abbrev qn62:Nat:=17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492607
abbrev qn63:Nat:=1267650600228229401496703205375
abbrev qn64:Nat:=91343852333181432387730302044767688728495783935
abbrev qn65:Nat:=1427247692705959881058285969449495136382746623
def cvC (d:Nat) (U:List Nat) (L:List CellC):Bool:=
 L.all (chkC d U) && (List.range (2^d)).all (fun j=>L.any (fun b=>Y j &&& b.1 == b.2.1))
lemma coverC {d:Nat} {U:List Nat} {L:List CellC}
 (h:cvC d U L=true) (hs:∀b∈L,V b.1 b.2.1 U b.2.2):
 ∀j∈List.range (2^d),Cut d j U:=by
 simp only [cvC,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at h
 intro j hj
 obtain ⟨b,hb,eq⟩:=h.2 j hj
 have ok:=h.1 b hb
 apply vcut (m:=b.1) (k:=b.2.2)
 · unfold vkill;rw [eq];exact ok
 · rw [eq];exact hs b hb
lemma subroot {a z:Nat} (hh:(inpA a).all (fun x=>(inpA z).contains x)=true)
 (hb:bank gMF z 13):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
lemma vlow {m t k n:Nat} {A:List Nat} (h:V m t A n) (le:k≤n):V m t A k:=
 fun x=>h (build_mono x le)
lemma trC (i:Nat) {M T M' T' k} {A A'} (h:V M' T' A' k) (e:vt i M M' T T' A A'=true):
 V M T A k:=vtr i e h
def allowedB (x:Nat):List Nat → Bool:=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):allowedB x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (allowedB x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool:=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (allowedB x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (isFlatOn m)).length ∧
 (ws.map W.tt).all (fun x=>isFlatOn m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (allowedB x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [st_eq,land_eq] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=isFlatOn m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [orB_eq,isFlatOn]
   rw [hh,allowedBeq] at h
   cases hf:isFlatOn m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def speedB (t:TreeB) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=pickB x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma speedPick {M T} {t:TreeB} (key:Nat → List W → Nat) (h:treeOK M T t=true):
 Safe M T (speedB t key):=by
 intro k ws zs nd tr hl
 unfold speedB
 rw [st_eq]
 cases Nat.beq (key k ws) 0
 · let b:=pickB (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 39))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 34)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 39)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packB (fun b=>b.2.2.getD i 0) a
 stT (packB (fun _=>1) a) fun rep=>
 stT (packB Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packB (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
abbrev us2047:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn26, qn15, qn27, qn28, qn29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0:V 15 6 [12,5] 3:=ePV (Q:=6) (M:=15) (A:=[12,5]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1:V 15 6 qa16 3:=trC 0x0 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2:V 63 22 qa16 4:=ePV (Q:=22) (M:=63) (A:=qa16) (K:=4) (Tz:=22) (Uz:=41) (mQ:=511) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc z1 Nz) (by decide +kernel)
lemma z3:V 365 76 qa2 4:=trC 0x82144206203185 z2 (by decide +kernel)
lemma z4:V 51 18 qa16 3:=trC 0x144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z5:V 63 18 qa16 4:=ePV (Q:=18) (M:=63) (A:=qa16) (K:=4) (Tz:=18) (Uz:=45) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(51,4)]) (by decide +kernel) (bc z4 Nz) (by decide +kernel)
lemma z6:V 438 132 qa2 4:=trC 0x821442060811031c5 z5 (by decide +kernel)
lemma z7:V 63 12 qa2 4:=trC 0x82084006103 z5 (by decide +kernel)
lemma z8:V 455 196 qa2 4:=trC 0x820040862011831c5 z2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9:V 511 204 qa2 6:=ePV (Q:=204) (M:=511) (A:=qa2) (K:=6) (Tz:=204) (Uz:=307) (mQ:=qn0) (Gz:=8521760) (Iz:=8788065) (Lz:=[(365,5),(438,5),(63,5),(455,5)]) (by decide +kernel) (bc z3 (bc z6 (bc z7 (bc z8 Nz)))) (by decide +kernel)
lemma z10:V 3024395176704 2199224582400 us2047 6:=trC 0xa439c29812c62452047496c8687 z9 (by decide +kernel)
lemma z11:V 2405768890560 2199040032960 us2047 6:=trC 0xa439429017466456042c9 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12:V 15 9 [12,5] 3:=ePV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z13:V 54 34 qa2 3:=trC 0x82081144103 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z14:V 511 106 qa2 6:=ePV (Q:=106) (M:=511) (A:=qa2) (K:=6) (Tz:=106) (Uz:=405) (mQ:=qn0) (Gz:=32) (Iz:=34) (Lz:=[(54,4)]) (by decide +kernel) (bc z13 Nz) (by decide +kernel)
lemma z15:V qn45 137455865856 us2047 6:=trC 0xa43901942749607648446304345 z14 (by decide +kernel)
lemma z16:V 3489660928050 1101659111458 us2047 6:=trC 0xa43941a028c97c7888a04 z14 (by decide +kernel)
lemma z17:V qn46 137573335040 us2047 6:=trC 0xa439c19427496c76484463c4345 z14 (by decide +kernel)
lemma z18:V 45 12 qa2 3:=trC 0x82144143 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19:V 63 39 qa16 4:=ePV (Q:=39) (M:=63) (A:=qa16) (K:=4) (Tz:=39) (Uz:=24) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z20:V 438 278 qa2 4:=trC 0x821442060811031c5 z19 (by decide +kernel)
lemma z21:V 455 326 qa2 4:=trC 0x820040862011831c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22:V 511 350 qa2 6:=ePV (Q:=350) (M:=511) (A:=qa2) (K:=6) (Tz:=350) (Uz:=161) (mQ:=262143) (Gz:=133152) (Iz:=137314) (Lz:=[(45,4),(438,5),(455,5)]) (by decide +kernel) (bc z18 (bc z20 (bc z21 Nz))) (by decide +kernel)
lemma z23:V 2405181831360 2336462344384 us2047 6:=trC 0xa439019424493073482c6304345 z22 (by decide +kernel)
lemma z24:V 54 20 qa2 3:=trC 0x82081144103 z0 (by decide +kernel)
lemma z25:V 390 132 qa2 3:=trC 0x820812041c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26:V 511 157 qa2 6:=ePV (Q:=157) (M:=511) (A:=qa2) (K:=6) (Tz:=157) (Uz:=354) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(54,4),(390,4)]) (by decide +kernel) (bc z24 (bc z25 Nz)) (by decide +kernel)
lemma z27:V qn47 qn48 us2047 6:=trC 0xa439429018c97c87872c67c5784 z26 (by decide +kernel)
lemma z28:V qn49 137506209792 us2047 6:=trC 0xa43981942749687648446384345 z14 (by decide +kernel)
lemma z29:V 3024406708224 2748981444608 us2047 6:=trC 0xa439829c15c95085477466856c4 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30:V 63 7 qa16 3:=ePV (Q:=7) (M:=63) (A:=qa16) (K:=3) (Tz:=7) (Uz:=56) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z31:V 2605 13 qa67 3:=trC 0x822c62c42452c3 z30 (by decide +kernel)
lemma z32:V 438 278 qa67 4:=trC 0x821442060811031c5 z19 (by decide +kernel)
lemma z33:V 3462 1286 qa67 4:=trC 0x822c42060812831c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z34:V 4095 1375 qa67 7:=ePV (Q:=1375) (M:=4095) (A:=qa67) (K:=7) (Tz:=1375) (Uz:=2720) (mQ:=qn8) (Gz:=133152) (Iz:=141475) (Lz:=[(2605,4),(438,5),(3462,5)]) (by decide +kernel) (bc z31 (bc z32 (bc z33 Nz))) (by decide +kernel)
lemma z35:V 2442762795200 2407329304768 us2047 7:=trC 0xa438cc8c644990178a1843079427cb1c5348 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36:V 511 177 qa53 5:=ePV (Q:=177) (M:=511) (A:=qa53) (K:=5) (Tz:=177) (Uz:=334) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z37:V 48048 10768 qa1 5:=trC 0x3c93073483431011422c63c4245 z36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38:V 511 53 qa53 4:=ePV (Q:=53) (M:=511) (A:=qa53) (K:=4) (Tz:=53) (Uz:=458) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z39:V 4039 389 [7,56,448,585,1170] 4:=trC 0x2c92c6247244288285 z38 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40:V 4095 397 [7,56,448,585,1170] 6:=ePV (Q:=397) (M:=4095) (A:=[7,56,448,585,1170]) (K:=6) (Tz:=397) (Uz:=3698) (mQ:=qn3) (Gz:=32) (Iz:=33) (Lz:=[(4039,5)]) (by decide +kernel) (bc z39 Nz) (by decide +kernel)
lemma z41:V 56797 3097 qa1 6:=trC 0x3cc1c60c33c938b1850c238830a1843c7 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z42:V 65535 11803 qa1 8:=ePV (Q:=11803) (M:=65535) (A:=qa1) (K:=8) (Tz:=11803) (Uz:=53732) (mQ:=qn10) (Gz:=2080) (Iz:=2146) (Lz:=[(48048,6),(56797,7)]) (by decide +kernel) (bc z37 (bc z41 Nz)) (by decide +kernel)
lemma z43:V 3985729892026 549756043434 us2047 8:=trC 0xa502c814444ca0f28710340b94d4450413499ce246242a4a z42 (by decide +kernel)
lemma z44:V 3559454355507 70867161123 us2047 8:=trC 0xa508c814444ca0f88710340b94d7c504134990e78694a z42 (by decide +kernel)
lemma z45:V 2570 2050 qa31 3:=trC 0xc20c12c4243 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z46:V 511 11 qa2 4:=ePV (Q:=11) (M:=511) (A:=qa2) (K:=4) (Tz:=11) (Uz:=500) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z47:V 53469 21 qa31 4:=trC 0xc30c23c9388307386305304 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48:V 65535 11575 qa31 8:=ePV (Q:=11575) (M:=65535) (A:=qa31) (K:=8) (Tz:=11575) (Uz:=53960) (mQ:=qn6) (Gz:=2080) (Iz:=2276) (Lz:=[(2570,4),(53469,5)]) (by decide +kernel) (bc z45 (bc z47 Nz)) (by decide +kernel)
lemma z49:V 3001108576960 758061895872 us2047 8:=trC 0xa449c39019428d084f78d7ce2c82472452c644c8cb7897ca z48 (by decide +kernel)
lemma z50:V 61166 3114 qa18 6:=trC 0x3cc1c60c33c938b1850c238834a384381347 z40 (by decide +kernel)
lemma z51:V 978446 134154 qa18 6:=trC 0x3cc4c60c33c938b4850c238834a444441347 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52:V 4095 1067 qa84 6:=ePV (Q:=1067) (M:=4095) (A:=qa84) (K:=6) (Tz:=1067) (Uz:=3028) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z53:V 768944 133424 qa18 6:=trC 0x3c94cc1c34c630740a1013c434844b4c2405 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z54:V qn0 134459 qa18 9:=ePV (Q:=134459) (M:=qn0) (A:=qa18) (K:=9) (Tz:=134459) (Uz:=914116) (mQ:=qn12) (Gz:=133152) (Iz:=141474) (Lz:=[(61166,7),(978446,7),(768944,7)]) (by decide +kernel) (bc z50 (bc z51 (bc z53 Nz))) (by decide +kernel)
lemma z55:V 3559454358771 2147684579 us2047 9:=trC 0xa508d42c814444ca0f89328710340b90d79178590994e7d27c694a z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=extension 2047 6 us2047 (fun w:Nat=>if w=qn20 then qn26 else if w=qn16 then qn15 else if w=qn21 then qn27 else if w=qn22 then qn28 else if w=qn23 then qn29 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3024395176704,2199224582400,6),(2405768890560,2199040032960,6),(qn45,137455865856,6),(3489660928050,1101659111458,6),(qn46,137573335040,6),(2405181831360,2336462344384,6),(qn47, qn48,6),(qn49,137506209792,6),(3024406708224,2748981444608,6),(2442762795200,2407329304768,7),(3985729892026,549756043434,8),(3559454355507,70867161123,8),(3001108576960,758061895872,8),(3559454358771,2147684579,9)]) (by decide +kernel) (bc z10 (bc z11 (bc z15 (bc z16 (bc z17 (bc z23 (bc z27 (bc z28 (bc z29 (bc z35 (bc z43 (bc z44 (bc z49 (bc z55 Nz)))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn26, qn15, qn27, qn28, qn9]
lemma z56:V 1787142709248 137573269504 us3071 6:=trC 0xa039c19427096c76484063c4345 z14 (by decide +kernel)
lemma z57:V qn50 qn51 us3071 6:=trC 0xa039c29818868458047096c8687 z9 (by decide +kernel)
lemma z58:V 1924622450688 1649469816832 us3071 6:=trC 0xa039829c15895085477066856c4 z26 (by decide +kernel)
lemma z59:V 1305988902912 137455800320 us3071 6:=trC 0xa03901942709607648406304345 z14 (by decide +kernel)
lemma z60:V qn52 758061830336 us3071 8:=trC 0xa049c390194289084f78d7ce28824724528640c88b7897ca z48 (by decide +kernel)
lemma z61:V 1305670137024 1099511697600 us3071 6:=trC 0xa03282401949347906345304 z26 (by decide +kernel)
lemma z62:V qn53 1170378588352 us3071 6:=trC 0xa039429018897c87872867c5784 z26 (by decide +kernel)
lemma z63:V 1305670137024 1236950651072 us3071 6:=trC 0xa03901942409307348286304345 z22 (by decide +kernel)
lemma z64:V 3435974041650 1236950777890 us3071 6:=trC 0xa03a41942409447348106104945 z22 (by decide +kernel)
lemma z65:V 3489661132850 3438121517090 us3071 7:=trC 0xa0388c106409a418ca1044479427cb945348 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z66:V 4095 595 [15,3840,273,546,1092] 7:=ePV (Q:=595) (M:=4095) (A:=[15,3840,273,546,1092]) (K:=7) (Tz:=595) (Uz:=3500) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z67:V 1884416902848 qn37 us3071 7:=trC 0xa089469c790588c7ca84b789844a027c39c1 z66 (by decide +kernel)
lemma z68:V 3559454149824 qn48 us3071 7:=trC 0xa08946a4790588c7ca8cb7898c4a02883a41 z66 (by decide +kernel)
lemma z69:V 3917966478912 2748930064448 us3071 7:=trC 0xa08906a479c528ca4aa497046027436c1 z66 (by decide +kernel)
lemma z70:V 3822 3108 qa31 5:=trC 0xc90470881412c6244285 z36 (by decide +kernel)
lemma z71:V 60942 11268 qa31 5:=trC 0xc90470883c33413822c6244285 z36 (by decide +kernel)
lemma z72:V 48059 10544 qa31 6:=trC 0xc93cc1c33c600730a10104834b3c2305 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z73:V 15 6 [12,5,10] 3:=ePV (Q:=6) (M:=15) (A:=[12,5,10]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z74:V 45 12 qa4 3:=trC 0x820c3144 z73 (by decide +kernel)
lemma z75:V 54 20 qa4 3:=trC 0x41082103144 z73 (by decide +kernel)
lemma z76:V 390 132 qa4 3:=trC 0x410821c3204 z73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z77:V 511 156 qa4 6:=ePV (Q:=156) (M:=511) (A:=qa4) (K:=6) (Tz:=156) (Uz:=355) (mQ:=qn0) (Gz:=133152) (Iz:=141474) (Lz:=[(45,4),(54,4),(390,4)]) (by decide +kernel) (bc z74 (bc z75 (bc z76 Nz))) (by decide +kernel)
lemma z78:V 28791 8244 qa31 6:=trC 0x307348389104145306 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z79:V 65535 11572 qa31 8:=ePV (Q:=11572) (M:=65535) (A:=qa31) (K:=8) (Tz:=11572) (Uz:=53963) (mQ:=qn6) (Gz:=8521760) (Iz:=8788130) (Lz:=[(3822,6),(60942,6),(48059,7),(28791,7)]) (by decide +kernel) (bc z70 (bc z71 (bc z72 (bc z78 Nz)))) (by decide +kernel)
lemma z80:V qn52 551903400128 us3071 8:=trC 0xa049019429c389078d7ce84f28818528624740c7897ca88b z79 (by decide +kernel)
lemma z81:V 48048 10288 qa85 6:=trC 0x2012422c33073483c9104145346 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z82:V 4095 651 qa45 6:=ePV (Q:=651) (M:=4095) (A:=qa45) (K:=6) (Tz:=651) (Uz:=3444) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z83:V 65295 10251 qa85 6:=trC 0x2872052462c838b30934a3cc z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z84:V 65535 10299 qa85 8:=ePV (Q:=10299) (M:=65535) (A:=qa85) (K:=8) (Tz:=10299) (Uz:=55236) (mQ:=qn6) (Gz:=2080) (Iz:=2145) (Lz:=[(48048,7),(65295,7)]) (by decide +kernel) (bc z81 (bc z83 Nz)) (by decide +kernel)
lemma z85:V 3559454149875 2201170739427 us3071 8:=trC 0xa0b90994aa4c88f78d7ce8d0a07a051c6a48a03a44 z84 (by decide +kernel)
lemma z86:V 1605250057664 75162976704 us3071 8:=trC 0xa0b94998a90c58f4cd50e4908877c5806788a03781942884 z84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z87:V 511 25 qa53 3:=ePV (Q:=25) (M:=511) (A:=qa53) (K:=3) (Tz:=25) (Uz:=486) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z88:V 30576 784 qa10 3:=trC 0x389348307303142101286245384 z87 (by decide +kernel)
lemma z89:V 53469 25 qa10 3:=trC 0x3893c83073033c21013060c5 z87 (by decide +kernel)
lemma z90:V 56589 265 qa10 3:=trC 0x3893c83072832c23812860c5384 z87 (by decide +kernel)
lemma z91:V 60942 522 qa10 3:=trC 0x3893c83472832c22412860c52c4 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z92:V 65535 795 qa10 6:=ePV (Q:=795) (M:=65535) (A:=qa10) (K:=6) (Tz:=795) (Uz:=64740) (mQ:=qn14) (Gz:=8521760) (Iz:=9054370) (Lz:=[(30576,4),(53469,4),(56589,4),(60942,4)]) (by decide +kernel) (bc z88 (bc z89 (bc z90 (bc z91 Nz)))) (by decide +kernel)
lemma z93:V 31359933 163893 qa46 6:=trC 0x5cf61058e50d20724824624548b4cc44a6090c3444442 z92 (by decide +kernel)
lemma z94:V 14694862 12358 qa46 6:=trC 0x5c95cc0c33465871ca0c130454858b5c5 z52 (by decide +kernel)
lemma z95:V 11906059 41987 qa46 6:=trC 0x5c74850c634854b40904a5033c13c2544 z82 (by decide +kernel)
lemma z96:V 11906400 42080 qa46 6:=trC 0x5c748520634854b4095ca5033c1402544 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z97:V 511 13 [7,56,448,73,292] 3:=ePV (Q:=13) (M:=511) (A:=[7,56,448,73,292]) (K:=3) (Tz:=13) (Uz:=498) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z98:V 3549 25 qa68 3:=trC 0x2881850822c92860c32c72c4 z97 (by decide +kernel)
lemma z99:V 3822 522 qa68 3:=trC 0x1882850821892c60c32c7244241 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z100:V 511 139 qa86 4:=ePV (Q:=139) (M:=511) (A:=qa86) (K:=4) (Tz:=139) (Uz:=372) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z101:V 1911 531 qa68 4:=trC 0x289186287104248285 z100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z102:V 4095 539 qa68 6:=ePV (Q:=539) (M:=4095) (A:=qa68) (K:=6) (Tz:=539) (Uz:=3556) (mQ:=qn3) (Gz:=133152) (Iz:=137378) (Lz:=[(3549,4),(3822,4),(1911,5)]) (by decide +kernel) (bc z98 (bc z99 (bc z101 Nz))) (by decide +kernel)
lemma z103:V 4095 539 qa10 6:=trC 0x0 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z104:V 65535 539 qa10 6:=ePV (Q:=539) (M:=65535) (A:=qa10) (K:=6) (Tz:=539) (Uz:=64996) (mQ:=qn35) (Gz:=32) (Iz:=31) (Lz:=[(4095,7)]) (by decide +kernel) (bc z103 Nz) (by decide +kernel)
lemma z105:V 1014750 4182 qa25 6:=trC 0x48f34b2070c34d048c24810440d48948504144e40a406482 z104 (by decide +kernel)
lemma z106:V 3549 21 qa54 3:=trC 0x2c92882c72832c21010c6285284 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z107:V 4095 55 qa54 4:=ePV (Q:=55) (M:=4095) (A:=qa54) (K:=4) (Tz:=55) (Uz:=4040) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(3549,4)]) (by decide +kernel) (bc z106 Nz) (by decide +kernel)
lemma z108:V 492015 103 qa25 4:=trC 0x48c44b3c940a3c83c71453c6 z107 (by decide +kernel)
lemma z109:V 506895 5127 qa25 4:=trC 0x48c40b3c944a348487405306043 z107 (by decide +kernel)
lemma z110:V 3003 19 qa54 3:=trC 0x2c92482c72431421010c60c5 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z111:V 4095 83 qa54 4:=ePV (Q:=83) (M:=4095) (A:=qa54) (K:=4) (Tz:=83) (Uz:=4012) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(3003,4)]) (by decide +kernel) (bc z110 Nz) (by decide +kernel)
lemma z112:V 507360 5216 qa25 4:=trC 0x48c44b40a3c93c41c3182141348307486445 z111 (by decide +kernel)
lemma z113:V 1911 19 qa94 3:=trC 0x289248287283142101286285284 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z114:V 4095 27 qa94 4:=ePV (Q:=27) (M:=4095) (A:=qa94) (K:=4) (Tz:=27) (Uz:=4068) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(1911,4)]) (by decide +kernel) (bc z113 Nz) (by decide +kernel)
lemma z115:V 912411 1043 qa25 4:=trC 0x48b40a4cc3c93474c63884850c3484 z114 (by decide +kernel)
lemma z116:V 951229 53 qa25 4:=trC 0x48b44a4cc3c93c71c64484450c30c2444 z114 (by decide +kernel)
lemma z117:V 48059 307 qa1 4:=trC 0x3cc3cb0c91ca348347045304303 z107 (by decide +kernel)
lemma z118:V 56797 1301 qa1 4:=trC 0x3cc1cb0c93ca388085386304302 z107 (by decide +kernel)
lemma z119:V 61166 1062 qa1 4:=trC 0x3cc3cb1ca0c93441c31421413883c73c6385 z111 (by decide +kernel)
lemma z120:V 61695 55 qa1 4:=trC 0x3cc38b30934a z107 (by decide +kernel)
lemma z121:V 65295 1287 qa1 4:=trC 0x3cc34b30938a3c8387305346043 z107 (by decide +kernel)
lemma z122:V 65520 1328 qa1 4:=trC 0x3cc38b34a3091c41831421013c8387346305 z111 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z123:V 65535 1335 qa1 6:=ePV (Q:=1335) (M:=65535) (A:=qa1) (K:=6) (Tz:=1335) (Uz:=64200) (mQ:=qn6) (Gz:=qn7) (Iz:=35995916385) (Lz:=[(48059,5),(56797,5),(61166,5),(61695,5),(65295,5),(65520,5)]) (by decide +kernel) (bc z117 (bc z118 (bc z119 (bc z120 (bc z121 (bc z122 Nz)))))) (by decide +kernel)
lemma z124:V 507375 5223 qa25 6:=trC 0x49044f40e48d20820720620540c48b40a489 z123 (by decide +kernel)
lemma z125:V 913275 1139 qa25 6:=trC 0x48f4d040e4cd4074882c628520b24c40a4090c3404 z92 (by decide +kernel)
lemma z126:V 980925 5173 qa25 6:=trC 0x48f4d044e4cd20724824624544b48c4ca4490c34c44c2 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z127:V qn0 5239 qa25 8:=ePV (Q:=5239) (M:=qn0) (A:=qa25) (K:=8) (Tz:=5239) (Uz:=1043336) (mQ:=qn13) (Gz:=9150170671482912) (Iz:=9436115686537441) (Lz:=[(1014750,7),(492015,5),(506895,5),(507360,5),(912411,5),(951229,5),(507375,7),(913275,7),(980925,7)]) (by decide +kernel) (bc z105 (bc z108 (bc z109 (bc z112 (bc z115 (bc z116 (bc z124 (bc z125 (bc z126 Nz))))))))) (by decide +kernel)
lemma z128:V 33522687 163959 qa46 8:=trC 0x5d36145925515105ce60f58d54c50b z127 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z129:V 33554431 193655 qa46 10:=ePV (Q:=193655) (M:=33554431) (A:=qa46) (K:=10) (Tz:=193655) (Uz:=33360776) (mQ:=qn64) (Gz:=545392672) (Iz:=562968803) (Lz:=[(31359933,7),(14694862,7),(11906059,7),(11906400,7),(33522687,9)]) (by decide +kernel) (bc z93 (bc z94 (bc z95 (bc z96 (bc z128 Nz))))) (by decide +kernel)
lemma z130:V 4055439228667 151228651 us3071 10:=trC 0xa1871328910440ea597542ca14544f9566511c764c9d76d26481433cd915a50646a4b z129 (by decide +kernel)
lemma z131:V 48048 10512 qa36 5:=trC 0x1c91471083c33413022c6244 z36 (by decide +kernel)
lemma z132:V 61166 11270 qa36 6:=trC 0x1c93cc0c33c638a0c12843c834b385 z52 (by decide +kernel)
lemma z133:V 61695 8215 qa36 6:=trC 0x1c71c53cb38934a30c0c30c1 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z134:V 65535 11543 qa36 8:=ePV (Q:=11543) (M:=65535) (A:=qa36) (K:=8) (Tz:=11543) (Uz:=53992) (mQ:=qn10) (Gz:=133152) (Iz:=137314) (Lz:=[(48048,6),(61166,7),(61695,7)]) (by decide +kernel) (bc z131 (bc z132 (bc z133 Nz))) (by decide +kernel)
lemma z135:V 1884417011739 70867062795 us3071 8:=trC 0xa0889010440c9c784f10388b9467ce7ca90578d789 z134 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=extension 3071 6 us3071 (fun w:Nat=>if w=qn20 then qn26 else if w=qn16 then qn15 else if w=qn21 then qn27 else if w=qn22 then qn28 else if w=qn7 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1787142709248,137573269504,6),(qn50, qn51,6),(1924622450688,1649469816832,6),(1305988902912,137455800320,6),(qn52,758061830336,8),(1305670137024,1099511697600,6),(qn53,1170378588352,6),(1305670137024,1236950651072,6),(3435974041650,1236950777890,6),(3489661132850,3438121517090,7),(1884416902848, qn37,7),(3559454149824, qn48,7),(3917966478912,2748930064448,7),(qn52,551903400128,8),(3559454149875,2201170739427,8),(1605250057664,75162976704,8),(4055439228667,151228651,10),(1884417011739,70867062795,8)]) (by decide +kernel) (bc z56 (bc z57 (bc z58 (bc z59 (bc z60 (bc z61 (bc z62 (bc z63 (bc z64 (bc z65 (bc z67 (bc z68 (bc z69 (bc z80 (bc z85 (bc z86 (bc z130 (bc z135 Nz)))))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn26, qn15, qn27, qn29, qn9]
lemma z136:V 893356606272 549756862784 us3583 6:=trC 0x9c3902981546485504249188247 z9 (by decide +kernel)
lemma z137:V qn30 qn37 us3583 6:=trC 0x9c39429018497c87872467c5784 z26 (by decide +kernel)
lemma z138:V qn50 qn51 us3583 6:=trC 0x9c3981a028498078886c6684705 z14 (by decide +kernel)
lemma z139:V 767909954240 758212722880 us3583 7:=trC 0x9c384c2466c990178a1846079427cb1c5648 z34 (by decide +kernel)
lemma z140:V 2818186414656 2199174250560 us3583 6:=trC 0x9c3901a422492c86c6604745 z14 (by decide +kernel)
lemma z141:V 755914289856 549755850944 us3583 6:=trC 0x9c32423c1949347906345304 z26 (by decide +kernel)
lemma z142:V 755914289856 687194804416 us3583 6:=trC 0x9c39019423c9307348246304345 z22 (by decide +kernel)
lemma z143:V 1884417011739 70867062795 us3583 8:=trC 0x9d08489cca0f88710340b94d7c504134990e78694a z42 (by decide +kernel)
lemma z144:V 962076401664 137440051200 us3583 6:=trC 0x9c39819425495074c83c6384345 z14 (by decide +kernel)
lemma z145:V 1814623682586 1101659111434 us3583 6:=trC 0x9c3941a028497c78880c6a04 z14 (by decide +kernel)
lemma z146:V 1884417013467 2147586251 us3583 9:=trC 0x9d08542489cca0f89328710340b90d79178590994e7d224694a z54 (by decide +kernel)
lemma z147:V 27 17 qa20 3:=trC 0x104103 z12 (by decide +kernel)
lemma z148:V 195 129 qa20 3:=trC 0x1c4183 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z149:V 511 177 qa20 6:=ePV (Q:=177) (M:=511) (A:=qa20) (K:=6) (Tz:=177) (Uz:=334) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(27,4),(195,4)]) (by decide +kernel) (bc z147 (bc z148 Nz)) (by decide +kernel)
lemma z150:V qn46 137573335040 us3583 6:=trC 0x9c26c83c5941647344a43749446 z149 (by decide +kernel)
lemma z151:V 2886922668672 2336596426880 us3583 6:=trC 0x9c2a489456c17476442432c9a46 z149 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=extension 3583 6 us3583 (fun w:Nat=>if w=qn20 then qn26 else if w=qn16 then qn15 else if w=qn21 then qn27 else if w=qn23 then qn29 else if w=qn7 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(893356606272,549756862784,6),(qn30, qn37,6),(qn50, qn51,6),(767909954240,758212722880,7),(2818186414656,2199174250560,6),(755914289856,549755850944,6),(755914289856,687194804416,6),(1884417011739,70867062795,8),(962076401664,137440051200,6),(1814623682586,1101659111434,6),(1884417013467,2147586251,9),(qn46,137573335040,6),(2886922668672,2336596426880,6)]) (by decide +kernel) (bc z136 (bc z137 (bc z138 (bc z139 (bc z140 (bc z141 (bc z142 (bc z143 (bc z144 (bc z145 (bc z146 (bc z150 (bc z151 Nz))))))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn26, qn15, qn28, qn29, qn9]
lemma z152:V 488554364928 75162976256 us3839 6:=trC 0x9825088059014877849434c97c6 z149 (by decide +kernel)
lemma z153:V qn49 137506209792 us3839 6:=trC 0x982688385941647344a43749446 z149 (by decide +kernel)
lemma z154:V 2542630340928 2199024304448 us3839 6:=trC 0x982508205a415c72c49034895c6 z149 (by decide +kernel)
lemma z155:V 1030792213440 412316914112 us3839 7:=trC 0x9839cc9069499411841c73823cb305348 z34 (by decide +kernel)
lemma z156:V 1031043810240 824851825088 us3839 7:=trC 0x98394c9069c968164a6046c79c21cb6c5648 z34 (by decide +kernel)
lemma z157:V qn38 412317073446 us3839 7:=trC 0x983a0ca4694998110aa4404738240b445348 z34 (by decide +kernel)
lemma z158:V qn38 1374389747750 us3839 7:=trC 0x98394ca46a0938134a44440798298ba45a48 z34 (by decide +kernel)
lemma z159:V 893356606272 549756862784 us3839 6:=trC 0x9825082059c1547244903489546 z149 (by decide +kernel)
lemma z160:V qn50 qn51 us3839 6:=trC 0x982808685a018877049c38496c6 z149 (by decide +kernel)
lemma z161:V 455 198 qa20 4:=trC 0x40861c1183205 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z162:V 511 214 qa20 5:=ePV (Q:=214) (M:=511) (A:=qa20) (K:=5) (Tz:=214) (Uz:=297) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(455,5)]) (by decide +kernel) (bc z161 Nz) (by decide +kernel)
lemma z163:V 3003 810 qa55 5:=trC 0x1452480c32462c92442c7 z162 (by decide +kernel)
lemma z164:V 3822 618 qa55 5:=trC 0x2451480c32c62c90c1284 z162 (by decide +kernel)
lemma z165:V 238 106 [240,17,68,136] 4:=trC 0x840860811831c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z166:V 255 106 [240,17,68,136] 5:=ePV (Q:=106) (M:=255) (A:=[240,17,68,136]) (K:=5) (Tz:=106) (Uz:=149) (mQ:=65535) (Gz:=32) (Iz:=32) (Lz:=[(238,5)]) (by decide +kernel) (bc z165 Nz) (by decide +kernel)
lemma z167:V 255 106 qa55 5:=trC 0x0 z166 (by decide +kernel)
lemma z168:V 3855 778 qa55 5:=trC 0x812462852072c8 z166 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z169:V 4095 874 qa55 7:=ePV (Q:=874) (M:=4095) (A:=qa55) (K:=7) (Tz:=874) (Uz:=3221) (mQ:=qn1) (Gz:=8521760) (Iz:=8788065) (Lz:=[(3003,6),(3822,6),(255,6),(3855,6)]) (by decide +kernel) (bc z163 (bc z164 (bc z167 (bc z168 Nz)))) (by decide +kernel)
lemma z170:V 3211259805696 2480544940032 us3839 7:=trC 0x9829419c3a446866456c774880a7c984b8cc z169 (by decide +kernel)
lemma z171:V 51 33 qa16 3:=trC 0x144103 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z172:V 63 45 qa16 4:=ePV (Q:=45) (M:=63) (A:=qa16) (K:=4) (Tz:=45) (Uz:=18) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(51,4)]) (by decide +kernel) (bc z171 Nz) (by decide +kernel)
lemma z173:V 219 153 qa20 4:=trC 0x1c6104185183 z172 (by decide +kernel)
lemma z174:V 15 6 [12,48,42] 3:=trC 0x2084 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z175:V 63 22 [12,48,42] 4:=ePV (Q:=22) (M:=63) (A:=[12,48,42]) (K:=4) (Tz:=22) (Uz:=41) (mQ:=511) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc z174 Nz) (by decide +kernel)
lemma z176:V 438 148 qa20 4:=trC 0x411031c51c2144206 z175 (by decide +kernel)
lemma z177:V 63 29 qa20 4:=trC 0x86004101085 z172 (by decide +kernel)
lemma z178:V 455 133 qa20 4:=trC 0x410430451c2184206 z175 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z179:V 511 157 qa20 6:=ePV (Q:=157) (M:=511) (A:=qa20) (K:=6) (Tz:=157) (Uz:=354) (mQ:=qn0) (Gz:=8521760) (Iz:=8788065) (Lz:=[(219,5),(438,5),(63,5),(455,5)]) (by decide +kernel) (bc z173 (bc z176 (bc z177 (bc z178 Nz)))) (by decide +kernel)
lemma z180:V 2582349089088 2272037699904 us3839 6:=trC 0x982a439018088c97878c52c6784 z179 (by decide +kernel)
lemma z181:V 1904 1616 qa45 4:=trC 0x182144106281243205 z19 (by decide +kernel)
lemma z182:V 238 198 qa45 4:=trC 0x1821441c60811831c5 z19 (by decide +kernel)
lemma z183:V 3808 1728 qa45 4:=trC 0x1821441c62812432c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z184:V 4095 1751 qa45 7:=ePV (Q:=1751) (M:=4095) (A:=qa45) (K:=7) (Tz:=1751) (Uz:=2344) (mQ:=qn8) (Gz:=133152) (Iz:=141474) (Lz:=[(1904,5),(238,5),(3808,5)]) (by decide +kernel) (bc z181 (bc z182 (bc z183 Nz))) (by decide +kernel)
lemma z185:V 1046898279360 899795648960 us3839 7:=trC 0x9879469c890580b7ca84c7897839c27c4981 z184 (by decide +kernel)
lemma z186:V 3093131430720 3023875080512 us3839 7:=trC 0x987906a489c520b98a9896836027446c1 z184 (by decide +kernel)
lemma z187:V 2062087618590 1512029814798 us3839 7:=trC 0x9879c6a0894568b6ca70c6490c2944941 z184 (by decide +kernel)
lemma z188:V 1580933842368 1511912374720 us3839 7:=trC 0x987906a0894568b60a70c649643982684a01 z184 (by decide +kernel)
lemma z189:V 3161867870208 2611541622784 us3839 7:=trC 0x9879c6948a4568b6ca64c7493833c2344441 z184 (by decide +kernel)
lemma z190:V 119 35 qa32 3:=trC 0x142186104181085183 z30 (by decide +kernel)
lemma z191:V 1904 1568 qa32 3:=trC 0x142106184241205283 z30 (by decide +kernel)
lemma z192:V 2992 2592 qa32 3:=trC 0x1421061c42412052c3 z30 (by decide +kernel)
lemma z193:V 238 42 qa32 3:=trC 0x1421861c41810851c3 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z194:V 4095 3627 qa32 7:=ePV (Q:=3627) (M:=4095) (A:=qa32) (K:=7) (Tz:=3627) (Uz:=468) (mQ:=qn3) (Gz:=8521760) (Iz:=9320675) (Lz:=[(119,4),(1904,4),(2992,4),(238,4)]) (by decide +kernel) (bc z190 (bc z191 (bc z192 (bc z193 Nz)))) (by decide +kernel)
lemma z195:V qn38 274878119974 us3839 7:=trC 0x986a07945a4808294394198438a40b34944c z194 (by decide +kernel)
lemma z196:V 2992 2608 qa32 4:=trC 0x1421c41062412c3205 z19 (by decide +kernel)
lemma z197:V 238 106 qa32 4:=trC 0x1421c41861811c31c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z198:V 4095 3707 qa32 7:=ePV (Q:=3707) (M:=4095) (A:=qa32) (K:=7) (Tz:=3707) (Uz:=388) (mQ:=134217727) (Gz:=2080) (Iz:=2210) (Lz:=[(2992,5),(238,5)]) (by decide +kernel) (bc z196 (bc z197 Nz)) (by decide +kernel)
lemma z199:V qn38 1511828701222 us3839 7:=trC 0x986a48a0794508298494394138a44c40b349 z198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z200:V 511 359 qa2 4:=ePV (Q:=359) (M:=511) (A:=qa2) (K:=4) (Tz:=359) (Uz:=152) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z201:V 30576 21616 qa37 4:=trC 0x183142101286245204389348307 z200 (by decide +kernel)
lemma z202:V 56784 21712 qa37 4:=trC 0x1831c21012862c52043893c8307 z200 (by decide +kernel)
lemma z203:V 921312 394464 qa37 4:=trC 0x1831c21412862c52444894c8447 z200 (by decide +kernel)
lemma z204:V 28791 24647 qa12 4:=trC 0x2186184389308347 z200 (by decide +kernel)
lemma z205:V 3549 1357 qa12 4:=trC 0xc21861c51c42892c8287 z200 (by decide +kernel)
lemma z206:V 56589 17677 qa12 4:=trC 0xc23863c53042892c8287 z200 (by decide +kernel)
lemma z207:V 57582 24654 qa12 4:=trC 0xc20c11861c51843893c8347 z200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z208:V 65535 25935 qa12 7:=ePV (Q:=25935) (M:=65535) (A:=qa12) (K:=7) (Tz:=25935) (Uz:=39600) (mQ:=qn6) (Gz:=8521760) (Iz:=9054370) (Lz:=[(28791,5),(3549,5),(56589,5),(57582,5)]) (by decide +kernel) (bc z204 (bc z205 (bc z206 (bc z207 Nz)))) (by decide +kernel)
lemma z209:V 1048560 414960 qa37 7:=trC 0x1831c41421012872c824620538b3cc34a30948f4d044e40d z208 (by decide +kernel)
lemma z210:V 30576 21616 qa13 4:=trC 0x183142101286245204389348307 z200 (by decide +kernel)
lemma z211:V 56784 21712 qa13 4:=trC 0x1831c21012862c52043893c8307 z200 (by decide +kernel)
lemma z212:V 3822 1254 qa13 4:=trC 0x1831c21412862c5244189248247 z200 (by decide +kernel)
lemma z213:V 57582 16614 qa13 4:=trC 0x1831c21413863c5344189348347 z200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z214:V 65535 21751 qa13 7:=ePV (Q:=21751) (M:=65535) (A:=qa13) (K:=7) (Tz:=21751) (Uz:=43784) (mQ:=qn14) (Gz:=8521760) (Iz:=9054370) (Lz:=[(30576,5),(56784,5),(3822,5),(57582,5)]) (by decide +kernel) (bc z210 (bc z211 (bc z212 (bc z213 Nz)))) (by decide +kernel)
lemma z215:V 65535 21751 qa37 7:=trC 0x0 z214 (by decide +kernel)
lemma z216:V 987135 394487 qa37 7:=trC 0x10620a48f4d040e44d002 z214 (by decide +kernel)
lemma z217:V 53469 16597 qa13 4:=trC 0x1831c21013863c53041893083c7 z200 (by decide +kernel)
lemma z218:V 56784 17872 qa13 4:=trC 0x1831c21013863c53042892c8287 z200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z219:V 65535 26103 qa13 7:=ePV (Q:=26103) (M:=65535) (A:=qa13) (K:=7) (Tz:=26103) (Uz:=39432) (mQ:=qn35) (Gz:=133152) (Iz:=141474) (Lz:=[(53469,5),(56784,5),(3822,5)]) (by decide +kernel) (bc z217 (bc z218 (bc z212 Nz))) (by decide +kernel)
lemma z220:V 1044735 413943 qa37 7:=trC 0x38b3cc34a30948f4d044e40d z219 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z221:V qn0 414967 qa37 9:=ePV (Q:=414967) (M:=qn0) (A:=qa37) (K:=9) (Tz:=414967) (Uz:=633608) (mQ:=qn13) (Gz:=qn9) (Iz:=2303738661156) (Lz:=[(30576,5),(56784,5),(921312,5),(1048560,8),(65535,8),(987135,8),(1044735,8)]) (by decide +kernel) (bc z201 (bc z202 (bc z203 (bc z209 (bc z215 (bc z216 (bc z220 Nz))))))) (by decide +kernel)
lemma z222:V 2722600061376 2686586978752 us3839 9:=trC 0x98750b81368f203a485cc8d47505c490580979160d9819468ca7d264ea42 z221 (by decide +kernel)
lemma z223:V 30471 17664 qa12 4:=trC 0x382281389348247286305384 z46 (by decide +kernel)
lemma z224:V 53469 16464 qa12 4:=trC 0x3821810c93c83c73c6305304 z46 (by decide +kernel)
lemma z225:V 3822 3168 qa12 4:=trC 0x892861830472442812482c5242 z38 (by decide +kernel)
lemma z226:V 511 408 qa69 4:=trC 0x491c6103007004108045 z38 (by decide +kernel)
lemma z227:V 3647 1048 qa69 4:=trC 0x432821012892c8147106245 z46 (by decide +kernel)
lemma z228:V 4039 1408 qa69 4:=trC 0x432821c11c92482862c5244 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z229:V 4095 1432 qa69 6:=ePV (Q:=1432) (M:=4095) (A:=qa69) (K:=6) (Tz:=1432) (Uz:=2663) (mQ:=qn3) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(3647,5),(4039,5)]) (by decide +kernel) (bc z226 (bc z227 (bc z228 Nz))) (by decide +kernel)
lemma z230:V 61166 19552 qa12 6:=trC 0x8238b38818508134a3471441433cc3c9386 z229 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z231:V 65535 19824 qa12 8:=ePV (Q:=19824) (M:=65535) (A:=qa12) (K:=8) (Tz:=19824) (Uz:=45711) (mQ:=qn6) (Gz:=8521760) (Iz:=8796387) (Lz:=[(30471,5),(53469,5),(3822,5),(61166,7)]) (by decide +kernel) (bc z223 (bc z224 (bc z225 (bc z230 Nz)))) (by decide +kernel)
lemma z232:V 1580554089920 1135040 us3839 8:=trC 0x98350f50b2079424ce4ca1c6a0459040c50890148d489485 z231 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=extension 3839 6 us3839 (fun w:Nat=>if w=qn20 then qn26 else if w=qn16 then qn15 else if w=qn22 then qn28 else if w=qn23 then qn29 else if w=qn7 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(488554364928,75162976256,6),(qn49,137506209792,6),(2542630340928,2199024304448,6),(1030792213440,412316914112,7),(1031043810240,824851825088,7),(qn38,412317073446,7),(qn38,1374389747750,7),(893356606272,549756862784,6),(qn50, qn51,6),(3211259805696,2480544940032,7),(2582349089088,2272037699904,6),(1046898279360,899795648960,7),(3093131430720,3023875080512,7),(2062087618590,1512029814798,7),(1580933842368,1511912374720,7),(3161867870208,2611541622784,7),(qn38,274878119974,7),(qn38,1511828701222,7),(2722600061376,2686586978752,9),(1580554089920,1135040,8)]) (by decide +kernel) (bc z152 (bc z153 (bc z154 (bc z155 (bc z156 (bc z157 (bc z158 (bc z159 (bc z160 (bc z170 (bc z180 (bc z185 (bc z186 (bc z187 (bc z188 (bc z189 (bc z195 (bc z199 (bc z222 (bc z232 Nz)))))))))))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn15, qn27, qn28, qn29, qn9]
lemma z233:V 488669970432 75245813760 us4031 6:=trC 0x9037826019497c8647986805684 z26 (by decide +kernel)
lemma z234:V qn45 137455865856 us4031 6:=trC 0x902608305941647344a43749446 z149 (by decide +kernel)
lemma z235:V qn30 551903297728 us4031 6:=trC 0x9039419c27897c78487c6844245 z14 (by decide +kernel)
lemma z236:V 488669970432 212684767232 us4031 6:=trC 0x9039819426096876487868047c5 z22 (by decide +kernel)
lemma z237:V 2443349852160 2338626469888 us4031 6:=trC 0x902a489456017476447838c97c6 z149 (by decide +kernel)
lemma z238:V qn53 1101659111616 us4031 6:=trC 0x903941a027897c78887c6884285 z14 (by decide +kernel)
lemma z239:V qn47 2201170739392 us4031 6:=trC 0x903941a427897c78c87c68c42c5 z14 (by decide +kernel)
lemma z240:V 3504693522483 68719677475 us4031 7:=trC 0x906a07945a4800294390430a40b34944c z194 (by decide +kernel)
lemma z241:V 3504693522483 206158630947 us4031 7:=trC 0x903a0ca4694910aa4404730240b445348 z34 (by decide +kernel)
lemma z242:V 2955658922688 2267893727424 us4031 7:=trC 0x9029c1943a441862451c72c860a6c964b74c z169 (by decide +kernel)
lemma z243:V 2955659096064 2405332848640 us4031 7:=trC 0x9079c6948a4560b6ca64c7493033c2344441 z184 (by decide +kernel)
lemma z244:V 195 129 qa47 3:=trC 0x21841c3 z0 (by decide +kernel)
lemma z245:V 63 29 qa47 4:=trC 0x2004086103 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z246:V 511 157 qa47 6:=ePV (Q:=157) (M:=511) (A:=qa47) (K:=6) (Tz:=157) (Uz:=354) (mQ:=qn0) (Gz:=2080) (Iz:=2146) (Lz:=[(195,4),(63,5)]) (by decide +kernel) (bc z244 (bc z245 Nz)) (by decide +kernel)
lemma z247:V qn30 qn37 us4031 6:=trC 0x9019429c37877c88497847c5246 z246 (by decide +kernel)
lemma z248:V qn53 1170378588352 us4031 6:=trC 0x901942a037877c88897847c5286 z246 (by decide +kernel)
lemma z249:V 1563 1035 qa26 4:=trC 0x2244246283 z19 (by decide +kernel)
lemma z250:V 1731 1091 qa26 4:=trC 0x22441862831c5 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z251:V 4095 1135 qa26 7:=ePV (Q:=1135) (M:=4095) (A:=qa26) (K:=7) (Tz:=1135) (Uz:=2960) (mQ:=qn3) (Gz:=2080) (Iz:=2210) (Lz:=[(1563,5),(1731,5)]) (by decide +kernel) (bc z249 (bc z250 Nz)) (by decide +kernel)
lemma z252:V 1326389997568 1307834388480 us4031 7:=trC 0x90178a607304a0388c7094069427cb648345 z251 (by decide +kernel)
lemma z253:V 29183 8515 qa56 6:=trC 0xcc30600318930b38500218838a344 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z254:V 4095 1128 qa26 6:=ePV (Q:=1128) (M:=4095) (A:=qa26) (K:=6) (Tz:=1128) (Uz:=2967) (mQ:=qn8) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z255:V 32760 9024 qa56 6:=trC 0xc130a30730414338c38938610234b348345 z254 (by decide +kernel)
lemma z256:V 4095 835 qa56 6:=trC 0xc224b188005143 z229 (by decide +kernel)
lemma z257:V 511 67 qa95 4:=trC 0xc31821491480c7106 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z258:V 4095 1091 qa95 6:=ePV (Q:=1091) (M:=4095) (A:=qa95) (K:=6) (Tz:=1091) (Uz:=3004) (mQ:=qn8) (Gz:=32) (Iz:=33) (Lz:=[(511,5)]) (by decide +kernel) (bc z257 Nz) (by decide +kernel)
lemma z259:V 32319 8707 qa56 6:=trC 0x30a30738c38934b348 z258 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z260:V 32767 9027 qa56 8:=ePV (Q:=9027) (M:=32767) (A:=qa56) (K:=8) (Tz:=9027) (Uz:=23740) (mQ:=qn44) (Gz:=8521760) (Iz:=8788065) (Lz:=[(29183,7),(32760,7),(4095,7),(32319,7)]) (by decide +kernel) (bc z253 (bc z255 (bc z256 (bc z259 Nz)))) (by decide +kernel)
lemma z261:V 1326389997587 2164330499 us4031 8:=trC 0x90478d60a787a0688f70c1034099457ce64b7c8 z260 (by decide +kernel)
lemma z262:V 219 139 qa47 4:=trC 0x21841861c3 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z263:V 511 171 qa47 6:=ePV (Q:=171) (M:=511) (A:=qa47) (K:=6) (Tz:=171) (Uz:=340) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(219,5)]) (by decide +kernel) (bc z262 Nz) (by decide +kernel)
lemma z264:V 1326071230464 208305983488 us4031 6:=trC 0x901a039427878897c8304406345 z263 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=extension 4031 6 us4031 (fun w:Nat=>if w=qn16 then qn15 else if w=qn21 then qn27 else if w=qn22 then qn28 else if w=qn23 then qn29 else if w=qn7 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(488669970432,75245813760,6),(qn45,137455865856,6),(qn30,551903297728,6),(488669970432,212684767232,6),(2443349852160,2338626469888,6),(qn53,1101659111616,6),(qn47,2201170739392,6),(3504693522483,68719677475,7),(3504693522483,206158630947,7),(2955658922688,2267893727424,7),(2955659096064,2405332848640,7),(qn30, qn37,6),(qn53,1170378588352,6),(1326389997568,1307834388480,7),(1326389997587,2164330499,8),(1326071230464,208305983488,6)]) (by decide +kernel) (bc z233 (bc z234 (bc z235 (bc z236 (bc z237 (bc z238 (bc z239 (bc z240 (bc z241 (bc z242 (bc z243 (bc z247 (bc z248 (bc z252 (bc z261 (bc z264 Nz)))))))))))))))))
abbrev us4063:List Nat:=[qn31, qn32, qn17, qn39, qn33, qn20, qn16, qn21, qn22, qn23, qn7]
lemma z265:V 3584318021632 277159641088 us4063 6:=trC 0xa438417c2a096c76489863c4345 z14 (by decide +kernel)
lemma z266:V 3584318021632 1101793361920 us4063 6:=trC 0xa438417c29893c7348a066c4645 z14 (by decide +kernel)
lemma z267:V 3610490576896 1376537149440 us4063 6:=trC 0xa42a089857c16473448c3749446 z149 (by decide +kernel)
lemma z268:V qn54 2199023452192 us4063 6:=trC 0xa438828c1906904989408447 z9 (by decide +kernel)
lemma z269:V qn54 qn55 us4063 6:=trC 0xa439829018894081078c64458c4 z26 (by decide +kernel)
lemma z270:V 2647847479424 2476048777344 us4063 6:=trC 0xa418c37c29472c9984446345 z263 (by decide +kernel)
lemma z271:V 2648921225408 2613487734976 us4063 7:=trC 0xa438cc7867c99418ca1841c798244b305348 z34 (by decide +kernel)
lemma z272:V 3687934238762 2281865258 us4063 8:=trC 0xa4b8c984a7cca0f74d6ce6509874456466c89036410c2 z84 (by decide +kernel)
lemma z273:V 2731599399984 qn40 us4063 7:=trC 0xa4898694790588c40a9098c4442883981 z66 (by decide +kernel)
lemma z274:V 3143928840240 618475487264 us4063 7:=trC 0xa489869c790588c40a58b9098c44425c3981 z66 (by decide +kernel)
lemma z275:V 53469 4169 qa1 5:=trC 0x3c93873083033811020c6304385 z36 (by decide +kernel)
lemma z276:V 30576 4704 qa1 6:=trC 0x381342303287248284145 z77 (by decide +kernel)
lemma z277:V 61166 618 qa1 6:=trC 0x3c72c51c60c838b3893ca08c3433c10c2 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z278:V 65535 4715 qa1 8:=ePV (Q:=4715) (M:=65535) (A:=qa1) (K:=8) (Tz:=4715) (Uz:=60820) (mQ:=qn6) (Gz:=133152) (Iz:=137314) (Lz:=[(53469,6),(30576,7),(61166,7)]) (by decide +kernel) (bc z275 (bc z276 (bc z277 Nz))) (by decide +kernel)
lemma z279:V 3670485868570 71001276426 us4063 8:=trC 0xa5088f84e7cda0c70b6ca649988407a46845904843902901 z278 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=extension 4063 6 us4063 (fun w:Nat=>if w=63 then qn31 else if w=4032 then qn32 else if w=258048 then qn17 else if w=16515072 then qn39 else if w=qn18 then qn33 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3584318021632,277159641088,6),(3584318021632,1101793361920,6),(3610490576896,1376537149440,6),(qn54,2199023452192,6),(qn54, qn55,6),(2647847479424,2476048777344,6),(2648921225408,2613487734976,7),(3687934238762,2281865258,8),(2731599399984, qn40,7),(3143928840240,618475487264,7),(3670485868570,71001276426,8)]) (by decide +kernel) (bc z265 (bc z266 (bc z267 (bc z268 (bc z269 (bc z270 (bc z271 (bc z272 (bc z273 (bc z274 (bc z279 Nz))))))))))))
abbrev us4079:List Nat:=[qn31, qn32, qn17, qn39, qn34, qn20, qn16, qn21, qn22, qn23, qn7]
lemma z280:V 1512499743232 137573335040 us4079 6:=trC 0xa039819427494472c86c63c4245 z14 (by decide +kernel)
lemma z281:V qn56 1099511627938 us4079 6:=trC 0xa037426419462c51c4909948747 z9 (by decide +kernel)
lemma z282:V 1443914514480 qn57 us4079 6:=trC 0xa03982901709408107746445744 z26 (by decide +kernel)
lemma z283:V 1305837830794 1237084799114 us4079 6:=trC 0xa036416c29491c72489066c46c5 z22 (by decide +kernel)
lemma z284:V 3446879027840 2201304957056 us4079 6:=trC 0xa036416c29491c7248a467c4845 z14 (by decide +kernel)
lemma z285:V 1443948077106 qn58 us4079 7:=trC 0xa06707645748902643901a0498a40b34944c z194 (by decide +kernel)
lemma z286:V 3447969546944 2298478784 us4079 7:=trC 0xa086466c7605a4c7ca84b789944a027c36c1 z66 (by decide +kernel)
lemma z287:V 1306341149224 137573171240 us4079 6:=trC 0xa039019427491472c86c6245 z14 (by decide +kernel)
lemma z288:V 3670485868570 345879183370 us4079 8:=trC 0xa10a4890498c70f88710340b64d7c50413496ce846902a0a z42 (by decide +kernel)
lemma z289:V 3445788508736 2336613204032 us4079 6:=trC 0xa026c3601a48849787945246784 z179 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn31 else if w=4032 then qn32 else if w=258048 then qn17 else if w=16515072 then qn39 else if w=qn19 then qn34 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1512499743232,137573335040,6),(qn56,1099511627938,6),(1443914514480, qn57,6),(1305837830794,1237084799114,6),(3446879027840,2201304957056,6),(1443948077106, qn58,7),(3447969546944,2298478784,7),(1306341149224,137573171240,6),(3670485868570,345879183370,8),(3445788508736,2336613204032,6)]) (by decide +kernel) (bc z280 (bc z281 (bc z282 (bc z283 (bc z284 (bc z285 (bc z286 (bc z287 (bc z288 (bc z289 Nz)))))))))))
abbrev us4087:List Nat:=[qn31, qn32, qn17, qn33, qn34, qn20, qn16, qn21, qn22, qn23, qn7]
lemma z290:V qn59 551903297570 us4087 6:=trC 0x9c35c24c1a468c57c4909a485c7 z9 (by decide +kernel)
lemma z291:V 893365977136 618475487264 us4087 6:=trC 0x9c39829015894081075c64455c4 z26 (by decide +kernel)
lemma z292:V 893366509618 893353394210 us4087 7:=trC 0x9c65874c55c89024c39019c498a40b34944c z194 (by decide +kernel)
lemma z293:V qn59 2750926553122 us4087 6:=trC 0x9c3902a415c91488c74c69057c4 z26 (by decide +kernel)
lemma z294:V 1030804933680 qn40 us4087 7:=trC 0x9c898694790558c40a9095c4442583981 z66 (by decide +kernel)
lemma z295:V 1993444302882 1374389665826 us4087 7:=trC 0x9c8906a079854cc04a64b3495c4902743441 z66 (by decide +kernel)
lemma z296:V 1030798808665 137439055945 us4087 8:=trC 0x9cb90998a94c58f10d40e9d05470c59c69884830c2544 z84 (by decide +kernel)
lemma z297:V 1993716998194 qn58 us4087 8:=trC 0x9c3a0f98b9074c264e64a4c658471040c1085c174d4494c5 z231 (by decide +kernel)
lemma z298:V 1993682911280 qn57 us4087 7:=trC 0x9c8986a0790558c40a70b9095c4442743981 z66 (by decide +kernel)
lemma z299:V 1856124488297 137589948521 us4087 8:=trC 0x9cba0990a94c5cf74d14e9505476c50c6908483601602544 z84 (by decide +kernel)
lemma z300:V 1993819258936 1099646074920 us4087 8:=trC 0x9cb90998aa0c58f10d40e7105c71454467485430c17026c4 z84 (by decide +kernel)
lemma z301:V 3143928840240 qn55 us4087 7:=trC 0x9c8986a4790558c40a88b9095c44428c3981 z66 (by decide +kernel)
lemma z302:V 3995546681920 2336613204032 us4087 7:=trC 0x9c8a06a4794554c6ca84b6c9484602783a41 z66 (by decide +kernel)
lemma z303:V 3250221561043 345744937155 us4087 9:=trC 0x9d0a5494890498c58f89328710340b88d791785889a4e7d2946a4a z54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z304:V 4095 3115 qa84 7:=ePV (Q:=3115) (M:=4095) (A:=qa84) (K:=7) (Tz:=3115) (Uz:=980) (mQ:=qn1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z305:V 3164317954240 2476048650432 us4087 7:=trC 0x9c9943a4c98648748178a3044c84c27cb345 z304 (by decide +kernel)
lemma z306:V 30576 1328 qa70 4:=trC 0x309306103347244301388285342 z38 (by decide +kernel)
lemma z307:V 47883 2307 qa70 4:=trC 0x3093060033472440413c82c5242 z38 (by decide +kernel)
lemma z308:V 53469 21 qa70 4:=trC 0x3031023c90c73860c5304 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z309:V 65535 3383 qa70 7:=ePV (Q:=3383) (M:=65535) (A:=qa70) (K:=7) (Tz:=3383) (Uz:=62152) (mQ:=qn10) (Gz:=133152) (Iz:=141474) (Lz:=[(30576,5),(47883,5),(53469,5)]) (by decide +kernel) (bc z306 (bc z307 (bc z308 Nz))) (by decide +kernel)
lemma z310:V 65535 3383 qa57 7:=trC 0x0 z309 (by decide +kernel)
lemma z311:V 47883 2307 qa57 4:=trC 0x3093060033472440413c82c5242 z38 (by decide +kernel)
lemma z312:V 489328 263472 qa57 6:=trC 0x30c40620310934b44524240838a484341 z40 (by decide +kernel)
lemma z313:V 905437 262165 qa57 6:=trC 0x30440a1073c64cc1c930338548b388302 z258 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z314:V qn0 265527 qa57 9:=ePV (Q:=265527) (M:=qn0) (A:=qa57) (K:=9) (Tz:=265527) (Uz:=783048) (mQ:=qn12) (Gz:=8521760) (Iz:=9054497) (Lz:=[(65535,8),(47883,5),(489328,7),(905437,7)]) (by decide +kernel) (bc z310 (bc z311 (bc z312 (bc z313 Nz)))) (by decide +kernel)
lemma z315:V 2130746910362 481170653322 us4087 9:=trC 0x9cda11945901989590714288944a0c70e65228670a54f6d370794358b z314 (by decide +kernel)
lemma z316:V 24582 8196 qa27 3:=trC 0x41342384 z73 (by decide +kernel)
lemma z317:V 28791 8213 qa27 6:=trC 0x141343348389104145306 z77 (by decide +kernel)
lemma z318:V 30576 9488 qa27 6:=trC 0x141242343288389104385306 z77 (by decide +kernel)
lemma z319:V 45243 8217 qa27 6:=trC 0x1413431c70c83c9104145306 z77 (by decide +kernel)
lemma z320:V 47883 8457 qa27 6:=trC 0x2413432c70c83c93c4245306 z77 (by decide +kernel)
lemma z321:V 60942 9228 qa27 6:=trC 0x2413432c70c83c9284345386 z77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z322:V 65535 9501 qa27 9:=ePV (Q:=9501) (M:=65535) (A:=qa27) (K:=9) (Tz:=9501) (Uz:=56034) (mQ:=qn6) (Gz:=qn7) (Iz:=37086701733) (Lz:=[(24582,4),(28791,7),(30576,7),(45243,7),(47883,7),(60942,7)]) (by decide +kernel) (bc z316 (bc z317 (bc z318 (bc z319 (bc z320 (bc z321 Nz)))))) (by decide +kernel)
lemma z323:V 3549404596841 2199174250601 us4087 9:=trC 0x946a0a902a4e2c874c9448d0a076cb94384fa0560978d z322 (by decide +kernel)
lemma z324:V 1044735 131131 qa28 6:=trC 0x30e4874c840644548b4cc44a409002 z92 (by decide +kernel)
lemma z325:V 489223 132355 qa28 6:=trC 0x38948c28630740a38434844b405 z52 (by decide +kernel)
lemma z326:V 489328 132400 qa28 6:=trC 0x38948c18328630740a10138434844b442405 z52 (by decide +kernel)
lemma z327:V 61166 3114 qa28 6:=trC 0x38918c2863c71ca0c13c4348345 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z328:V qn0 134459 qa28 9:=ePV (Q:=134459) (M:=qn0) (A:=qa28) (K:=9) (Tz:=134459) (Uz:=914116) (mQ:=qn12) (Gz:=8521760) (Iz:=9054370) (Lz:=[(1044735,7),(489223,7),(489328,7),(61166,7)]) (by decide +kernel) (bc z324 (bc z325 (bc z326 (bc z327 Nz)))) (by decide +kernel)
lemma z329:V qn60 277025525987 us4087 9:=trC 0x9cfa5394790398b5d08d42c814444ca4d791945a498ce7d27c68ca z328 (by decide +kernel)
lemma z330:V 4088 2568 qa96 3:=trC 0x1c91031420c12862c5244 z87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z331:V 4095 2575 qa96 4:=ePV (Q:=2575) (M:=4095) (A:=qa96) (K:=4) (Tz:=2575) (Uz:=1520) (mQ:=qn1) (Gz:=32) (Iz:=32) (Lz:=[(4088,4)]) (by decide +kernel) (bc z330 Nz) (by decide +kernel)
lemma z332:V 30583 20503 qa7 4:=trC 0x24814534b34918638c34734430a z331 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z333:V 65535 20503 qa7 6:=ePV (Q:=20503) (M:=65535) (A:=qa7) (K:=6) (Tz:=20503) (Uz:=45032) (mQ:=qn14) (Gz:=32) (Iz:=33) (Lz:=[(30583,5)]) (by decide +kernel) (bc z332 Nz) (by decide +kernel)
lemma z334:V 1044735 327703 qa5 6:=trC 0x34a44e3cc4d038b48f30940d z333 (by decide +kernel)
lemma z335:V 48059 2323 qa5 6:=trC 0x3471452460483cb0492ca0cc3030c1 z82 (by decide +kernel)
lemma z336:V 978446 265222 qa5 6:=trC 0x3474452460483cb4c92ca0cc3834813c2384 z82 (by decide +kernel)
def tc337:TreeB:=(.bZ 240 (.bZ 120 (.bZ 40 (.leaf (479248,3,[69648,278544,458752])) (.bZ 80 (.leaf (462928,3,[80,69648,262208,458752])) (.leaf (39696,3,[2816,4368,4864,34832])))) (.bZ 160 (.leaf (5968,3,[80,1088,1792,4368])) (.bZ 200 (.leaf (2570,3,[10,2056])) (.leaf (987216,5,[80,69648,524288,786496,983040]))))) (.bZ 360 (.bZ 280 (.leaf (48059,6,[11,2816,4369,34952,35000])) (.bZ 320 (.leaf (1044720,5,[240,278592,557184,626832,983040])) (.leaf (2570,3,[2056,2560])))) (.bZ 440 (.bZ 400 (.leaf (596736,3,[2816,4096,69888,591872])) (.leaf (65295,5,[3840,4367,17423,34824]))) (.bZ 480 (.leaf (48059,5,[2816,4369,34955,35000])) (.leaf (6922,4,[2056,2058,2816,4362]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc337:treeOK qn0 331031 tc337=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z337:V qn0 331031 qa5 9:=ePX (Q:=331031) (M:=qn0) (A:=qa5) (K:=9) (Tz:=331031) (Uz:=717544) (mQ:=qn12) (Gz:=133152) (Iz:=141474) (Lz:=[(1044735,7),(48059,7),(978446,7)]) (speedPick (marker5 tc337) oc337) (by decide +kernel) (bc z334 (bc z335 (bc z336 Nz))) (by decide +kernel)
lemma z338:V 2130729866841 68870574153 us4087 9:=trC 0x9ce946a1298a90259028871440c10454f9876d358b1036cd9856116c9 z337 (by decide +kernel)
lemma z339:V 61695 16413 qa27 6:=trC 0x14734b3cc38a309043 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z340:V 65535 19485 qa27 7:=ePV (Q:=19485) (M:=65535) (A:=qa27) (K:=7) (Tz:=19485) (Uz:=46050) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(61695,7)]) (by decide +kernel) (bc z339 Nz) (by decide +kernel)
lemma z341:V 777975 151605 qa48 7:=trC 0x40e1862ca4d02c838c1044cd18528944f4474cb z340 (by decide +kernel)
lemma z342:V 1911 608 qa97 3:=trC 0x8205202089286183244281 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z343:V 4095 736 qa97 4:=ePV (Q:=736) (M:=4095) (A:=qa97) (K:=4) (Tz:=736) (Uz:=3359) (mQ:=qn8) (Gz:=32) (Iz:=32) (Lz:=[(1911,4)]) (by decide +kernel) (bc z342 Nz) (by decide +kernel)
lemma z344:V 65520 11776 qa41 4:=trC 0x1011831c414230938b3cc34a3053873c8346 z343 (by decide +kernel)
lemma z345:V 3647 1030 qa98 3:=trC 0xc82450021492c6247284 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z346:V 4095 1414 qa98 4:=ePV (Q:=1414) (M:=4095) (A:=qa98) (K:=4) (Tz:=1414) (Uz:=2681) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(3647,4)]) (by decide +kernel) (bc z345 Nz) (by decide +kernel)
lemma z347:V 48059 10762 qa41 4:=trC 0x10430a2071c63cc1033c91c534b308 z346 (by decide +kernel)
lemma z348:V 1911 1538 qa41 3:=trC 0x108005202189086283287284241 z97 (by decide +kernel)
lemma z349:V 45243 8202 qa41 3:=trC 0x1083050023093c60c33c7344 z97 (by decide +kernel)
lemma z350:V 3549 3080 qa41 3:=trC 0x1080052021890862830072c1 z97 (by decide +kernel)
lemma z351:V 56589 3080 qa41 3:=trC 0x3080052023890862833c72c1 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z352:V 65535 11786 qa41 6:=ePV (Q:=11786) (M:=65535) (A:=qa41) (K:=6) (Tz:=11786) (Uz:=53749) (mQ:=qn14) (Gz:=qn7) (Iz:=37086701665) (Lz:=[(65520,5),(48059,5),(1911,4),(45243,4),(3549,4),(56589,4)]) (by decide +kernel) (bc z344 (bc z347 (bc z348 (bc z349 (bc z350 (bc z351 Nz)))))) (by decide +kernel)
lemma z353:V 1014750 159764 qa48 6:=trC 0x18540d0412c92c748f0c334b2484d02c448c24644e48240a z352 (by decide +kernel)
lemma z354:V 3822 3076 qa87 3:=trC 0x1480452421490c62c32c4281 z97 (by decide +kernel)
lemma z355:V 1911 1045 qa87 4:=trC 0x249043247104288245 z100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z356:V 4095 3093 qa87 6:=ePV (Q:=3093) (M:=4095) (A:=qa87) (K:=6) (Tz:=3093) (Uz:=1002) (mQ:=qn3) (Gz:=2080) (Iz:=2146) (Lz:=[(3822,4),(1911,5)]) (by decide +kernel) (bc z354 (bc z355 Nz)) (by decide +kernel)
lemma z357:V 15855 12325 qa48 6:=trC 0x1862082072052ca34c30b309 z356 (by decide +kernel)
lemma z358:V 28539 24625 qa48 6:=trC 0x1862082472452432ca34c38b389 z356 (by decide +kernel)
lemma z359:V 754423 131125 qa48 6:=trC 0x24824624540b4cc44a3c9043444 z102 (by decide +kernel)
def tc360:TreeB:=(.bZ 1000 (.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (542739,3,[19,18433,524288,540688])) (.bZ 80 (.leaf (541715,3,[19,1025,17408,540688])) (.leaf (550936,3,[8216,26624,524288,540688])))) (.bZ 160 (.leaf (678016,3,[22528,135296,540672,655360])) (.bZ 200 (.leaf (407680,3,[14336,135296,270464,393216])) (.leaf (18963,3,[19,531,16912,18433]))))) (.bZ 360 (.bZ 280 (.leaf (164000,3,[160,131200])) (.bZ 320 (.leaf (541715,3,[19,17408,525313,540688])) (.leaf (229607,4,[7,224,32801,131300])))) (.bZ 400 (.leaf (678016,3,[22528,135296,540800,655360])) (.bZ 440 (.leaf (550936,3,[24,8200,26624,540688])) (.leaf (688886,6,[22,758,32800,131204,524816])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (754423,6,[23,32801,131204,524816,525040])) (.bZ 560 (.leaf (550936,3,[24,8216,26624,540688])) (.leaf (542227,5,[512,531,1025,17408,541200])))) (.bZ 640 (.leaf (551963,6,[27,1025,8200,524288,540688])) (.bZ 680 (.leaf (27164,4,[28,516,8732,16912,26624])) (.leaf (573459,3,[19,49153,540688,557075]))))) (.bZ 840 (.bZ 760 (.leaf (164007,4,[7,160,32801,131204,163840])) (.bZ 800 (.leaf (573459,3,[19,32771,49153,540688])) (.leaf (753687,4,[23,32769,524304,655380])))) (.bZ 920 (.bZ 880 (.leaf (5280,3,[1056,5120])) (.leaf (557107,3,[19,32801,524304,524336]))) (.bZ 960 (.leaf (229607,5,[224,32801,131204,229600])) (.leaf (1014750,6,[30,30720,135300,271304,541200]))))))) (.bZ 1520 (.bZ 1240 (.bZ 1120 (.bZ 1040 (.leaf (573459,3,[19,49153,540688,573441])) (.bZ 1080 (.leaf (14724,3,[4228,8452,8580,14336])) (.leaf (196743,3,[7,135,131204,196609])))) (.bZ 1160 (.leaf (573971,5,[512,531,49153,541200])) (.bZ 1200 (.leaf (655510,3,[22,131204,524432,655360])) (.leaf (507360,6,[480,33824,135296,270592,491520]))))) (.bZ 1360 (.bZ 1280 (.leaf (14492,4,[28,144,4228,8348,14336])) (.bZ 1320 (.leaf (9504,3,[1056,9216])) (.leaf (777952,6,[23552,33824,135296,541184,753664])))) (.bZ 1440 (.bZ 1400 (.leaf (27164,4,[28,516,8716,16912,26624])) (.leaf (507360,5,[480,15360,33824,135296,499968]))) (.bZ 1480 (.leaf (164000,3,[160,32768,32800])) (.leaf (754423,6,[23,736,32801,524816,656020])))))) (.bZ 1760 (.bZ 1640 (.bZ 1560 (.leaf (550936,3,[8216,26624,524312,540688])) (.bZ 1600 (.leaf (944128,3,[26624,401408,671744])) (.leaf (550936,3,[24,26624,532488,540688])))) (.bZ 1680 (.leaf (18995,4,[19,544,16912,18465,18977])) (.bZ 1720 (.leaf (17971,4,[19,1027,1057,16944,17408])) (.leaf (655510,3,[22,131204,524304,655360]))))) (.bZ 1880 (.bZ 1800 (.leaf (164003,4,[160,32801,131203,131232])) (.bZ 1840 (.leaf (14476,3,[12,4228,8200,14336])) (.leaf (754355,6,[19,32801,131200,524816,753683])))) (.bZ 1960 (.bZ 1920 (.leaf (912411,6,[27648,33793,270344,540688,884736])) (.leaf (542739,4,[19,524288,524306,540688]))) (.bZ 2000 (.leaf (744150,4,[726,22528,135300,541200,720918])) (.leaf (642675,6,[19,608,20064,33825,541200]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc360:treeOK qn0 159797 tc360=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z360:V qn0 159797 qa48 9:=ePX (Q:=159797) (M:=qn0) (A:=qa48) (K:=9) (Tz:=159797) (Uz:=888778) (mQ:=qn13) (Gz:=545392672) (Iz:=579479713) (Lz:=[(777975,8),(1014750,7),(15855,7),(28539,7),(754423,7)]) (speedPick (marker5 tc360) oc360) (by decide +kernel) (bc z341 (bc z353 (bc z357 (bc z358 (bc z359 Nz))))) (by decide +kernel)
lemma z361:V 32538623 4223029 qa21 9:=trC 0x5515d3614510592 z360 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z362:V 33554431 4223029 qa21 9:=ePV (Q:=4223029) (M:=33554431) (A:=qa21) (K:=9) (Tz:=4223029) (Uz:=29331402) (mQ:=87112285931760246646623899502532662132735) (Gz:=32) (Iz:=31) (Lz:=[(32538623,10)]) (by decide +kernel) (bc z361 Nz) (by decide +kernel)
lemma z363:V 1056698302 134447274 qa29 9:=trC 0x51169620708238c59371828910450e71475938a14544f7106551c608164b6926d768868370d z362 (by decide +kernel)
lemma z364:V 507375 9323 qa8 6:=trC 0x45048f40e44d20720620544c40b44a409084 z123 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z365:V qn0 25723 qa8 7:=ePV (Q:=25723) (M:=qn0) (A:=qa8) (K:=7) (Tz:=25723) (Uz:=1022852) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(507375,7)]) (by decide +kernel) (bc z364 Nz) (by decide +kernel)
lemma z366:V 12516335 168171 qa29 7:=trC 0x5125535d45d15502082492ca2c72c638d54e50f54c50b545 z365 (by decide +kernel)
lemma z367:V 777975 33331 qa58 6:=trC 0x30f2d030e28d4474084c62c540b44c4c9044442 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z368:V qn0 295739 qa58 7:=ePV (Q:=295739) (M:=qn0) (A:=qa58) (K:=7) (Tz:=295739) (Uz:=752836) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(777975,7)]) (by decide +kernel) (bc z367 Nz) (by decide +kernel)
lemma z369:V 801042479 151162923 qa29 7:=trC 0x50d4cc5cf48b54e6926517546106d35c854768a506609505 z368 (by decide +kernel)
lemma z370:V 777975 33315 qa58 6:=trC 0x30f30b2c73034504cc40844410904540e4c64c2 z104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z371:V qn0 295715 qa58 7:=ePV (Q:=295715) (M:=qn0) (A:=qa58) (K:=7) (Tz:=295715) (Uz:=752860) (mQ:=2475880078570760549798248447) (Gz:=32) (Iz:=32) (Lz:=[(777975,7)]) (by decide +kernel) (bc z370 Nz) (by decide +kernel)
lemma z372:V 801045440 151163072 qa29 7:=trC 0x50d5cf4cc54e48b6927546516d36102037451c22441815c868a547609506 z371 (by decide +kernel)
lemma z373:V 11906048 1057792 qa21 3:=trC 0x4094883c75435c25012c6345284 z87 (by decide +kernel)
lemma z374:V 623219 49 qa21 3:=trC 0x4094c83c73c3242141246244 z87 (by decide +kernel)
lemma z375:V 20545555 1048593 qa21 3:=trC 0x4094c83c7543602501606504 z87 (by decide +kernel)
lemma z376:V 507375 13349 qa21 6:=trC 0x40f49044e48d20820620504b0cc08a0090c3444482481 z92 (by decide +kernel)
lemma z377:V 24871671 5242933 qa21 6:=trC 0x40f4d044e4cd24824624554b60c58a509043584 z92 (by decide +kernel)
lemma z378:V 24895200 5264416 qa21 6:=trC 0x40f4d044e4cd24824624554b60c58a5096034044c2541 z92 (by decide +kernel)
lemma z379:V 29223963 1074193 qa21 6:=trC 0x40f4904ce48d5475c860650504b0cc50a0090c34c4402401 z92 (by decide +kernel)
lemma z380:V 32471070 4222996 qa21 6:=trC 0x40f4904ce44d5475c860658504b0cc58a0890c34c4402441 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z381:V 33554431 5272629 qa21 9:=ePV (Q:=5272629) (M:=33554431) (A:=qa21) (K:=9) (Tz:=5272629) (Uz:=28281802) (mQ:=qn65) (Gz:=142971416741920) (Iz:=151907130300773) (Lz:=[(11906048,4),(623219,4),(20545555,4),(507375,7),(24871671,7),(24895200,7),(29223963,7),(32471070,7)]) (by decide +kernel) (bc z373 (bc z374 (bc z375 (bc z376 (bc z377 (bc z378 (bc z379 (bc z380 Nz)))))))) (by decide +kernel)
lemma z382:V 1039654781 151228521 qa29 9:=trC 0x5115935d45525902072892ca2c82866967187596d775508210428528338c74e68f6cd6cb z381 (by decide +kernel)
lemma z383:V 323825683 16846851 qa29 6:=trC 0x4c764834604558b70c40a049483604302 z102 (by decide +kernel)
lemma z384:V 800852975 150995179 qa29 8:=trC 0x5135d45525d15102ca2c82c72c668e74f6cd64c60b084645 z127 (by decide +kernel)
lemma z385:V 56797 3093 qa19 6:=trC 0x3c60c72c538228130a z356 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z386:V 65535 3093 qa19 6:=ePV (Q:=3093) (M:=65535) (A:=qa19) (K:=6) (Tz:=3093) (Uz:=62442) (mQ:=qn35) (Gz:=32) (Iz:=31) (Lz:=[(56797,7)]) (by decide +kernel) (bc z385 Nz) (by decide +kernel)
lemma z387:V 1014750 24650 qa8 6:=trC 0x44e4d048f40d1c624820720508220420320140a48c44b489 z386 (by decide +kernel)
lemma z388:V 236551 1027 qa8 3:=trC 0x4494083c73032c22813062c5284 z87 (by decide +kernel)
lemma z389:V 236768 1120 qa8 3:=trC 0x4494083c73032c22814063c5404 z87 (by decide +kernel)
lemma z390:V 426413 41 qa8 3:=trC 0x4494883c74834421414860c5484 z87 (by decide +kernel)
lemma z391:V 980925 25641 qa8 6:=trC 0x44f4d048e4cd1c724820620508b20c0ca0094c34444824c1 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z392:V qn0 25707 qa8 8:=ePV (Q:=25707) (M:=qn0) (A:=qa8) (K:=8) (Tz:=25707) (Uz:=1022868) (mQ:=qn13) (Gz:=qn7) (Iz:=35996715297) (Lz:=[(1014750,7),(236551,4),(236768,4),(426413,4),(507375,7),(980925,7)]) (by decide +kernel) (bc z387 (bc z388 (bc z389 (bc z390 (bc z364 (bc z391 Nz)))))) (by decide +kernel)
lemma z393:V 8255455 102603 qa29 8:=trC 0x51259455359155020828a28928728638d58f54e54c58b z392 (by decide +kernel)
lemma z394:V 14646775 200931 qa29 8:=trC 0x5125945d35915d020828a2c92c72c62c438d58f50e50c58b z392 (by decide +kernel)
def tc395:TreeB:=(.bZ 720 (.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (315968,3,[576,33280,53248,266304])) (.leaf (218366528,3,[576,17039424,134218304,218103808]))) (.bZ 120 (.leaf (554061824,3,[151552,17043456,537001984,553648128])) (.leaf (790976,3,[448,262144,266304,528512])))) (.bZ 240 (.bZ 200 (.leaf (285560832,3,[86016,17043456,285212672,285278208])) (.leaf (554061824,4,[151552,413696,17043456,537001984]))) (.bZ 280 (.leaf (570556454,3,[38,33685506,537002016])) (.bZ 320 (.leaf (218366528,4,[17039424,134218240,218103808,218365952])) (.leaf (526502,3,[38,2080,2176,524418])))))) (.bZ 520 (.bZ 440 (.bZ 400 (.leaf (553910309,4,[17039361,536870944,553648128,553910272])) (.leaf (315968,3,[576,33344,53248,266304]))) (.bZ 480 (.leaf (554061824,3,[151552,17043456,553779200])) (.leaf (9044006,4,[38,8388644,8519712])))) (.bZ 600 (.bZ 560 (.leaf (2138126,3,[14,8194,40960,2129928])) (.leaf (664694823,5,[39,17043457,34238466,545390624,654311463]))) (.bZ 640 (.leaf (2654222,3,[14,557058,2097152,2129928])) (.bZ 680 (.leaf (84148672,3,[448,262144,17039424,83886208])) (.leaf (14114112,4,[217088,266304,4263232,8523072]))))))) (.bZ 1080 (.bZ 880 (.bZ 800 (.bZ 760 (.leaf (349248,3,[1088,66624,86016,266304])) (.leaf (557708,3,[12,652,33288,557184]))) (.bZ 840 (.leaf (8802368,3,[151552,266304,282624,8519744])) (.leaf (238551950,6,[14,896,34078850,136315400,234881920])))) (.bZ 960 (.bZ 920 (.leaf (264293,3,[37,2080,2112,262209])) (.leaf (587595815,5,[39,17039361,33685506,537002016,587333634]))) (.bZ 1000 (.leaf (50594240,4,[448,262464,17039424,33554560])) (.bZ 1040 (.leaf (203423758,3,[14,136314888,201326594,203423758])) (.leaf (136315400,3,[520,134218240])))))) (.bZ 1280 (.bZ 1160 (.bZ 1120 (.leaf (545390630,4,[38,536870914,537001986,545390624])) (.leaf (755236928,4,[17039424,536870976,671088704,754974720]))) (.bZ 1200 (.leaf (790983,4,[7,448,266305,528519,528834])) (.bZ 1240 (.leaf (570556454,3,[38,33685506,537002016,570556418])) (.leaf (218366528,3,[576,17039424,134218240,218103808]))))) (.bZ 1360 (.bZ 1320 (.leaf (2621582,4,[14,524294,524418])) (.leaf (664694823,6,[39,17043457,34238466,545390624,654311424]))) (.bZ 1400 (.leaf (545472544,4,[212992,536936448,536936480,545390624])) (.bZ 1440 (.leaf (404865024,4,[114688,2146304,136347648])) (.leaf (17039413,4,[53,16777232,16777264,17039361]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc395:treeOK qn2 151228651 tc395=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z395:V qn2 151228651 qa29 11:=ePX (Q:=151228651) (M:=qn2) (A:=qa29) (K:=11) (Tz:=151228651) (Uz:=922513172) (mQ:=105312291668557186697918027683670432318895095400549111254310977535) (Gz:=9150170671482912) (Iz:=9722058469423329) (Lz:=[(1056698302,10),(12516335,8),(801042479,8),(801045440,8),(1039654781,10),(323825683,7),(800852975,9),(8255455,9),(14646775,9)]) (speedPick (marker5 tc395) oc395) (by decide +kernel) (bc z363 (bc z366 (bc z369 (bc z372 (bc z382 (bc z383 (bc z384 (bc z393 (bc z394 Nz))))))))) (by decide +kernel)
lemma z396:V 2131309346555 151228651 us4087 11:=trC 0x9d5a1b94990398f z395 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn31 else if w=4032 then qn32 else if w=258048 then qn17 else if w=qn18 then qn33 else if w=qn19 then qn34 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn59,551903297570,6),(893365977136,618475487264,6),(893366509618,893353394210,7),(qn59,2750926553122,6),(1030804933680, qn40,7),(1993444302882,1374389665826,7),(1030798808665,137439055945,8),(1993716998194, qn58,8),(1993682911280, qn57,7),(1856124488297,137589948521,8),(1993819258936,1099646074920,8),(3143928840240, qn55,7),(3995546681920,2336613204032,7),(3250221561043,345744937155,9),(3164317954240,2476048650432,7),(2130746910362,481170653322,9),(3549404596841,2199174250601,9),(qn60,277025525987,9),(2130729866841,68870574153,9),(2131309346555,151228651,11)]) (by decide +kernel) (bc z290 (bc z291 (bc z292 (bc z293 (bc z294 (bc z295 (bc z296 (bc z297 (bc z298 (bc z299 (bc z300 (bc z301 (bc z302 (bc z303 (bc z305 (bc z315 (bc z323 (bc z329 (bc z338 (bc z396 Nz)))))))))))))))))))))
abbrev us4093:List Nat:=[qn31, qn17, qn39, qn33, qn34, qn20, qn16, qn21, qn22, qn23, qn7]
lemma z397:V qn41 137439150112 us4093 6:=trC 0x9432822c1906904989408447 z9 (by decide +kernel)
lemma z398:V 1511996301952 275012157568 us4093 6:=trC 0x9432411c2a096c76489863c4345 z14 (by decide +kernel)
lemma z399:V 2647847479424 414464475264 us4093 6:=trC 0x9412c31c2a478c97c8984446345 z263 (by decide +kernel)
lemma z400:V qn41 qn40 us4093 6:=trC 0x9439829012894081072c64452c4 z26 (by decide +kernel)
lemma z401:V 1512399054976 1374389665920 us4093 6:=trC 0x942a08985a016473442c3749446 z149 (by decide +kernel)
lemma z402:V 1511996301952 1099645878400 us4093 6:=trC 0x9432411c29893c7348a066c4645 z14 (by decide +kernel)
lemma z403:V 1581252782762 134381738 us4093 8:=trC 0x94b2c91cca0f74d6ce6509874456466c89036410c2 z84 (by decide +kernel)
lemma z404:V 1580984280730 68853792906 us4093 8:=trC 0x95028f24e1cda0c70b6ca6499884079466c59046c3902901 z278 (by decide +kernel)
lemma z405:V 481036478626 412316991650 us4093 6:=trC 0x9432c11c2989447348906904345 z22 (by decide +kernel)
lemma z406:V 481036545202 481036533922 us4093 7:=trC 0x94328c2861c990110a28404798240b445348 z34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093:root 4093:=extension 4093 6 us4093 (fun w:Nat=>if w=63 then qn31 else if w=258048 then qn17 else if w=16515072 then qn39 else if w=qn18 then qn33 else if w=qn19 then qn34 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn41,137439150112,6),(1511996301952,275012157568,6),(2647847479424,414464475264,6),(qn41, qn40,6),(1512399054976,1374389665920,6),(1511996301952,1099645878400,6),(1581252782762,134381738,8),(1580984280730,68853792906,8),(481036478626,412316991650,6),(481036545202,481036533922,7)]) (by decide +kernel) (bc z397 (bc z398 (bc z399 (bc z400 (bc z401 (bc z402 (bc z403 (bc z404 (bc z405 (bc z406 Nz)))))))))))
abbrev us4094:List Nat:=[qn32, qn17, qn39, qn33, qn34, qn20, qn16, qn21, qn22, qn23, qn7]
lemma z407:V qn41 137439150112 us4094 6:=trC 0x9039819421094072884442c5 z14 (by decide +kernel)
lemma z408:V qn41 qn40 us4094 6:=trC 0x9019829431074082891444452c6 z246 (by decide +kernel)
lemma z409:V 481036412050 343597449346 us4094 6:=trC 0x901103947289984406345 z263 (by decide +kernel)
lemma z410:V 893362249762 824633851938 us4094 6:=trC 0x9029031419c84c95c7985346444 z179 (by decide +kernel)
lemma z411:V qn56 1099511627938 us4094 6:=trC 0x902148905a017476449432c9 z149 (by decide +kernel)
lemma z412:V 2561948065810 345744932866 us4094 6:=trC 0x901103a478897c8984406345 z263 (by decide +kernel)
lemma z413:V 893365977136 618475487264 us4094 6:=trC 0x9019829c31074085891444455c6 z246 (by decide +kernel)
lemma z414:V 3410875121704 2199157473320 us4094 6:=trC 0x9021480c5a418c7844a037496c6 z149 (by decide +kernel)
lemma z415:V 1443914514480 qn57 us4094 6:=trC 0x901982a03107408709144445746 z246 (by decide +kernel)
lemma z416:V qn56 1236950581410 us4094 6:=trC 0x902143901a087496479452c6a04 z179 (by decide +kernel)
lemma z417:V 3514507985481 2405332680777 us4094 7:=trC 0x907a06a489450cb6ca84c6c9003602784901 z184 (by decide +kernel)
lemma z418:V 1306341149224 137573171240 us4094 6:=trC 0x9021480c59412c7244a037496c6 z149 (by decide +kernel)
lemma z419:V qn59 551903297570 us4094 6:=trC 0x9021489059c15c74c4a438c97c6 z149 (by decide +kernel)
lemma z420:V qn54 qn55 us4094 6:=trC 0x901982a431074088891444458c6 z246 (by decide +kernel)
lemma z421:V 2683280830659 70866964675 us4094 7:=trC 0x906a47985948002783301a4430a7cb34994c z194 (by decide +kernel)
lemma z422:V 2691870798539 277025427659 us4094 8:=trC 0x904903a5084f78d7ce94824724594698ca4b7897ca z48 (by decide +kernel)
lemma z423:V 4092626471139 4056613388515 us4094 9:=trC 0x9079cba53a0f9431485cc8d47505c4005a4979160d9010468ca7d264e z221 (by decide +kernel)
lemma z424:V 119 83 qa71 4:=trC 0x2084006101183 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z425:V 4095 475 qa71 7:=ePV (Q:=475) (M:=4095) (A:=qa71) (K:=7) (Tz:=475) (Uz:=3620) (mQ:=qn3) (Gz:=32) (Iz:=34) (Lz:=[(119,5)]) (by decide +kernel) (bc z424 Nz) (by decide +kernel)
lemma z426:V 1443948077106 qn58 us4094 7:=trC 0x901103144a0970b64a74c985407346448 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z427:V 4095 1230 qa71 5:=ePV (Q:=1230) (M:=4095) (A:=qa71) (K:=5) (Tz:=1230) (Uz:=2865) (mQ:=qn1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z428:V 4095 1230 qa49 5:=trC 0x0 z427 (by decide +kernel)
lemma z429:V 28791 8262 qa49 4:=trC 0x9046107044101308345382 z38 (by decide +kernel)
lemma z430:V 56589 1036 qa49 4:=trC 0x30c23093c83873062c5284 z46 (by decide +kernel)
lemma z431:V 511 38 qa26 4:=trC 0x31890c6 z46 (by decide +kernel)
lemma z432:V 3647 1062 qa26 4:=trC 0x90460c71040412482852c2 z38 (by decide +kernel)
lemma z433:V 4039 1030 qa26 4:=trC 0x30021891882462c5284 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z434:V 4095 1062 qa26 6:=ePV (Q:=1062) (M:=4095) (A:=qa26) (K:=6) (Tz:=1062) (Uz:=3033) (mQ:=qn8) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(3647,5),(4039,5)]) (by decide +kernel) (bc z431 (bc z432 (bc z433 Nz))) (by decide +kernel)
lemma z435:V 48059 8330 qa49 6:=trC 0x20710430a30814534b1432c93063cc z434 (by decide +kernel)
lemma z436:V 65295 9230 qa49 6:=trC 0x20cb0080852012ca2c73033cc349386 z229 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z437:V 65535 9422 qa49 8:=ePV (Q:=9422) (M:=65535) (A:=qa49) (K:=8) (Tz:=9422) (Uz:=56113) (mQ:=qn6) (Gz:=545392672) (Iz:=562444514) (Lz:=[(4095,6),(28791,5),(56589,5),(48059,7),(65295,7)]) (by decide +kernel) (bc z428 (bc z429 (bc z430 (bc z435 (bc z436 Nz))))) (by decide +kernel)
lemma z438:V 3687934238762 2281865258 us4094 8:=trC 0x901144143a0974c64a6cba4d8d07ce84f9854487c68c7 z437 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn32 else if w=258048 then qn17 else if w=16515072 then qn39 else if w=qn18 then qn33 else if w=qn19 then qn34 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(qn41,137439150112,6),(qn41, qn40,6),(481036412050,343597449346,6),(893362249762,824633851938,6),(qn56,1099511627938,6),(2561948065810,345744932866,6),(893365977136,618475487264,6),(3410875121704,2199157473320,6),(1443914514480, qn57,6),(qn56,1236950581410,6),(3514507985481,2405332680777,7),(1306341149224,137573171240,6),(qn59,551903297570,6),(qn54, qn55,6),(2683280830659,70866964675,7),(2691870798539,277025427659,8),(4092626471139,4056613388515,9),(1443948077106, qn58,7),(3687934238762,2281865258,8)]) (by decide +kernel) (bc z407 (bc z408 (bc z409 (bc z410 (bc z411 (bc z412 (bc z413 (bc z414 (bc z415 (bc z416 (bc z417 (bc z418 (bc z419 (bc z420 (bc z421 (bc z422 (bc z423 (bc z426 (bc z438 Nz))))))))))))))))))))
abbrev us4095:List Nat:=[63,4032,258048,16515072, qn18, qn19, qn26, qn15, qn27, qn28, qn29, qn9]
lemma z439:V 488554364928 75162976256 us4095 6:=trC 0x9419829034c75084897c4805786 z77 (by decide +kernel)
lemma z440:V qn45 137455865856 us4095 6:=trC 0xa41902943747608649444305346 z77 (by decide +kernel)
lemma z441:V qn30 551903297728 us4095 6:=trC 0x9019429c37877c88497847c5246 z77 (by decide +kernel)
lemma z442:V 2818186414656 2199174250560 us4095 6:=trC 0x9c1902a432472482c96c4605746 z77 (by decide +kernel)
lemma z443:V 3849230221368 1099645845544 us4095 6:=trC 0xa419c2a037476c8709144145 z77 (by decide +kernel)
lemma z444:V 1787142709248 137573269504 us4095 6:=trC 0xa019c29437076c86494043c5346 z77 (by decide +kernel)
lemma z445:V 27 17 qa4 3:=trC 0x41103 z73 (by decide +kernel)
lemma z446:V 54 20 [56,9,18,36] 3:=trC 0x41082103144 z73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z447:V 63 29 [56,9,18,36] 4:=ePV (Q:=29) (M:=63) (A:=[56,9,18,36]) (K:=4) (Tz:=29) (Uz:=34) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(54,4)]) (by decide +kernel) (bc z446 Nz) (by decide +kernel)
lemma z448:V 455 197 qa4 4:=trC 0x1c5206184 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z449:V 511 213 qa4 6:=ePV (Q:=213) (M:=511) (A:=qa4) (K:=6) (Tz:=213) (Uz:=298) (mQ:=qn0) (Gz:=133152) (Iz:=137378) (Lz:=[(27,4),(54,4),(455,5)]) (by decide +kernel) (bc z445 (bc z75 (bc z448 Nz))) (by decide +kernel)
lemma z450:V 2652779839488 2342971768832 us4095 6:=trC 0x982a439416857466448088c97c7 z449 (by decide +kernel)
lemma z451:V qn30 qn37 us4095 6:=trC 0x9429c39017c5846784249 z449 (by decide +kernel)
lemma z452:V qn49 137506209792 us4095 6:=trC 0xa41982943747688649444385346 z77 (by decide +kernel)
lemma z453:V 2405768890560 2336478986432 us4095 6:=trC 0x902a439416057466441882c9 z449 (by decide +kernel)
lemma z454:V qn47 qn48 us4095 6:=trC 0x942a439017c58c67842c9 z449 (by decide +kernel)
lemma z455:V qn46 2336596590592 us4095 6:=trC 0x9c2943a416c56467443c8349447 z449 (by decide +kernel)
lemma z456:V 63 43 qa4 4:=trC 0x82145 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457:V 511 171 qa4 5:=ePV (Q:=171) (M:=511) (A:=qa4) (K:=5) (Tz:=171) (Uz:=340) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc z456 Nz) (by decide +kernel)
lemma z458:V 47883 10499 qa3 5:=trC 0xc33c93073482c63c4245 z457 (by decide +kernel)
lemma z459:V 3822 3110 qa3 5:=trC 0xc30c11c91482c6284245 z457 (by decide +kernel)
lemma z460:V 2827 2307 qa30 4:=trC 0xc20c32c5246204 z447 (by decide +kernel)
lemma z461:V 3598 3078 qa30 4:=trC 0xc20c30c12c5246284 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z462:V 4095 3383 qa30 6:=ePV (Q:=3383) (M:=4095) (A:=qa30) (K:=6) (Tz:=3383) (Uz:=712) (mQ:=qn8) (Gz:=2080) (Iz:=2145) (Lz:=[(2827,5),(3598,5)]) (by decide +kernel) (bc z460 (bc z461 Nz)) (by decide +kernel)
lemma z463:V 4095 3383 qa3 6:=trC 0x0 z462 (by decide +kernel)
lemma z464:V 3003 659 qa30 5:=trC 0xc32c92c7248246104245 z457 (by decide +kernel)
lemma z465:V 3822 710 qa30 5:=trC 0xc30c12c9287248246284245 z457 (by decide +kernel)
lemma z466:V 187 147 [240,17,34,68,136] 4:=trC 0xc20c31c51c4 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z467:V 255 215 [240,17,34,68,136] 4:=ePV (Q:=215) (M:=255) (A:=[240,17,34,68,136]) (K:=4) (Tz:=215) (Uz:=40) (mQ:=4095) (Gz:=32) (Iz:=31) (Lz:=[(187,5)]) (by decide +kernel) (bc z466 Nz) (by decide +kernel)
lemma z468:V 255 215 qa30 4:=trC 0x0 z467 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z469:V 4095 727 qa30 6:=ePV (Q:=727) (M:=4095) (A:=qa30) (K:=6) (Tz:=727) (Uz:=3368) (mQ:=qn3) (Gz:=133152) (Iz:=137248) (Lz:=[(3003,6),(3822,6),(255,5)]) (by decide +kernel) (bc z464 (bc z465 (bc z468 Nz))) (by decide +kernel)
lemma z470:V 65295 11527 qa3 6:=trC 0x3cc30938b34a3c8305387346 z469 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z471:V 511 175 qa4 4:=ePV (Q:=175) (M:=511) (A:=qa4) (K:=4) (Tz:=175) (Uz:=336) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z472:V 4039 1351 qa22 4:=trC 0x2472c92882442c6285 z471 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z473:V 4095 1375 qa22 6:=ePV (Q:=1375) (M:=4095) (A:=qa22) (K:=6) (Tz:=1375) (Uz:=2720) (mQ:=qn8) (Gz:=32) (Iz:=33) (Lz:=[(4039,5)]) (by decide +kernel) (bc z472 Nz) (by decide +kernel)
lemma z474:V 30583 9527 qa3 6:=trC 0x38c18628930a10428734b345308 z473 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z475:V 65535 11575 qa3 8:=ePV (Q:=11575) (M:=65535) (A:=qa3) (K:=8) (Tz:=11575) (Uz:=53960) (mQ:=qn6) (Gz:=545392672) (Iz:=562436258) (Lz:=[(47883,6),(3822,6),(4095,7),(65295,7),(30583,7)]) (by decide +kernel) (bc z458 (bc z459 (bc z463 (bc z470 (bc z474 Nz))))) (by decide +kernel)
lemma z476:V 3001108576960 758061895872 us4095 8:=trC 0xa449c39019428d084f78d7ce2c82472452c644c8cb7897ca z475 (by decide +kernel)
lemma z477:V qn52 758061830336 us4095 8:=trC 0xa049c390194289084f78d7ce28824724528640c88b7897ca z475 (by decide +kernel)
lemma z478:V 61695 59 qa59 4:=trC 0x3843ca3013473461cc10334938b302308 z346 (by decide +kernel)
lemma z479:V 30471 1283 qa59 4:=trC 0x389346303307044288245382 z100 (by decide +kernel)
lemma z480:V 48048 2352 qa59 4:=trC 0x3c93463031c73441012c82453c2 z100 (by decide +kernel)
lemma z481:V 61166 3114 qa59 6:=trC 0x3861880872853c20842c134a38c3cb349 z356 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z482:V 65535 3387 qa59 7:=ePV (Q:=3387) (M:=65535) (A:=qa59) (K:=7) (Tz:=3387) (Uz:=62148) (mQ:=qn10) (Gz:=8521760) (Iz:=8530082) (Lz:=[(61695,5),(30471,5),(48048,5),(61166,7)]) (by decide +kernel) (bc z478 (bc z479 (bc z480 (bc z481 Nz)))) (by decide +kernel)
lemma z483:V 65535 3387 qa38 7:=trC 0x0 z482 (by decide +kernel)
lemma z484:V 1044735 131131 qa38 6:=trC 0x3853cd3c13494874cf40344b4884904c414c4064ce48248a z352 (by decide +kernel)
lemma z485:V 489223 132355 qa38 6:=trC 0x38648808728530240400320134a44c30b349 z356 (by decide +kernel)
lemma z486:V 489328 132400 qa38 6:=trC 0x38648828530240428320134a44c38b349 z356 (by decide +kernel)
lemma z487:V 768944 133424 qa38 6:=trC 0x3c64c84c72c53024042c320134a44c3cb349 z356 (by decide +kernel)
lemma z488:V 978446 134154 qa38 6:=trC 0x3864880872853c24c44c32c134a44c3cb349 z356 (by decide +kernel)
lemma z489:V 61166 3114 qa38 6:=trC 0x3861880872853c20842c134a38c3cb349 z356 (by decide +kernel)
def tc490:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (4253,3,[13,136,144,4113])) (.leaf (43022,3,[4,14,10242,34824]))) (.bZ 120 (.leaf (36893,3,[4,13,4113,32792])) (.leaf (4253,3,[13,136,148,4113])))) (.bZ 240 (.bZ 200 (.leaf (1542,3,[514,1536])) (.leaf (197376,3,[768,131584]))) (.bZ 280 (.leaf (2720,3,[544,2560])) (.leaf (53469,4,[13,208,16452,32904]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (36366,4,[14,514,1028,3584,34824])) (.leaf (13575,4,[7,1028,4101,4353,9474]))) (.bZ 440 (.leaf (1632,3,[544,1536])) (.leaf (3598,4,[514,1028,3584])))) (.bZ 560 (.bZ 520 (.leaf (14768,4,[176,2176,4368,8224,10528])) (.leaf (1799,4,[514,1028,1792]))) (.bZ 600 (.leaf (657920,3,[2560,131584])) (.bZ 640 (.leaf (22320,4,[544,1792,4368,4864,17456])) (.leaf (13575,4,[7,1028,4353,8194,9474])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc490:treeOK qn0 134459 tc490=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z490:V qn0 134459 qa38 9:=ePX (Q:=134459) (M:=qn0) (A:=qa38) (K:=9) (Tz:=134459) (Uz:=914116) (mQ:=qn12) (Gz:=qn9) (Iz:=2373548910753) (Lz:=[(65535,8),(1044735,7),(489223,7),(489328,7),(768944,7),(978446,7),(61166,7)]) (speedPick (marker5 tc490) oc490) (by decide +kernel) (bc z483 (bc z484 (bc z485 (bc z486 (bc z487 (bc z488 (bc z489 Nz))))))) (by decide +kernel)
lemma z491:V 3559454358771 2147684579 us4095 9:=trC 0xa0f89328710340ba508d42c814444c90d79178590994e7d27c694a z490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z492:V 511 15 qa4 3:=ePV (Q:=15) (M:=511) (A:=qa4) (K:=3) (Tz:=15) (Uz:=496) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z493:V 3647 15 qa22 3:=trC 0x2882c9247 z492 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z494:V 4095 207 qa22 5:=ePV (Q:=207) (M:=4095) (A:=qa22) (K:=5) (Tz:=207) (Uz:=3888) (mQ:=qn1) (Gz:=32) (Iz:=33) (Lz:=[(3647,4)]) (by decide +kernel) (bc z493 Nz) (by decide +kernel)
lemma z495:V 905437 20509 qa33 5:=trC 0xc34cc1c63c90c248b18538840a184307 z494 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z496:V 4095 1135 qa22 6:=ePV (Q:=1135) (M:=4095) (A:=qa22) (K:=6) (Tz:=1135) (Uz:=2960) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z497:V 768779 137483 qa33 6:=trC 0xc33c94cc4c634844b24530740a3c4 z496 (by decide +kernel)
lemma z498:V 978446 150542 qa33 6:=trC 0xc33c94cc4c634844b2450c138748a444 z496 (by decide +kernel)
lemma z499:V 487543 151607 qa33 6:=trC 0x48c18638940a10430744b305348 z473 (by decide +kernel)
lemma z500:V 723899 133435 qa33 6:=trC 0xc34cc1c64c940a1044c744b1c5408 z473 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z501:V 511 143 qa4 4:=ePV (Q:=143) (M:=511) (A:=qa4) (K:=4) (Tz:=143) (Uz:=368) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z502:V 4039 1095 qa22 4:=trC 0x2061c51842c9288247 z501 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z503:V 4095 1119 qa22 6:=ePV (Q:=1119) (M:=4095) (A:=qa22) (K:=6) (Tz:=1119) (Uz:=2976) (mQ:=qn3) (Gz:=32) (Iz:=33) (Lz:=[(4039,5)]) (by decide +kernel) (bc z502 Nz) (by decide +kernel)
lemma z504:V 766139 135227 qa33 6:=trC 0xc34cc3c91c640a30710444b348345 z503 (by decide +kernel)
lemma z505:V 53469 29 qa3 3:=trC 0x820c33883c9307305386304 z492 (by decide +kernel)
lemma z506:V 3822 3118 qa3 4:=trC 0x810c31c91482842c6245 z471 (by decide +kernel)
lemma z507:V 60942 11278 qa3 4:=trC 0x810c33873c93482842c6245 z471 (by decide +kernel)
lemma z508:V 48059 10555 qa3 6:=trC 0xc33cc1c63c930a1043c734b1c5308 z473 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z509:V 65535 11583 qa3 7:=ePV (Q:=11583) (M:=65535) (A:=qa3) (K:=7) (Tz:=11583) (Uz:=53952) (mQ:=qn14) (Gz:=545392672) (Iz:=545400995) (Lz:=[(53469,4),(3822,5),(60942,5),(30583,7),(48059,7)]) (by decide +kernel) (bc z505 (bc z506 (bc z507 (bc z474 (bc z508 Nz))))) (by decide +kernel)
lemma z510:V 987135 134463 qa33 7:=trC 0x48f4d040d44e z509 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z511:V 4095 863 qa22 5:=ePV (Q:=863) (M:=4095) (A:=qa22) (K:=5) (Tz:=863) (Uz:=3232) (mQ:=qn8) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z512:V 48059 6459 qa3 5:=trC 0x34b2481450c33cc3c924630a3c7304 z511 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z513:V 4095 1343 qa30 5:=ePV (Q:=1343) (M:=4095) (A:=qa30) (K:=5) (Tz:=1343) (Uz:=2752) (mQ:=qn8) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z514:V 61695 20543 qa3 5:=trC 0x3cc38b34a309 z513 (by decide +kernel)
lemma z515:V 61166 19502 qa3 6:=trC 0xc33c91cc1c634834b2450c138738a344 z496 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z516:V 65535 23871 qa3 7:=ePV (Q:=23871) (M:=65535) (A:=qa3) (K:=7) (Tz:=23871) (Uz:=41664) (mQ:=qn35) (Gz:=133152) (Iz:=133217) (Lz:=[(48059,6),(61695,6),(61166,7)]) (by decide +kernel) (bc z512 (bc z514 (bc z515 Nz))) (by decide +kernel)
lemma z517:V 65535 23871 qa33 7:=trC 0x0 z516 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z518:V qn0 154943 qa33 9:=ePV (Q:=154943) (M:=qn0) (A:=qa33) (K:=9) (Tz:=154943) (Uz:=893632) (mQ:=qn13) (Gz:=142971416741920) (Iz:=147440364300451) (Lz:=[(905437,6),(768779,7),(978446,7),(487543,7),(723899,7),(766139,7),(987135,8),(65535,8)]) (by decide +kernel) (bc z495 (bc z497 (bc z498 (bc z499 (bc z500 (bc z504 (bc z510 (bc z517 Nz)))))))) (by decide +kernel)
lemma z519:V 1884869998272 1857724453056 us4095 9:=trC 0xa0489428871040c9c38532476cf70b9427d270664e64a90179164560d609 z518 (by decide +kernel)
lemma z520:V 195 129 qa4 3:=trC 0x411c3184 z73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z521:V 511 169 qa4 5:=ePV (Q:=169) (M:=511) (A:=qa4) (K:=5) (Tz:=169) (Uz:=342) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(195,4)]) (by decide +kernel) (bc z520 Nz) (by decide +kernel)
lemma z522:V 4088 1352 qa72 5:=trC 0x1431020c12c92882472c6285244 z521 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z523:V 4095 1359 qa72 6:=ePV (Q:=1359) (M:=4095) (A:=qa72) (K:=6) (Tz:=1359) (Uz:=2736) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(4088,6)]) (by decide +kernel) (bc z522 Nz) (by decide +kernel)
lemma z524:V 29183 8527 qa99 6:=trC 0x38c34b30a z523 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z525:V 32767 11087 qa99 7:=ePV (Q:=11087) (M:=32767) (A:=qa99) (K:=7) (Tz:=11087) (Uz:=21680) (mQ:=qn44) (Gz:=32) (Iz:=32) (Lz:=[(29183,7)]) (by decide +kernel) (bc z524 Nz) (by decide +kernel)
lemma z526:V 489335 152855 qa42 7:=trC 0x14524834b44e18644938c48f18444730a40d z525 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z527:V 4095 1355 qa72 6:=ePV (Q:=1355) (M:=4095) (A:=qa72) (K:=6) (Tz:=1355) (Uz:=2740) (mQ:=qn1) (Gz:=32) (Iz:=32) (Lz:=[(4088,6)]) (by decide +kernel) (bc z522 Nz) (by decide +kernel)
lemma z528:V 723899 133395 qa42 6:=trC 0x1c64cc0c34c91c544b24824440a4c7 z527 (by decide +kernel)
lemma z529:V 30471 9473 qa3 5:=trC 0x389348307286245384 z521 (by decide +kernel)
lemma z530:V 45243 8337 qa3 5:=trC 0xc33c9348307346345344 z521 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z531:V 65535 9681 qa3 7:=ePV (Q:=9681) (M:=65535) (A:=qa3) (K:=7) (Tz:=9681) (Uz:=55854) (mQ:=qn6) (Gz:=2080) (Iz:=2145) (Lz:=[(30471,6),(45243,6)]) (by decide +kernel) (bc z529 (bc z530 Nz)) (by decide +kernel)
lemma z532:V 1048560 154896 qa42 7:=trC 0x1c41831421014d048f44e40d4cc48b44a4094c8487446405 z531 (by decide +kernel)
lemma z533:V 30576 9488 qa88 5:=trC 0x183142101389348307286245384 z521 (by decide +kernel)
lemma z534:V 3822 1030 qa88 3:=trC 0x1451822c92462830c7281 z97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z535:V 65535 9495 qa88 7:=ePV (Q:=9495) (M:=65535) (A:=qa88) (K:=7) (Tz:=9495) (Uz:=56040) (mQ:=qn6) (Gz:=2080) (Iz:=2273) (Lz:=[(30576,6),(3822,4)]) (by decide +kernel) (bc z533 (bc z534 Nz)) (by decide +kernel)
lemma z536:V 1044735 151575 qa42 7:=trC 0x4d048f44e40d4cc48b44a409 z535 (by decide +kernel)
lemma z537:V 921326 134150 qa42 6:=trC 0x1c64c80c72c50c24842814ca44c48b4c9 z356 (by decide +kernel)
lemma z538:V 61166 19462 qa42 6:=trC 0x14734824604534b3cc3ca0c93c33843423c1 z102 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z539:V qn0 154903 qa42 9:=ePV (Q:=154903) (M:=qn0) (A:=qa42) (K:=9) (Tz:=154903) (Uz:=893672) (mQ:=qn63) (Gz:=qn7) (Iz:=37086435489) (Lz:=[(489335,8),(723899,7),(1048560,8),(1044735,8),(921326,7),(61166,7)]) (by decide +kernel) (bc z526 (bc z528 (bc z532 (bc z536 (bc z537 (bc z538 Nz)))))) (by decide +kernel)
lemma z540:V 1884869996571 71018057739 us4095 9:=trC 0xa0871089410440c94664e7d264a9c76cf85310370b90560d791609 z539 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=extension 4095 6 us4095 (fun w:Nat=>if w=qn20 then qn26 else if w=qn16 then qn15 else if w=qn21 then qn27 else if w=qn22 then qn28 else if w=qn23 then qn29 else if w=qn7 then qn9 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(488554364928,75162976256,6),(qn45,137455865856,6),(qn30,551903297728,6),(2818186414656,2199174250560,6),(3849230221368,1099645845544,6),(1787142709248,137573269504,6),(2652779839488,2342971768832,6),(qn30, qn37,6),(qn49,137506209792,6),(2405768890560,2336478986432,6),(qn47, qn48,6),(qn46,2336596590592,6),(3001108576960,758061895872,8),(qn52,758061830336,8),(3559454358771,2147684579,9),(1884869998272,1857724453056,9),(1884869996571,71018057739,9)]) (by decide +kernel) (bc z439 (bc z440 (bc z441 (bc z442 (bc z443 (bc z444 (bc z450 (bc z451 (bc z452 (bc z453 (bc z454 (bc z455 (bc z476 (bc z477 (bc z491 (bc z519 (bc z540 Nz))))))))))))))))))
lemma z541:V 30583 8275 qa7 7:=trC 0x24834704528c34a38b089084303 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z542:V 65535 8403 qa7 8:=ePV (Q:=8403) (M:=65535) (A:=qa7) (K:=8) (Tz:=8403) (Uz:=57132) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(30583,8)]) (by decide +kernel) (bc z541 Nz) (by decide +kernel)
lemma z543:V 1048560 134448 qa5 8:=trC 0x34a34644e44238b38748f4833cc3c84d04c430930540d401 z542 (by decide +kernel)
lemma z544:V 48059 8339 qa7 7:=trC 0x2483470453cb0c9303 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z545:V 65535 8407 qa7 8:=ePV (Q:=8407) (M:=65535) (A:=qa7) (K:=8) (Tz:=8407) (Uz:=57128) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(48059,8)]) (by decide +kernel) (bc z544 Nz) (by decide +kernel)
lemma z546:V 1048335 134407 qa5 8:=trC 0x34a34644e3cc3c84d030930540d38b38748f z545 (by decide +kernel)
lemma z547:V 61166 3110 qa19 7:=trC 0x3482462470453cc3ca34b0c93843423c33c1 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z548:V 65535 3383 qa19 8:=ePV (Q:=3383) (M:=65535) (A:=qa19) (K:=8) (Tz:=3383) (Uz:=62152) (mQ:=qn10) (Gz:=32) (Iz:=32) (Lz:=[(61166,8)]) (by decide +kernel) (bc z547 Nz) (by decide +kernel)
lemma z549:V 65535 3383 qa5 8:=trC 0x0 z548 (by decide +kernel)
lemma z550:V 32711 4483 qa100 7:=trC 0x24818630700520a38b089384082343341 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z551:V 32767 4491 qa100 8:=ePV (Q:=4491) (M:=32767) (A:=qa100) (K:=8) (Tz:=4491) (Uz:=28276) (mQ:=qn44) (Gz:=32) (Iz:=32) (Lz:=[(32711,8)]) (by decide +kernel) (bc z550 Nz) (by decide +kernel)
lemma z552:V 978670 134182 qa5 8:=trC 0x34a34714444d0413cc3c91c64cf1c34cb4c834548e4c2 z551 (by decide +kernel)
lemma z553:V 32711 8515 qa60 7:=trC 0x28828634704520a38b089084342303 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z554:V 32767 8539 qa60 8:=ePV (Q:=8539) (M:=32767) (A:=qa60) (K:=8) (Tz:=8539) (Uz:=24228) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(32711,8)]) (by decide +kernel) (bc z553 Nz) (by decide +kernel)
lemma z555:V 768955 133427 qa5 8:=trC 0x34b24844e1453cc3c94cf0c324630a3c740d404 z554 (by decide +kernel)
lemma z556:V 32760 8536 qa60 7:=trC 0x28828634720a38b389384342303381 z66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z557:V 32767 8543 qa60 8:=ePV (Q:=8543) (M:=32767) (A:=qa60) (K:=8) (Tz:=8543) (Uz:=24224) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(32760,8)]) (by decide +kernel) (bc z556 Nz) (by decide +kernel)
lemma z558:V 489335 132407 qa5 8:=trC 0x34b24844e14538c44948f18630a44740d444 z557 (by decide +kernel)
lemma z559:V 30576 8240 qa7 4:=trC 0x243342141289388286305304 z46 (by decide +kernel)
lemma z560:V 47883 8195 qa7 4:=trC 0x2433423412c93c80c72c6305344 z46 (by decide +kernel)
lemma z561:V 3822 38 qa7 4:=trC 0x2431421412c90c72860c5244 z46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z562:V 65535 8247 qa7 7:=ePV (Q:=8247) (M:=65535) (A:=qa7) (K:=7) (Tz:=8247) (Uz:=57288) (mQ:=qn14) (Gz:=133152) (Iz:=141474) (Lz:=[(30576,5),(47883,5),(3822,5)]) (by decide +kernel) (bc z559 (bc z560 (bc z561 Nz))) (by decide +kernel)
lemma z563:V 1044735 131127 qa5 7:=trC 0x34a44e3cc4d038b48f30940d z562 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z564:V qn0 134455 qa5 10:=ePV (Q:=134455) (M:=qn0) (A:=qa5) (K:=10) (Tz:=134455) (Uz:=914120) (mQ:=qn12) (Gz:=qn9) (Iz:=2372458125409) (Lz:=[(1048560,9),(1048335,9),(65535,9),(978670,9),(768955,9),(489335,9),(1044735,8)]) (by decide +kernel) (bc z543 (bc z546 (bc z549 (bc z552 (bc z555 (bc z558 (bc z563 Nz))))))) (by decide +kernel)
lemma z565:V 28998219483 2147586251 (inpA 3959) 10:=trC 0x4ce4ca7d21c659040c89428810454f58b85388710384d849791885 z564 (by decide +kernel)
lemma sol3959:root 3959:=killP (Ms:=28998219483) (Ks:=10) (by decide +kernel) z565
lemma z566:V 195 129 qa73 3:=trC 0x1821c11c4183 z12 (by decide +kernel)
lemma z567:V 216 136 qa73 3:=trC 0x1821c1103 z12 (by decide +kernel)
lemma z568:V 360 264 qa73 3:=trC 0x182201143 z12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z569:V 511 397 qa73 7:=ePV (Q:=397) (M:=511) (A:=qa73) (K:=7) (Tz:=397) (Uz:=114) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(195,4),(216,4),(360,4)]) (by decide +kernel) (bc z566 (bc z567 (bc z568 Nz))) (by decide +kernel)
lemma z570:V 208050 196770 (inpA 3963) 7:=trC 0x3474084494042852c60412822c3 z569 (by decide +kernel)
lemma sol3963:root 3963:=killP (Ms:=208050) (Ks:=7) (by decide +kernel) z570
lemma z571:V 11995710144 2298478784 (inpA 3951) 7:=trC 0x6476c86097c48457866c1242643 z569 (by decide +kernel)
lemma sol3951:root 3951:=killP (Ms:=11995710144) (Ks:=7) (by decide +kernel) z571
lemma z572:V 195 129 qa34 3:=trC 0x1c21811c4183 z0 (by decide +kernel)
lemma z573:V 216 136 qa34 3:=trC 0x1c2181104103 z0 (by decide +kernel)
lemma z574:V 390 132 qa34 3:=trC 0x1c22011c4 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z575:V 511 141 qa34 7:=ePV (Q:=141) (M:=511) (A:=qa34) (K:=7) (Tz:=141) (Uz:=370) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(195,4),(216,4),(390,4)]) (by decide +kernel) (bc z572 (bc z573 (bc z574 Nz))) (by decide +kernel)
lemma z576:V 20719939584 2164330496 (inpA 3935) 7:=trC 0x7c8889787645706604342403301 z575 (by decide +kernel)
lemma sol3935:root 3935:=killP (Ms:=20719939584) (Ks:=7) (by decide +kernel) z576
lemma z577:V 436315776 134316160 (inpA 3965) 7:=trC 0x2892476457066c43424033c1 z575 (by decide +kernel)
lemma sol3965:root 3965:=killP (Ms:=436315776) (Ks:=7) (by decide +kernel) z577
lemma z578:V 2720 2080 qa43 3:=trC 0x2412c21431c4 z73 (by decide +kernel)
lemma z579:V 1799 1283 qa61 4:=trC 0x242283201245286204 z447 (by decide +kernel)
lemma z580:V 1904 1328 qa61 4:=trC 0x242283201145186184 z447 (by decide +kernel)
lemma z581:V 2992 2352 qa61 4:=trC 0x2422c32011451c61c4 z447 (by decide +kernel)
lemma z582:V 3822 3114 qa61 6:=trC 0x2422832c11451861c4248289247 z449 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z583:V 4095 3387 qa61 7:=ePV (Q:=3387) (M:=4095) (A:=qa61) (K:=7) (Tz:=3387) (Uz:=708) (mQ:=qn8) (Gz:=8521760) (Iz:=8530082) (Lz:=[(1799,5),(1904,5),(2992,5),(3822,7)]) (by decide +kernel) (bc z579 (bc z580 (bc z581 (bc z582 Nz)))) (by decide +kernel)
lemma z584:V 4095 3387 qa43 7:=trC 0x0 z583 (by decide +kernel)
lemma z585:V 30471 9475 qa43 6:=trC 0x242283201345386304248289287 z449 (by decide +kernel)
lemma z586:V 30576 9520 qa43 6:=trC 0x242283201345386304388189347 z449 (by decide +kernel)
lemma z587:V 48048 10544 qa43 6:=trC 0x2422c32013453c63043c83c9347 z449 (by decide +kernel)
lemma z588:V 60942 11274 qa43 6:=trC 0x2422832c13453863c42482893c7 z449 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z589:V 65535 11579 qa43 9:=ePV (Q:=11579) (M:=65535) (A:=qa43) (K:=9) (Tz:=11579) (Uz:=53956) (mQ:=qn6) (Gz:=qn7) (Iz:=37086701669) (Lz:=[(2720,4),(4095,8),(30471,7),(30576,7),(48048,7),(60942,7)]) (by decide +kernel) (bc z578 (bc z584 (bc z585 (bc z586 (bc z587 (bc z588 Nz)))))) (by decide +kernel)
lemma z590:V 54761045235 2147684579 (inpA 4091) 9:=trC 0x34a40b44c3097ce88f8d078d1c6407448405403444 z589 (by decide +kernel)
lemma sol4091:root 4091:=killP (Ms:=54761045235) (Ks:=9) (by decide +kernel) z590
lemma z591:V 54761045235 2147684579 (inpA 3967) 9:=trC 0x34a7cb1cc04940e88f7d010d4468c74454427838c4 z589 (by decide +kernel)
lemma sol3967:root 3967:=killP (Ms:=54761045235) (Ks:=9) (by decide +kernel) z591
lemma z592:V 816 528 qa7 3:=trC 0x242201144103 z0 (by decide +kernel)
lemma z593:V 1911 1555 qa7 6:=trC 0x241202283147108149144245286 z246 (by decide +kernel)
lemma z594:V 65295 11787 qa7 7:=trC 0x2412032822c434930b38a3cc3053873463c8 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z595:V 65535 11803 qa7 9:=ePV (Q:=11803) (M:=65535) (A:=qa7) (K:=9) (Tz:=11803) (Uz:=53732) (mQ:=qn10) (Gz:=133152) (Iz:=137381) (Lz:=[(816,4),(1911,7),(65295,8)]) (by decide +kernel) (bc z592 (bc z593 (bc z594 Nz))) (by decide +kernel)
lemma z596:V 973319866 134447274 (inpA 3579) 9:=trC 0x3ca34940b44c6ce64d70f7507461c54074480c20c1443744 z595 (by decide +kernel)
lemma sol3579:root 3579:=killP (Ms:=973319866) (Ks:=9) (by decide +kernel) z596
lemma z597:V 1563 1035 qa74 4:=trC 0x2420c6004281243 z172 (by decide +kernel)
lemma z598:V 1731 1091 qa74 4:=trC 0x2421860042811c5243 z172 (by decide +kernel)
lemma z599:V 4088 1128 qa74 6:=trC 0x2421880c52812c3 z149 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z600:V 4095 1131 qa74 8:=ePV (Q:=1131) (M:=4095) (A:=qa74) (K:=8) (Tz:=1131) (Uz:=2964) (mQ:=qn1) (Gz:=133152) (Iz:=137443) (Lz:=[(1563,5),(1731,5),(4088,7)]) (by decide +kernel) (bc z597 (bc z598 (bc z599 Nz))) (by decide +kernel)
lemma z601:V 38168312000 2164396224 (inpA 3999) 8:=trC 0x78a6076013048cc7498c34467cb648642345 z600 (by decide +kernel)
lemma sol3999:root 3999:=killP (Ms:=38168312000) (Ks:=8) (by decide +kernel) z601
lemma z602:V 28353601562 2281799690 (inpA 3551) 8:=trC 0x84a6c70c13c488c7091034067cb648345 z600 (by decide +kernel)
lemma sol3551:root 3551:=killP (Ms:=28353601562) (Ks:=8) (by decide +kernel) z602
lemma z603:V 65295 19719 qa10 7:=trC 0x3863c73453080820c30c128a2cb2c9 z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z604:V 65535 19831 qa10 8:=ePV (Q:=19831) (M:=65535) (A:=qa10) (K:=8) (Tz:=19831) (Uz:=45704) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(65295,8)]) (by decide +kernel) (bc z603 Nz) (by decide +kernel)
lemma z605:V 777975 152807 qa8 8:=trC 0x44f1c730b4d010424844c40e24644a4cd4454c9 z604 (by decide +kernel)
lemma z606:V 65295 11783 qa19 7:=trC 0x3463c73053880c32cb z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z607:V 65535 11831 qa19 8:=ePV (Q:=11831) (M:=65535) (A:=qa19) (K:=8) (Tz:=11831) (Uz:=53704) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(65295,8)]) (by decide +kernel) (bc z606 Nz) (by decide +kernel)
lemma z608:V 1014750 159950 qa8 8:=trC 0x44e1c608230a4d030810438c48f20710344b40d205201489 z607 (by decide +kernel)
lemma z609:V 24311 4775 qa101 7:=trC 0x3063872c52880822c32c12c428a38930c z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z610:V 32767 5039 qa101 8:=ePV (Q:=5039) (M:=32767) (A:=qa101) (K:=8) (Tz:=5039) (Uz:=27728) (mQ:=qn44) (Gz:=32) (Iz:=32) (Lz:=[(24311,8)]) (by decide +kernel) (bc z609 Nz) (by decide +kernel)
lemma z611:V 1047583 160783 qa8 8:=trC 0x44d4cf40c3cb48e4484ca4073c6489 z610 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z612:V 511 159 qa34 4:=ePV (Q:=159) (M:=511) (A:=qa34) (K:=4) (Tz:=159) (Uz:=352) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z613:V 1911 567 qa17 4:=trC 0x248145289186287284 z612 (by decide +kernel)
lemma z614:V 455 131 qa34 3:=trC 0x1c22061841c10851c3 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z615:V 511 155 qa34 4:=ePV (Q:=155) (M:=511) (A:=qa34) (K:=4) (Tz:=155) (Uz:=356) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(455,4)]) (by decide +kernel) (bc z614 Nz) (by decide +kernel)
lemma z616:V 3003 563 qa17 4:=trC 0x2481452c90c32462c7244 z615 (by decide +kernel)
lemma z617:V 119 35 [15,17,68,136] 3:=trC 0x142186104181085183 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z618:V 255 35 [15,17,68,136] 4:=ePV (Q:=35) (M:=255) (A:=[15,17,68,136]) (K:=4) (Tz:=35) (Uz:=220) (mQ:=32767) (Gz:=32) (Iz:=32) (Lz:=[(119,4)]) (by decide +kernel) (bc z617 Nz) (by decide +kernel)
lemma z619:V 4080 560 qa17 4:=trC 0x2462872c82052422832c4201 z618 (by decide +kernel)
lemma z620:V 3598 518 qa17 3:=trC 0x2422c6284241285 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z621:V 4095 567 qa17 6:=ePV (Q:=567) (M:=4095) (A:=qa17) (K:=6) (Tz:=567) (Uz:=3528) (mQ:=qn1) (Gz:=8521760) (Iz:=9050209) (Lz:=[(1911,5),(3003,5),(4080,5),(3598,4)]) (by decide +kernel) (bc z613 (bc z616 (bc z619 (bc z620 Nz)))) (by decide +kernel)
lemma z622:V 951229 131245 qa8 6:=trC 0x44a4cc48b3c91c64483c7445082444443 z621 (by decide +kernel)
lemma z623:V 984030 131278 qa8 6:=trC 0x44a4cc48b4091c6448407405082404403401 z621 (by decide +kernel)
lemma z624:V 507360 144608 qa8 7:=trC 0x4464874053c83c220348144430a34b2c934c z194 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z625:V qn0 161007 qa8 10:=ePV (Q:=161007) (M:=qn0) (A:=qa8) (K:=10) (Tz:=161007) (Uz:=887568) (mQ:=qn13) (Gz:=qn7) (Iz:=37103736929) (Lz:=[(777975,9),(1014750,9),(1047583,9),(951229,7),(984030,7),(507360,8)]) (by decide +kernel) (bc z605 (bc z608 (bc z611 (bc z622 (bc z623 (bc z624 Nz)))))) (by decide +kernel)
lemma z626:V 8255455 1167823 (inpA 3831) 10:=trC 0x51259455359155020828a28928728638d58f54e54c58b z625 (by decide +kernel)
lemma sol3831:root 3831:=killP (Ms:=8255455) (Ks:=10) (by decide +kernel) z626
lemma z627:V 365 33 qa75 4:=trC 0x142204086201183205 z5 (by decide +kernel)
lemma z628:V 2600 544 qa75 3:=trC 0x1420c12c4243 z0 (by decide +kernel)
lemma z629:V 3647 563 qa75 6:=trC 0x1430c21012c9248287 z26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z630:V 4095 691 qa75 8:=ePV (Q:=691) (M:=4095) (A:=qa75) (K:=8) (Tz:=691) (Uz:=3404) (mQ:=qn1) (Gz:=133152) (Iz:=137507) (Lz:=[(365,5),(2600,4),(3647,7)]) (by decide +kernel) (bc z627 (bc z628 (bc z629 Nz))) (by decide +kernel)
lemma z631:V 28353601562 2281799690 (inpA 3067) 8:=trC 0x40670988c1033446477ca0413c56c884b342 z630 (by decide +kernel)
lemma sol3067:root 3067:=killP (Ms:=28353601562) (Ks:=8) (by decide +kernel) z631
lemma z632:V 38168312000 2164396224 (inpA 2043) 8:=trC 0x4467498cc8c33446477ca1c130560878b642 z630 (by decide +kernel)
lemma sol2043:root 2043:=killP (Ms:=38168312000) (Ks:=8) (by decide +kernel) z632
lemma z633:V 436315802 134316170 (inpA 3581) 8:=trC 0x6c70c13c428c7091034061cb648345 z600 (by decide +kernel)
lemma sol3581:root 3581:=killP (Ms:=436315802) (Ks:=8) (by decide +kernel) z633
lemma z634:V 28784 24656 qa13 4:=trC 0x182144106381343305 z19 (by decide +kernel)
lemma z635:V 57568 24768 qa13 4:=trC 0x1821441c63813433c5 z19 (by decide +kernel)
lemma z636:V 61695 24791 qa13 7:=trC 0x38b34a3cc309 z184 (by decide +kernel)
lemma z637:V 4095 1239 qa13 7:=trC 0x1811431c210428924b2ca1451c7 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z638:V 65535 25815 qa13 9:=ePV (Q:=25815) (M:=65535) (A:=qa13) (K:=9) (Tz:=25815) (Uz:=39720) (mQ:=qn6) (Gz:=8521760) (Iz:=8788260) (Lz:=[(28784,5),(57568,5),(61695,8),(4095,8)]) (by decide +kernel) (bc z634 (bc z635 (bc z636 (bc z637 Nz)))) (by decide +kernel)
lemma z639:V 41886316992 6443651520 (inpA 3835) 9:=trC 0x38750b80f2034485cc8d05c430548978d8013464ca7ce442 z638 (by decide +kernel)
lemma sol3835:root 3835:=killP (Ms:=41886316992) (Ks:=9) (by decide +kernel) z639
lemma z640:V 16361718720 6661603776 (inpA 3823) 9:=trC 0x68750b80f2036c854c85024460548978d6816464ca7ce6c2 z638 (by decide +kernel)
lemma sol3823:root 3823:=killP (Ms:=16361718720) (Ks:=9) (by decide +kernel) z640
lemma z641:V 855850227 16978147 (inpA 4027) 9:=trC 0x30760b30f00340870c61010444574970d14134664a40e z638 (by decide +kernel)
lemma sol4027:root 4027:=killP (Ms:=855850227) (Ks:=9) (by decide +kernel) z641
lemma z642:V 1799 774 qa17 4:=trC 0x242284206241245 z19 (by decide +kernel)
lemma z643:V 1904 864 qa17 4:=trC 0x242284206201183 z19 (by decide +kernel)
lemma z644:V 2827 778 qa17 4:=trC 0x2422c42062412c3245 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z645:V 4095 878 qa17 8:=ePV (Q:=878) (M:=4095) (A:=qa17) (K:=8) (Tz:=878) (Uz:=3217) (mQ:=qn3) (Gz:=133152) (Iz:=145635) (Lz:=[(1799,5),(1904,5),(2827,5)]) (by decide +kernel) (bc z642 (bc z643 (bc z644 Nz))) (by decide +kernel)
lemma z646:V 32715694080 6643892224 (inpA 3807) 8:=trC 0x80a88c84b7c96867086c76453824043c3341 z645 (by decide +kernel)
lemma sol3807:root 3807:=killP (Ms:=32715694080) (Ks:=8) (by decide +kernel) z646
lemma z647:V 38168309795 2164396067 (inpA 3966) 8:=trC 0x4a64c34b7c97484478c5002604303781 z645 (by decide +kernel)
lemma sol3966:root 3966:=killP (Ms:=38168309795) (Ks:=8) (by decide +kernel) z647
lemma z648:V 503441280 201441664 (inpA 3837) 8:=trC 0x20a28c20b1c96867086c76453824043c3341 z645 (by decide +kernel)
lemma sol3837:root 3837:=killP (Ms:=503441280) (Ks:=8) (by decide +kernel) z648
lemma z649:V 453097152 151097536 (inpA 4029) 8:=trC 0x18a28c18b1c96067086c76453024043c3341 z645 (by decide +kernel)
lemma sol4029:root 4029:=killP (Ms:=453097152) (Ks:=8) (by decide +kernel) z649
lemma z650:V 12339 8211 qa62 4:=trC 0x144346103305 z19 (by decide +kernel)
lemma z651:V 1911 1555 qa62 6:=trC 0x41147149108244286285 z263 (by decide +kernel)
lemma z652:V 48059 10779 qa62 7:=trC 0x4114a3471441431cc3c91c610b3083c5 z251 (by decide +kernel)
lemma z653:V 65295 11787 qa62 7:=trC 0x4134938b30a3cc3053873463c8 z425 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z654:V 65535 11803 qa62 9:=ePV (Q:=11803) (M:=65535) (A:=qa62) (K:=9) (Tz:=11803) (Uz:=53732) (mQ:=qn10) (Gz:=8521760) (Iz:=8788132) (Lz:=[(12339,5),(1911,7),(48059,8),(65295,8)]) (by decide +kernel) (bc z650 (bc z651 (bc z652 (bc z653 Nz)))) (by decide +kernel)
lemma z655:V 973319866 134447274 (inpA 3582) 9:=trC 0xc22466ce3ca10328770f40b3c42c875044c74144564d6c9 z654 (by decide +kernel)
lemma sol3582:root 3582:=killP (Ms:=973319866) (Ks:=9) (by decide +kernel) z655
lemma z656:V 41120 8320 qa1 3:=trC 0x3c23411c4143 z12 (by decide +kernel)
lemma z657:V 48048 8592 qa1 6:=trC 0x3c33013422c92c7248246104245 z14 (by decide +kernel)
lemma z658:V 61152 9408 qa1 6:=trC 0x3c33813422c9287248246284245 z14 (by decide +kernel)
lemma z659:V 65295 9475 qa1 6:=trC 0x3c938c3033460c730a0443883c2305 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z660:V 65535 9683 qa1 9:=ePV (Q:=9683) (M:=65535) (A:=qa1) (K:=9) (Tz:=9683) (Uz:=55852) (mQ:=qn10) (Gz:=8521760) (Iz:=9054373) (Lz:=[(41120,4),(48048,7),(61152,7),(65295,7)]) (by decide +kernel) (bc z656 (bc z657 (bc z658 (bc z659 Nz)))) (by decide +kernel)
lemma z661:V 46892497600 2298646720 (inpA 2015) 9:=trC 0x8d084f78d7ce2c42431811c274c6cb60964a4488c77857c6 z660 (by decide +kernel)
lemma sol2015:root 2015:=killP (Ms:=46892497600) (Ks:=9) (by decide +kernel) z661
lemma z662:V qn42 2164461603 (inpA 4030) 9:=trC 0x278660e30a10388770f40b7848c875044c7c564d609 z654 (by decide +kernel)
lemma sol4030:root 4030:=killP (Ms:=qn42) (Ks:=9) (by decide +kernel) z662
lemma z663:V 24672 8256 qa10 3:=trC 0x382341184143 z12 (by decide +kernel)
lemma z664:V 30576 8528 qa10 6:=trC 0x383301342289287248286104285 z14 (by decide +kernel)
lemma z665:V 65295 8459 qa10 6:=trC 0x3873c53063482c92ca0c10c2 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z666:V 65535 8667 qa10 9:=ePV (Q:=8667) (M:=65535) (A:=qa10) (K:=9) (Tz:=8667) (Uz:=56868) (mQ:=qn10) (Gz:=133152) (Iz:=141477) (Lz:=[(24672,4),(30576,7),(65295,7)]) (by decide +kernel) (bc z663 (bc z664 (bc z665 Nz))) (by decide +kernel)
lemma z667:V qn42 2164461603 (inpA 3039) 9:=trC 0x88f8d078d7ce70b74c60964a4074487857c67837c4 z666 (by decide +kernel)
lemma sol3039:root 3039:=killP (Ms:=qn42) (Ks:=9) (by decide +kernel) z667
lemma z668:V 973319866 134447274 (inpA 3069) 9:=trC 0x28f2d024d1ce70b74c6c964a407448745446743444441 z666 (by decide +kernel)
lemma sol3069:root 3069:=killP (Ms:=973319866) (Ks:=9) (by decide +kernel) z668
lemma z669:V 12336 8208 qa19 3:=trC 0x342301144103 z0 (by decide +kernel)
lemma z670:V 816 528 qa17 3:=trC 0x242201144103 z0 (by decide +kernel)
lemma z671:V 3598 522 qa17 3:=trC 0x2422862c42410852c3 z30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z672:V 4095 539 qa17 7:=ePV (Q:=539) (M:=4095) (A:=qa17) (K:=7) (Tz:=539) (Uz:=3556) (mQ:=qn3) (Gz:=2080) (Iz:=2275) (Lz:=[(816,4),(3598,4)]) (by decide +kernel) (bc z670 (bc z671 Nz)) (by decide +kernel)
lemma z673:V 61695 8219 qa19 7:=trC 0x34a38b3cc309 z672 (by decide +kernel)
lemma z674:V 65295 11787 qa19 7:=trC 0x3463873053c8 z194 (by decide +kernel)
def tc675:TreeB:=(.bZ 400 (.bZ 200 (.bZ 80 (.bZ 40 (.leaf (43264,3,[256,2304,34816])) (.leaf (25856,3,[256,1280,17408]))) (.bZ 120 (.leaf (12336,3,[48,8224])) (.bZ 160 (.leaf (12336,3,[4112,12288])) (.leaf (48048,5,[176,2816,4368,39312]))))) (.bZ 280 (.bZ 240 (.leaf (1799,4,[7,257,1028])) (.leaf (40972,3,[4,12,32776]))) (.bZ 320 (.leaf (30576,5,[112,1792,4368,21840])) (.bZ 360 (.leaf (30576,5,[112,1792,4368,4464,17472])) (.leaf (65295,6,[15,3840,4353,17412,34824])))))) (.bZ 600 (.bZ 480 (.bZ 440 (.leaf (28791,6,[7,119,4113,16452])) (.leaf (40972,3,[4,12,32780]))) (.bZ 520 (.leaf (61695,6,[15,4113,32904,49404])) (.bZ 560 (.leaf (61695,5,[15,4113,12291,33016])) (.leaf (61455,5,[4097,4111,16388,32783]))))) (.bZ 720 (.bZ 640 (.leaf (29744,5,[48,4112,5136,21520])) (.bZ 680 (.leaf (47536,6,[176,2304,4368,39312,39312])) (.leaf (61695,5,[15,4113,16628,32904,53501])))) (.bZ 760 (.leaf (45240,5,[0,184,4112,4272,32904])) (.bZ 800 (.leaf (65295,6,[15,7937,17412,34824,39177])) (.leaf (48653,6,[13,1028,5125,7681,34824])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc675:treeOK 65535 11803 tc675=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z675:V 65535 11803 qa19 9:=ePX (Q:=11803) (M:=65535) (A:=qa19) (K:=9) (Tz:=11803) (Uz:=53732) (mQ:=qn10) (Gz:=133152) (Iz:=137317) (Lz:=[(12336,4),(61695,8),(65295,8)]) (speedPick (marker5 tc675) oc675) (by decide +kernel) (bc z669 (bc z673 (bc z674 Nz))) (by decide +kernel)
lemma z676:V 973319866 134447274 (inpA 3567) 9:=trC 0x6ce2460c23ca70f28710340b7502c874444c64d4457416c9 z675 (by decide +kernel)
lemma sol3567:root 3567:=killP (Ms:=973319866) (Ks:=9) (by decide +kernel) z676
lemma z677:V qn42 2164461603 (inpA 4015) 9:=trC 0x60e78600230a70f88710340b7508c878444c64d7c5609 z675 (by decide +kernel)
lemma sol4015:root 4015:=killP (Ms:=qn42) (Ks:=9) (by decide +kernel) z677
lemma z678:V 3510 278 qa76 5:=trC 0x822c1143204285287 z166 (by decide +kernel)
lemma z679:V 29183 8543 qa76 7:=trC 0x38c30a34b z34 (by decide +kernel)
lemma z680:V 32319 8735 qa76 7:=trC 0x863872c508800230324134b349 z194 (by decide +kernel)
def tc681:TreeB:=(.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (6660,3,[2560,4096,4608])) (.leaf (4140,3,[4096,4104,4136]))) (.bZ 120 (.leaf (24960,3,[8320,24576])) (.leaf (6660,3,[4096,4608,6656])))) (.bZ 240 (.bZ 200 (.leaf (446,5,[56,146,392])) (.leaf (188,5,[136,144,184]))) (.bZ 280 (.leaf (25604,3,[1024,9216,25600])) (.bZ 320 (.leaf (28038,4,[384,2308,3072,9346])) (.leaf (438,4,[48,292,384,402])))))) (.bZ 560 (.bZ 440 (.bZ 400 (.leaf (432,3,[48,144])) (.leaf (13827,4,[1536,9218,12288]))) (.bZ 480 (.leaf (24966,4,[384,16644,24576])) (.bZ 520 (.leaf (24966,4,[384,8322,8578,24576])) (.leaf (32319,6,[56,3584,4617,9234,28672]))))) (.bZ 640 (.bZ 600 (.leaf (3636,5,[48,1040,1552,3584])) (.leaf (32454,6,[3584,4800,9346,14018,28672]))) (.bZ 680 (.leaf (3510,4,[384,1170,2308,3072])) (.bZ 720 (.leaf (27702,5,[3072,9266,24576,25618])) (.leaf (28038,5,[384,3456,9346,24576])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc681:treeOK 32767 9055 tc681=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z681:V 32767 9055 qa76 9:=ePX (Q:=9055) (M:=32767) (A:=qa76) (K:=9) (Tz:=9055) (Uz:=23712) (mQ:=qn44) (Gz:=133152) (Iz:=137315) (Lz:=[(3510,6),(29183,8),(32319,8)]) (speedPick (marker5 tc681) oc681) (by decide +kernel) (bc z678 (bc z679 (bc z680 Nz))) (by decide +kernel)
lemma z682:V 38168312035 2164396259 (inpA 2046) 9:=trC 0x14374c8cf74644964b7ce1c57c860a78d184787 z681 (by decide +kernel)
lemma sol2046:root 2046:=killP (Ms:=38168312035) (Ks:=9) (by decide +kernel) z682
lemma z683:V 48048 8592 qa77 5:=trC 0x2c92472c83c33413022c62c4 z36 (by decide +kernel)
lemma z684:V 3822 1218 qa77 5:=trC 0x2c92472880c30410c2286284245 z36 (by decide +kernel)
lemma z685:V 65295 9475 qa77 7:=trC 0x2c82462872053cc34a38b309 z66 (by decide +kernel)
def tc686:TreeB:=(.bZ 600 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (26112,3,[8704,24576])) (.bZ 80 (.leaf (41120,3,[8224,40960])) (.leaf (13056,3,[8704,12288])))) (.bZ 200 (.bZ 160 (.leaf (12811,3,[11,4097,8706,12288])) (.leaf (7429,4,[5,1028,4101,4353]))) (.bZ 240 (.leaf (61152,5,[8736,8928,17472,57344])) (.leaf (23809,3,[3328,4353,17409,20481]))))) (.bZ 440 (.bZ 360 (.bZ 320 (.leaf (170,3,[10,34])) (.leaf (1542,3,[6,1028]))) (.bZ 400 (.leaf (4095,6,[15,497,546,1092])) (.leaf (1542,3,[6,514])))) (.bZ 520 (.bZ 480 (.leaf (3822,5,[14,224,1092,3276])) (.leaf (48048,5,[176,2992,4368,8736]))) (.bZ 560 (.leaf (3822,5,[14,546,738,1092])) (.leaf (3822,5,[14,224,546,1102])))))) (.bZ 920 (.bZ 760 (.bZ 680 (.bZ 640 (.leaf (65295,7,[15,8706,13059,17412,61440])) (.leaf (3822,5,[14,224,546,2730]))) (.bZ 720 (.leaf (56589,4,[13,4353,17412,53248])) (.leaf (48048,5,[176,4368,39312,45056])))) (.bZ 840 (.bZ 800 (.leaf (48048,6,[176,4368,13104,45056])) (.leaf (65295,6,[15,4353,8706,17412,61440]))) (.bZ 880 (.leaf (48048,5,[176,8736,45056,45328])) (.leaf (48059,7,[11,187,4369,8738,45056]))))) (.bZ 1080 (.bZ 1000 (.bZ 960 (.leaf (56589,4,[4353,17412,53248,53261])) (.leaf (3822,5,[224,546,1092,3808]))) (.bZ 1040 (.leaf (65295,7,[15,4353,8706,26118,61440])) (.leaf (4095,5,[15,546,1092,1525])))) (.bZ 1160 (.bZ 1120 (.leaf (48048,4,[8736,43520,45056])) (.leaf (65295,7,[4353,4367,8706,17412,61440]))) (.bZ 1200 (.leaf (61152,4,[8736,17632,57344])) (.leaf (48048,5,[4368,8736,8880,45056])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc686:treeOK 65535 9683 tc686=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z686:V 65535 9683 qa77 9:=ePX (Q:=9683) (M:=65535) (A:=qa77) (K:=9) (Tz:=9683) (Uz:=55852) (mQ:=qn10) (Gz:=133152) (Iz:=137443) (Lz:=[(48048,6),(3822,6),(65295,8)]) (speedPick (marker5 tc686) oc686) (by decide +kernel) (bc z683 (bc z684 (bc z685 Nz))) (by decide +kernel)
lemma z687:V 46892497600 2298646720 (inpA 2031) 9:=trC 0x74c64a6cb6098d07ce84f78d7441c26431814487c68c7785 z686 (by decide +kernel)
lemma sol2031:root 2031:=killP (Ms:=46892497600) (Ks:=9) (by decide +kernel) z687
lemma z688:V 29444126400 2298581184 (inpA 3055) 9:=trC 0x70c64a6cb6098907ce84f78d6c41c26431814087c6887785 z686 (by decide +kernel)
lemma sol3055:root 3055:=killP (Ms:=29444126400) (Ks:=9) (by decide +kernel) z688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z689:V 63 9 qa16 4:=ePV (Q:=9) (M:=63) (A:=qa16) (K:=4) (Tz:=9) (Uz:=54) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z690:V 1638 66 qa12 4:=trC 0x82286184081245283 z689 (by decide +kernel)
lemma z691:V 119 83 qa12 4:=trC 0x82086004181085 z172 (by decide +kernel)
def tc692:TreeB:=(.bZ 560 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (56589,4,[3328,4353,34824,53248])) (.bZ 80 (.leaf (2286,5,[34,224,2184,2272])) (.leaf (28791,5,[112,4113,8226,8306,28672])))) (.bZ 200 (.bZ 160 (.leaf (102,3,[6,34])) (.leaf (102,3,[68,96]))) (.bZ 240 (.leaf (24672,3,[96,8224,24608])) (.leaf (13059,4,[768,8706,12288]))))) (.bZ 400 (.bZ 320 (.leaf (41130,4,[160,8226,40960])) (.bZ 360 (.leaf (33294,4,[512,514,32776,33282])) (.leaf (28791,5,[32,112,4113,8226,28672])))) (.bZ 480 (.bZ 440 (.leaf (39177,3,[2304,4353,36864])) (.leaf (24678,5,[8226,24576,24672]))) (.bZ 520 (.leaf (65295,6,[3840,4353,8706,34824,61440])) (.leaf (57582,5,[224,8226,8418,32904,57344])))))) (.bZ 840 (.bZ 680 (.bZ 600 (.leaf (30471,4,[1792,4353,8706,29186])) (.bZ 640 (.leaf (2766,5,[514,706,2184,2752])) (.leaf (65295,5,[3341,3840,4353,8706,34824])))) (.bZ 760 (.bZ 720 (.leaf (28791,6,[112,8226,12339,28672])) (.leaf (56589,4,[4353,7425,34824,53248]))) (.bZ 800 (.leaf (4095,6,[546,2184,2296,2553,3840])) (.leaf (4078,6,[224,480,546,2184,3840]))))) (.bZ 960 (.bZ 880 (.leaf (614,5,[512,518,546])) (.bZ 920 (.leaf (30471,5,[1792,4353,8706,30466])) (.leaf (65295,6,[4353,8706,12034,36616,61440])))) (.bZ 1040 (.bZ 1000 (.leaf (57582,6,[224,8226,41130,57344])) (.leaf (61166,7,[224,3808,8738,34952,57344]))) (.bZ 1080 (.leaf (2350,5,[34,288,2304,2344])) (.leaf (61166,6,[224,3276,3584,8738,34952])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc692:treeOK 65535 8667 tc692=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z692:V 65535 8667 qa12 9:=ePX (Q:=8667) (M:=65535) (A:=qa12) (K:=9) (Tz:=8667) (Uz:=56868) (mQ:=qn10) (Gz:=2080) (Iz:=2340) (Lz:=[(1638,5),(119,5)]) (speedPick (marker5 tc692) oc692) (by decide +kernel) (bc z690 (bc z691 Nz)) (by decide +kernel)
lemma z693:V qn42 2164461603 (inpA 3070) 9:=trC 0x10314470b74c64a60988f8d07ce78d4074487c6785 z692 (by decide +kernel)
lemma sol3070:root 3070:=killP (Ms:=qn42) (Ks:=9) (by decide +kernel) z693
lemma z694:V 460663 131155 qa50 6:=trC 0x20c406003109485002188444407 z40 (by decide +kernel)
lemma z695:V 768944 135312 qa50 6:=trC 0x20140a3071042c34cc3c91c640244b348345 z254 (by decide +kernel)
lemma z696:V 768955 135315 qa50 8:=trC 0x20440d40a1072c64cf3cc2031c940544e44b3c8 z260 (by decide +kernel)
lemma z697:V 65535 20691 qa50 8:=trC 0x2013042021032c93cc30a1cb35014f1c5148 z437 (by decide +kernel)
lemma z698:V 3549 1281 qa63 4:=trC 0x1030022011c90c82c72c6284 z46 (by decide +kernel)
lemma z699:V 30583 9475 qa63 6:=trC 0x10c30600318b38500218830a344307 z40 (by decide +kernel)
lemma z700:V 4095 1283 qa63 6:=trC 0x1011c71c414a10208508b2032c92c6 z434 (by decide +kernel)
lemma z701:V 48059 8451 qa63 6:=trC 0x10430a2071c63cc3c91031c534b308 z258 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z702:V 65535 9475 qa63 8:=ePV (Q:=9475) (M:=65535) (A:=qa63) (K:=8) (Tz:=9475) (Uz:=56060) (mQ:=qn35) (Gz:=8521760) (Iz:=8788067) (Lz:=[(3549,5),(30583,7),(4095,7),(48059,7)]) (by decide +kernel) (bc z698 (bc z699 (bc z700 (bc z701 Nz)))) (by decide +kernel)
lemma z703:V 1048335 151555 qa50 8:=trC 0x20540d4092c84d04cc28748f48b24644e44a z702 (by decide +kernel)
def tc704:TreeB:=(.bZ 1000 (.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (53509,4,[5,16388,32768,53248])) (.bZ 80 (.leaf (373,4,[5,32,68,112])) (.leaf (119,4,[7,34,68])))) (.bZ 160 (.leaf (39321,4,[9,34952,36864,37008])) (.bZ 200 (.leaf (28679,4,[7,8194,16388,28674])) (.leaf (1911,5,[7,112,546,1638]))))) (.bZ 360 (.bZ 280 (.leaf (460663,6,[7,112,131623,263236,458752])) (.bZ 320 (.leaf (37121,3,[32768,36864,37120])) (.leaf (460663,6,[7,112,131618,459844])))) (.bZ 400 (.leaf (197427,5,[48,131618,196608,197424])) (.bZ 440 (.leaf (839,5,[7,514,578,582])) (.leaf (460663,5,[7,131618,131698,459844])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (48048,4,[176,8736,34944,45056])) (.bZ 560 (.leaf (460663,6,[7,112,263236,329045,458752])) (.leaf (208896,3,[65536,139264,196608])))) (.bZ 640 (.leaf (3003,5,[11,176,546,2730])) (.bZ 680 (.leaf (37280,4,[32,160,32896,36896])) (.leaf (785,3,[512,528,784]))))) (.bZ 840 (.bZ 760 (.leaf (197427,5,[48,131618,196608,196611])) (.bZ 800 (.leaf (198261,6,[5,112,1092,131616,196613])) (.leaf (49413,4,[16388,32768,32773,49152])))) (.bZ 920 (.bZ 880 (.leaf (631,3,[7,68,551])) (.leaf (577793,3,[4353,53248,540673,573440]))) (.bZ 960 (.leaf (768944,6,[176,45056,559232,629136,720896])) (.leaf (907,5,[11,514,642,650]))))))) (.bZ 1520 (.bZ 1240 (.bZ 1120 (.bZ 1040 (.leaf (309,4,[4,5,37,48])) (.bZ 1080 (.leaf (49413,4,[5,32768,49152,49156])) (.leaf (12560,3,[8208,12288])))) (.bZ 1160 (.leaf (24839,5,[7,8194,24578,24582])) (.bZ 1200 (.leaf (56797,6,[13,17476,34952,53248,53456])) (.leaf (460663,6,[7,112,1911,131618,263236]))))) (.bZ 1360 (.bZ 1280 (.leaf (48059,6,[11,176,8738,34952,45056])) (.bZ 1320 (.leaf (768944,6,[176,45056,48048,139808,559232])) (.leaf (48048,4,[8880,34944,43680,45056])))) (.bZ 1440 (.bZ 1400 (.leaf (460663,5,[112,131618,131623,263236,458759])) (.leaf (53509,3,[5,4353,16388,53248]))) (.bZ 1480 (.leaf (4361,3,[8,9,265])) (.leaf (723899,6,[11,176,65809,131618,720896])))))) (.bZ 1760 (.bZ 1640 (.bZ 1560 (.leaf (443,4,[11,34,136,176,273])) (.bZ 1600 (.leaf (48059,6,[11,8738,8882,34952,45056])) (.leaf (12560,3,[4352,8192,12288])))) (.bZ 1680 (.leaf (48059,6,[11,176,8738,34952,45602])) (.bZ 1720 (.leaf (50177,3,[32768,49152,50176])) (.leaf (656313,6,[9,176,131616,655496]))))) (.bZ 1880 (.bZ 1800 (.leaf (923,5,[11,136,650,658])) (.bZ 1840 (.leaf (170,3,[10,34])) (.leaf (196656,3,[48,131104])))) (.bZ 1960 (.bZ 1920 (.leaf (24582,3,[6,8194])) (.leaf (37024,3,[32,160,32896]))) (.bZ 2000 (.leaf (460663,5,[7,131618,131698,263236,458759])) (.leaf (48059,6,[11,8882,34952,45056,45602]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc704:treeOK qn0 151763 tc704=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z704:V qn0 151763 qa50 10:=ePX (Q:=151763) (M:=qn0) (A:=qa50) (K:=10) (Tz:=151763) (Uz:=896812) (mQ:=qn13) (Gz:=545392672) (Iz:=562436323) (Lz:=[(460663,7),(768944,7),(768955,9),(65535,9),(1048335,9)]) (speedPick (marker5 tc704) oc704) (by decide +kernel) (bc z694 (bc z695 (bc z696 (bc z697 (bc z703 Nz))))) (by decide +kernel)
lemma z705:V 29451204288 2298581184 (inpA 4023) 10:=trC 0x48979118160d60558c89428471078854b8532436cf70788a7d278264e646 z704 (by decide +kernel)
lemma sol4023:root 4023:=killP (Ms:=29451204288) (Ks:=10) (by decide +kernel) z705
lemma z706:V 19008 16448 qa64 3:=trC 0x2421813842c3 z12 (by decide +kernel)
lemma z707:V 24871648 2261088 qa64 6:=trC 0x24c1c61c318960b5855025484ca4443c1407 z40 (by decide +kernel)
lemma z708:V 744128 151616 qa64 6:=trC 0x2431c11824c94474083863042c5 z14 (by decide +kernel)
lemma z709:V 2730 2090 qa36 4:=trC 0x1c22c62c12451c3 z172 (by decide +kernel)
lemma z710:V 2992 2352 qa36 4:=trC 0x1c21042c1245203 z172 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z711:V 65535 11579 qa36 8:=ePV (Q:=11579) (M:=65535) (A:=qa36) (K:=8) (Tz:=11579) (Uz:=53956) (mQ:=qn6) (Gz:=2080) (Iz:=2275) (Lz:=[(2730,5),(2992,5)]) (by decide +kernel) (bc z709 (bc z710 Nz)) (by decide +kernel)
lemma z712:V 28340091 2122867 qa64 8:=trC 0x2482071452066105cf50d54e2042035cc54b5495ca z711 (by decide +kernel)
def tc713:TreeB:=(.bZ 1080 (.bZ 520 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (196800,3,[65600,196608])) (.bZ 80 (.leaf (3244128,4,[98304,2162752,3145728])) (.leaf (18892800,3,[18432,2099200])))) (.bZ 160 (.leaf (608320,3,[18432,67648,608256])) (.bZ 200 (.leaf (27226,6,[2114,8200,26624,26650,26650])) (.leaf (10560,3,[2112,10240]))))) (.bZ 360 (.bZ 280 (.leaf (19943008,6,[19456,2099264,3148896,19922944])) (.bZ 320 (.leaf (24871648,6,[753664,1081376,2162752,4325504,24182848])) (.leaf (1737400,6,[24,131200,688136,1048576,1081376])))) (.bZ 440 (.bZ 400 (.leaf (20678752,6,[133120,755712,1081376,2164800,19922944])) (.leaf (19943008,6,[19456,1049632,2099264,19942400]))) (.bZ 480 (.leaf (24871648,6,[753664,1081376,4325504,22708896,24117248])) (.leaf (26650,4,qa89)))))) (.bZ 800 (.bZ 640 (.bZ 560 (.leaf (6276,3,[2052,6144])) (.bZ 600 (.leaf (744128,6,[22528,67648,135296,676480,720896])) (.leaf (3146296,4,[8,1048608,2097176,3145728])))) (.bZ 720 (.bZ 680 (.leaf (24871648,6,[753664,1081376,2162752,24248448])) (.leaf (27482,6,[26,2114,10570,26624]))) (.bZ 760 (.leaf (754400,5,[65600,131200,721600,753664])) (.leaf (744128,5,[704,22528,67648,135296]))))) (.bZ 920 (.bZ 840 (.leaf (19280,5,[2112,18432,18688,18704])) (.bZ 880 (.leaf (551488,5,[26624,532480,534592])) (.leaf (19033,5,[25,2112,18433,18441])))) (.bZ 1000 (.bZ 960 (.leaf (196800,3,[131200,196608])) (.leaf (27482,5,[2114,2138,10570,26624]))) (.bZ 1040 (.leaf (19168,5,[2112,18432,18560,18592])) (.leaf (84544,5,[65536,66112,67648]))))))) (.bZ 1640 (.bZ 1360 (.bZ 1200 (.bZ 1120 (.leaf (20676800,6,[131200,1081344,1802240,2162752,19922944])) (.bZ 1160 (.leaf (772800,6,[51200,67648,149632,753664])) (.leaf (30409661,5,[29,5243045,9437481,30408704])))) (.bZ 1280 (.bZ 1240 (.leaf (20676640,6,[131072,753664,1081376,2162688,20676608])) (.leaf (744128,4,[704,67648,153728]))) (.bZ 1320 (.leaf (24871648,6,[753664,1081376,2162752,24314048])) (.leaf (1014750,5,[30,67584,67650,161792,270600]))))) (.bZ 1480 (.bZ 1400 (.leaf (131224,3,[24,131080])) (.bZ 1440 (.leaf (31359933,6,[29,820025,950272,1081377,8651016])) (.leaf (24895200,7,[777216,1082400,2164800,4349056,24117248])))) (.bZ 1560 (.bZ 1520 (.leaf (879450,6,[26624,67650,860424,860442])) (.leaf (31359933,6,[29,1081377,4325508,10387753,30408704]))) (.bZ 1600 (.leaf (24893152,6,[753664,1102880,2162752,4329600,24117248])) (.leaf (24895200,7,[777216,1104928,2164800,4329600,24117248])))))) (.bZ 1920 (.bZ 1760 (.bZ 1680 (.leaf (18893344,5,[18432,2099200,18876416,18876448])) (.bZ 1720 (.leaf (739520,5,[67648,84032,149632,720896])) (.leaf (744128,5,[22528,67648,590400,720896])))) (.bZ 1840 (.bZ 1800 (.leaf (625216,4,[67648,590400,624640])) (.leaf (19943027,6,[19456,1049633,2099283,19922944]))) (.bZ 1880 (.leaf (20644064,6,[720896,1048608,1179808,2162752,19922944])) (.leaf (31359933,6,[29,1081377,4325508,22020789,30408704]))))) (.bZ 2040 (.bZ 1960 (.leaf (862528,3,[10240,67648,862464])) (.bZ 2000 (.leaf (24895200,7,[23552,753664,2164800,24252544,24286368])) (.leaf (32767,6,[31,2114,31909,32041])))) (.bZ 2120 (.bZ 2080 (.leaf (1712280,5,[24,8200,1048576,1187968,1712128])) (.leaf (913275,6,[27,60449,67650,270600,912417]))) (.bZ 2160 (.leaf (23812800,6,[22528,608832,720896,2164800])) (.leaf (947100,4,[28700,135300,270600,946176]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc713:treeOK 33554431 2290807 tc713=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z713:V 33554431 2290807 qa64 11:=ePX (Q:=2290807) (M:=33554431) (A:=qa64) (K:=11) (Tz:=2290807) (Uz:=31263624) (mQ:=qn64) (Gz:=8521760) (Iz:=9062695) (Lz:=[(19008,4),(24871648,7),(744128,7),(28340091,9)]) (speedPick (marker5 tc713) oc713) (by decide +kernel) (bc z706 (bc z707 (bc z708 (bc z712 Nz)))) (by decide +kernel)
lemma z714:V 64340868859 2298712299 (inpA 2045) 11:=trC 0x2ca2892c81862c78d98988577957d67547136d28d06512c52c42c36cf64e8cd8cb64c z713 (by decide +kernel)
lemma sol2045:root 2045:=killP (Ms:=64340868859) (Ks:=11) (by decide +kernel) z714
lemma z715:V 489328 132624 qa5 6:=trC 0x34114a44714438344c48928630210b408485 z254 (by decide +kernel)
lemma z716:V 768944 133648 qa5 6:=trC 0x34114a4471443c31cc4c91c630210b4084c5 z254 (by decide +kernel)
lemma z717:V 487543 131091 qa5 6:=trC 0x34414a44704138644c48930530b408 z258 (by decide +kernel)
lemma z718:V 489335 132627 qa5 8:=trC 0x34414d44a04144738644f48c28944544e40b408 z260 (by decide +kernel)
lemma z719:V 1048335 134667 qa5 8:=trC 0x34344f24b04730240e20a00644449020c4084814cd445 z231 (by decide +kernel)
def tc720:TreeB:=(.bZ 1080 (.bZ 520 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (663566,4,[4,14,524296,655360])) (.bZ 80 (.leaf (816,3,[272,768])) (.leaf (196656,3,[32,48,65552])))) (.bZ 160 (.leaf (768944,6,[2816,69904,559280,720896])) (.bZ 200 (.leaf (917518,3,[14,262148,524296])) (.leaf (1799,4,[7,257,1028,1793]))))) (.bZ 360 (.bZ 280 (.leaf (666368,4,[256,2816,526336,655360])) (.bZ 320 (.leaf (196656,3,[65552,196608])) (.leaf (139270,3,[4,6,8198])))) (.bZ 440 (.bZ 400 (.leaf (209712,5,[48,768,13104,69904])) (.leaf (657664,3,[256,2304,526336]))) (.bZ 480 (.leaf (1799,4,[257,1028,1792])) (.leaf (663564,4,[4,12,524300,655360])))))) (.bZ 800 (.bZ 640 (.bZ 560 (.leaf (665856,4,[256,2304,526336,655616])) (.bZ 600 (.leaf (768944,6,[176,2816,69904,560000,720896])) (.leaf (9479,5,[7,257,1280,1281,1285])))) (.bZ 720 (.bZ 680 (.leaf (766128,5,[176,557184,696480,720896])) (.leaf (458768,3,[65552,262160]))) (.bZ 760 (.leaf (768944,5,[69904,72464,559280,720896])) (.leaf (208951,6,[4,7,52,69649,196608]))))) (.bZ 920 (.bZ 840 (.leaf (663564,4,[4,12,524296,655364])) (.bZ 880 (.leaf (419334,4,[6,279556,393216,394752])) (.leaf (489328,6,[1792,69904,279664,458752])))) (.bZ 1000 (.bZ 960 (.leaf (489223,6,[7,1792,69889,279556,458752])) (.leaf (720912,3,[65552,524304]))) (.bZ 1040 (.leaf (209715,6,[48,768,69905,196608,196611])) (.leaf (665856,4,[256,2304,526592,655360]))))))) (.bZ 1640 (.bZ 1360 (.bZ 1200 (.bZ 1120 (.leaf (39325,6,[4,13,144,2304,4369])) (.bZ 1160 (.leaf (70145,3,[65536,65537,69633])) (.leaf (768944,6,[176,2816,69904,559232,723712])))) (.bZ 1280 (.bZ 1240 (.leaf (768944,6,[2816,69904,560048,720896])) (.leaf (698880,3,[559104,655360,696320]))) (.bZ 1320 (.leaf (978446,6,[14,279556,559112,917504,921088])) (.leaf (489328,6,[112,1792,69904,280384,458752]))))) (.bZ 1480 (.bZ 1400 (.leaf (205312,3,[8704,65536,66048])) (.bZ 1440 (.leaf (401410,3,[262144,393216,401408])) (.leaf (1285,3,[257,1280])))) (.bZ 1560 (.bZ 1520 (.leaf (13107,5,[48,768,4369,13104])) (.leaf (5895,4,[7,1028,1792,4353]))) (.bZ 1600 (.leaf (26370,4,[256,1792,17410,17664])) (.leaf (30486,6,[6,1792,4368,17428])))))) (.bZ 1920 (.bZ 1760 (.bZ 1680 (.leaf (489223,6,[7,69889,71425,279556,458752])) (.bZ 1720 (.leaf (1044735,7,[15,69649,278596,557304,983040])) (.leaf (1285,3,[5,257])))) (.bZ 1840 (.bZ 1800 (.leaf (30583,7,[7,112,1792,4369,21845])) (.leaf (13831,5,[7,1028,5125,5633]))) (.bZ 1880 (.leaf (209712,5,[48,69904,196608,208944])) (.leaf (30583,6,[7,112,4369,17476,28791]))))) (.bZ 2040 (.bZ 1960 (.leaf (22326,6,[6,54,1792,4368,17412])) (.bZ 2000 (.leaf (2448,3,[272,2304])) (.leaf (13107,5,[48,51,768,4369])))) (.bZ 2120 (.bZ 2080 (.leaf (209201,6,[48,256,257,69905,196608])) (.leaf (489223,6,[7,1792,26118,69889,279556]))) (.bZ 2160 (.leaf (959500,5,[12,263172,558088,917504,918528])) (.leaf (487543,6,[7,69649,208899,458752]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc720:treeOK qn0 134683 tc720=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z720:V qn0 134683 qa5 10:=ePX (Q:=134683) (M:=qn0) (A:=qa5) (K:=10) (Tz:=134683) (Uz:=913892) (mQ:=qn13) (Gz:=545392672) (Iz:=562444515) (Lz:=[(489328,7),(768944,7),(487543,7),(489335,9),(1048335,9)]) (speedPick (marker5 tc720) oc720) (by decide +kernel) (bc z715 (bc z716 (bc z717 (bc z718 (bc z719 Nz))))) (by decide +kernel)
lemma z721:V 988524218 134447274 (inpA 3575) 10:=trC 0x54e2466d20c23ca58f28771310340b5d02c87545c46cc74d6c56515c1549 z720 (by decide +kernel)
lemma sol3575:root 3575:=killP (Ms:=988524218) (Ks:=10) (by decide +kernel) z721
lemma z722:V 777975 152823 qa78 7:=trC 0x8744830644504b40c40a08944f4d044e40d0034c4401 z219 (by decide +kernel)
lemma z723:V 506895 144391 qa78 7:=trC 0x810c344948b40a3cc3053473c6488 z425 (by decide +kernel)
lemma z724:V 1013790 159766 qa78 7:=trC 0x810c310444948b40a4cc3053474c6388 z425 (by decide +kernel)
def tc725:TreeB:=(.bZ 1400 (.bZ 680 (.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (721552,4,[66176,524816,720896])) (.leaf (688688,4,[33312,524816,688128]))) (.bZ 120 (.leaf (655888,3,[512,528,524816])) (.leaf (942088,4,[270344,548864,917504])))) (.bZ 240 (.bZ 200 (.leaf (10250,3,[2050,10240,10248])) (.leaf (23232,4,[2112,16896,22528]))) (.bZ 280 (.leaf (10250,3,[8200,10240])) (.leaf (720912,3,[65536,196608,720896]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (270348,3,[262144,270336,270344])) (.leaf (434185,4,[40961,270344,425984]))) (.bZ 440 (.leaf (739330,4,[18432,67586,542720,720896])) (.leaf (540,3,[512,528,536])))) (.bZ 560 (.bZ 520 (.leaf (688821,5,[672,693,32801,524816])) (.leaf (11275,4,[2050,8200,11264]))) (.bZ 600 (.leaf (30744,3,[2048,8200,30720])) (.bZ 640 (.leaf (33328,3,[544,32768,32800])) (.leaf (19026,4,[576,2114,18432]))))))) (.bZ 1040 (.bZ 840 (.bZ 760 (.bZ 720 (.leaf (163849,3,[32769,32777,163840])) (.leaf (524944,3,[524288,524304,524816]))) (.bZ 800 (.leaf (236544,3,[7168,33792,67584])) (.leaf (235522,4,[6144,38912,67586,229376])))) (.bZ 920 (.bZ 880 (.leaf (10254,5,[2050,10240,10250])) (.leaf (18960,3,[2048,18432,18944]))) (.bZ 960 (.leaf (434189,5,[32769,270344,425984,434176])) (.bZ 1000 (.leaf (739330,4,[67586,196610,542720,720896])) (.leaf (9112,4,[896,8456,8720,9088])))))) (.bZ 1200 (.bZ 1120 (.bZ 1080 (.leaf (950297,5,[32769,524304,786456,950272])) (.leaf (14350,4,[14,2050,8200]))) (.bZ 1160 (.leaf (721490,5,[576,524816,655888,720896])) (.leaf (11278,4,[2050,3072,8200,11264])))) (.bZ 1280 (.bZ 1240 (.leaf (688153,4,[32777,524304,524312,688128])) (.leaf (688784,4,[656,33408,524816,688128]))) (.bZ 1320 (.leaf (688821,5,[672,32801,164005,688128])) (.bZ 1360 (.leaf (721552,4,[66176,524816,655376,720896])) (.leaf (506895,6,[15360,67586,113667,270344,491520])))))))) (.bZ 2120 (.bZ 1760 (.bZ 1560 (.bZ 1480 (.bZ 1440 (.leaf (918160,4,[262784,524816,917504])) (.leaf (166912,3,[2048,3072,35840]))) (.bZ 1520 (.leaf (950297,5,[32769,294921,524304,950272])) (.leaf (10249,3,[2048,10240,10248])))) (.bZ 1640 (.bZ 1600 (.leaf (14350,4,[2050,8200,14336,14338])) (.leaf (688821,4,[32801,164517,524816,688128]))) (.bZ 1680 (.leaf (688688,4,[32800,33312,524816,688128])) (.bZ 1720 (.leaf (473102,6,[14336,14350,67586,270344])) (.leaf (9088,3,[8448,8704])))))) (.bZ 1920 (.bZ 1840 (.bZ 1800 (.leaf (33328,3,[32768,32800,33312])) (.leaf (688688,4,[544,32800,524816,688128]))) (.bZ 1880 (.leaf (1013786,7,[30720,270344,337930,540688,983040])) (.leaf (15369,3,[2048,8200,15360])))) (.bZ 2000 (.bZ 1960 (.leaf (1013790,6,[30720,67586,270344,817176,983040])) (.leaf (1013790,5,[30720,67586,458766,817176,983040]))) (.bZ 2040 (.leaf (688784,4,[524816,655376,688128])) (.bZ 2080 (.leaf (744146,7,[22528,23232,67650,541200,720896])) (.leaf (425985,3,[262144,393216,425984]))))))) (.bZ 2480 (.bZ 2280 (.bZ 2200 (.bZ 2160 (.leaf (14784,3,[2048,8448,14336])) (.leaf (31710,6,[960,2114,8456,25368,30720]))) (.bZ 2240 (.leaf (925696,3,[270336,532480])) (.leaf (469002,5,[10240,67586,272392,458752,460802])))) (.bZ 2360 (.bZ 2320 (.leaf (688784,4,[33408,163968,688128])) (.leaf (1013790,5,[67586,196614,555024,983040]))) (.bZ 2400 (.leaf (1013790,6,[67586,270344,458766,555024,983040])) (.bZ 2440 (.leaf (469002,5,[2048,10240,67586,270344,458752])) (.leaf (925720,4,[24,270344,532496,917504])))))) (.bZ 2640 (.bZ 2560 (.bZ 2520 (.leaf (31710,6,[2114,8456,9160,16912,30720])) (.leaf (697144,6,[800,8456,41256,533008,688128]))) (.bZ 2600 (.leaf (506895,6,[15360,48129,67586,277512,491520])) (.leaf (19026,4,[576,16912,18432])))) (.bZ 2720 (.bZ 2680 (.leaf (473098,5,[67586,79874,270344,276488,458752])) (.leaf (10264,3,[2048,10240,10248]))) (.bZ 2760 (.leaf (975400,6,[544,270344,549376,582176,950272])) (.bZ 2800 (.leaf (10720,4,[2112,8448,10272])) (.leaf (688689,5,[544,524816,655888,688128])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc725:treeOK qn0 161015 tc725=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z725:V qn0 161015 qa78 10:=ePX (Q:=161015) (M:=qn0) (A:=qa78) (K:=10) (Tz:=161015) (Uz:=887560) (mQ:=qn13) (Gz:=133152) (Iz:=141474) (Lz:=[(777975,8),(506895,8),(1013790,8)]) (speedPick (marker5 tc725) oc725) (by decide +kernel) (bc z722 (bc z723 (bc z724 Nz))) (by decide +kernel)
lemma z726:V 14646775 1266151 (inpA 3838) 10:=trC 0x1041455125935d45d15902082892ca28728638d5ce50f5cc50b z725 (by decide +kernel)
lemma sol3838:root 3838:=killP (Ms:=14646775) (Ks:=10) (by decide +kernel) z726
abbrev us2039:List Nat:=[qn31, qn32, qn17, qn33, qn34,4330417819713,4331508605058, qn21, qn22, qn23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z727:V 255 67 qa65 6:=ePV (Q:=67) (M:=255) (A:=qa65) (K:=6) (Tz:=67) (Uz:=188) (mQ:=32767) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z728:V 687203944640 549755814080 us2039 6:=trC 0x5c89c74854c62c49439c15c2 z727 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z729:V 15 9 [3,15,10] 3:=ePV (Q:=9) (M:=15) (A:=[3,15,10]) (K:=3) (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z730:V 45 33 [7,45,54] 3:=trC 0x144143142 z729 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z731:V 63 35 [7,45,54] 4:=ePV (Q:=35) (M:=63) (A:=[7,45,54]) (K:=4) (Tz:=35) (Uz:=28) (mQ:=511) (Gz:=32) (Iz:=32) (Lz:=[(45,4)]) (by decide +kernel) (bc z730 Nz) (by decide +kernel)
lemma z732:V 1799 1027 qa6 4:=trC 0x286204245 z731 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z733:V 4095 1147 qa6 7:=ePV (Q:=1147) (M:=4095) (A:=qa6) (K:=7) (Tz:=1147) (Uz:=2948) (mQ:=qn3) (Gz:=32) (Iz:=34) (Lz:=[(1799,5)]) (by decide +kernel) (bc z732 Nz) (by decide +kernel)
lemma z734:V 755923421411 687194767587 us2039 7:=trC 0x5cc9cb4894ca5c89479455c65c4903 z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z735:V 255 3 qa65 4:=ePV (Q:=3) (M:=255) (A:=qa65) (K:=4) (Tz:=3) (Uz:=252) (mQ:=4095) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z736:V 3855 3 qa6 4:=trC 0x2872c8205246 z735 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z737:V 4095 211 qa6 7:=ePV (Q:=211) (M:=4095) (A:=qa6) (K:=7) (Tz:=211) (Uz:=3884) (mQ:=qn3) (Gz:=32) (Iz:=34) (Lz:=[(3855,5)]) (by decide +kernel) (bc z736 Nz) (by decide +kernel)
lemma z738:V 962081994944 274878042304 us2039 7:=trC 0x9cb5cc4ca4899874483463059435c4442981 z737 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z739:V 4095 215 qa6 5:=ePV (Q:=215) (M:=4095) (A:=qa6) (K:=5) (Tz:=215) (Uz:=3880) (mQ:=qn1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z740:V 65520 3440 qa44 5:=trC 0x3cc38b34a3093c83873463053c4383342301 z739 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z741:V 255 123 [15,240,85,102] 5:=ePV (Q:=123) (M:=255) (A:=[15,240,85,102]) (K:=5) (Tz:=123) (Uz:=132) (mQ:=4095) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z742:V 255 123 qa44 5:=trC 0x0 z741 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z743:V 4095 219 qa6 6:=ePV (Q:=219) (M:=4095) (A:=qa6) (K:=6) (Tz:=219) (Uz:=3876) (mQ:=qn1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z744:V 65295 3339 qa44 6:=trC 0x38b3cc34a3093873c8346305 z743 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z745:V 65535 3451 qa44 8:=ePV (Q:=3451) (M:=65535) (A:=qa44) (K:=8) (Tz:=3451) (Uz:=62084) (mQ:=qn6) (Gz:=133152) (Iz:=137378) (Lz:=[(65520,6),(255,6),(65295,7)]) (by decide +kernel) (bc z740 (bc z742 (bc z744 Nz))) (by decide +kernel)
lemma z746:V 1030801471715 412316995811 us2039 8:=trC 0x9cf90394798b5d01442c844c4ce4464ca48d945489 z745 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z747:V 63 33 [7,45,54] 4:=ePV (Q:=33) (M:=63) (A:=[7,45,54]) (K:=4) (Tz:=33) (Uz:=30) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z748:V 1904 1040 qa6 4:=trC 0x286245204183282241 z747 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z749:V 4095 1175 qa6 7:=ePV (Q:=1175) (M:=4095) (A:=qa6) (K:=7) (Tz:=1175) (Uz:=2920) (mQ:=qn1) (Gz:=32) (Iz:=34) (Lz:=[(1904,5)]) (by decide +kernel) (bc z748 Nz) (by decide +kernel)
lemma z750:V 962081994944 687194902720 us2039 7:=trC 0x5cc9cb4ca4894489873463055c4943442981 z749 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z751:V 4095 147 qa6 6:=ePV (Q:=147) (M:=4095) (A:=qa6) (K:=6) (Tz:=147) (Uz:=3948) (mQ:=qn8) (Gz:=32) (Iz:=33) (Lz:=[(3855,5)]) (by decide +kernel) (bc z736 Nz) (by decide +kernel)
lemma z752:V 4095 147 qa0 6:=trC 0x0 z751 (by decide +kernel)
lemma z753:V 255 3 qa23 4:=trC 0x0 z735 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z754:V 4095 1283 qa23 6:=ePV (Q:=1283) (M:=4095) (A:=qa23) (K:=6) (Tz:=1283) (Uz:=2812) (mQ:=qn8) (Gz:=32) (Iz:=33) (Lz:=[(255,5)]) (by decide +kernel) (bc z753 Nz) (by decide +kernel)
lemma z755:V 65295 20483 qa0 6:=trC 0x2c82872462053cc38b34a309 z754 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z756:V 65535 20627 qa0 8:=ePV (Q:=20627) (M:=65535) (A:=qa0) (K:=8) (Tz:=20627) (Uz:=44908) (mQ:=qn14) (Gz:=2080) (Iz:=2145) (Lz:=[(4095,7),(65295,7)]) (by decide +kernel) (bc z752 (bc z755 Nz)) (by decide +kernel)
lemma z757:V 2062180825280 1099528540352 us2039 8:=trC 0x9cb943987a0f5cc5c44487504ca44234664e48998130560d z756 (by decide +kernel)
lemma z758:V 27 10 [56,18,27] 3:=trC 0x44003102101 z729 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z759:V 63 10 [56,18,27] 4:=ePV (Q:=10) (M:=63) (A:=[56,18,27]) (K:=4) (Tz:=10) (Uz:=53) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(27,4)]) (by decide +kernel) (bc z758 Nz) (by decide +kernel)
lemma z760:V 504 80 qa39 4:=trC 0x1431020c12061c5184 z759 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z761:V 511 86 qa39 7:=ePV (Q:=86) (M:=511) (A:=qa39) (K:=7) (Tz:=86) (Uz:=425) (mQ:=qn0) (Gz:=32) (Iz:=34) (Lz:=[(504,5)]) (by decide +kernel) (bc z760 Nz) (by decide +kernel)
lemma z762:V 3060173250560 826781335552 us2039 7:=trC 0x5c68c94439c5a489824c47c7341 z761 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z763:V 511 68 qa39 5:=ePV (Q:=68) (M:=511) (A:=qa39) (K:=5) (Tz:=68) (Uz:=443) (mQ:=16383) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z764:V 61152 8320 qa0 5:=trC 0x2853881822c63c93832443472c1 z763 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z765:V 4095 515 qa23 6:=ePV (Q:=515) (M:=4095) (A:=qa23) (K:=6) (Tz:=515) (Uz:=3580) (mQ:=134217727) (Gz:=32) (Iz:=33) (Lz:=[(255,5)]) (by decide +kernel) (bc z753 Nz) (by decide +kernel)
lemma z766:V 65295 8195 qa0 6:=trC 0x2872c820524638b3cc30934a z765 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z767:V 65535 8339 qa0 8:=ePV (Q:=8339) (M:=65535) (A:=qa0) (K:=8) (Tz:=8339) (Uz:=57196) (mQ:=qn35) (Gz:=133152) (Iz:=137314) (Lz:=[(61152,6),(4095,7),(65295,7)]) (by decide +kernel) (bc z764 (bc z752 (bc z766 Nz))) (by decide +kernel)
lemma z768:V 3198686214336 2147619008 us2039 8:=trC 0x9cba4f9439875cc8d05c444848978d9817854ca7ce4427c6 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z769:V 511 11 [7,56,365,438] 4:=ePV (Q:=11) (M:=511) (A:=[7,56,365,438]) (K:=4) (Tz:=11) (Uz:=500) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z770:V 511 11 qa79 4:=trC 0x0 z769 (by decide +kernel)
lemma z771:V 4039 1027 qa79 4:=trC 0x1882c6245284002 z769 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z772:V 511 129 [7,448,365,438] 4:=ePV (Q:=129) (M:=511) (A:=[7,448,365,438]) (K:=4) (Tz:=129) (Uz:=382) (mQ:=16383) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z773:V 4088 1032 qa79 4:=trC 0x2061c51842031c21812c9288247 z772 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z774:V 4095 1035 qa79 6:=ePV (Q:=1035) (M:=4095) (A:=qa79) (K:=6) (Tz:=1035) (Uz:=3060) (mQ:=qn8) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(4039,5),(4088,5)]) (by decide +kernel) (bc z770 (bc z771 (bc z773 Nz))) (by decide +kernel)
lemma z775:V 489223 131331 qa11 6:=trC 0x38948c28630740a38434844b405 z774 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z776:V 4095 123 qa6 5:=ePV (Q:=123) (M:=4095) (A:=qa6) (K:=5) (Tz:=123) (Uz:=3972) (mQ:=qn1) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z777:V 61695 123 qa44 5:=trC 0x38b3cc30934a z776 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z778:V 65535 2427 qa44 7:=ePV (Q:=2427) (M:=65535) (A:=qa44) (K:=7) (Tz:=2427) (Uz:=63108) (mQ:=qn10) (Gz:=32) (Iz:=33) (Lz:=[(61695,6)]) (by decide +kernel) (bc z777 Nz) (by decide +kernel)
lemma z779:V 65535 2427 qa11 7:=trC 0x0 z778 (by decide +kernel)
lemma z780:V 4095 123 qa0 5:=trC 0x0 z776 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z781:V 65535 8315 qa0 7:=ePV (Q:=8315) (M:=65535) (A:=qa0) (K:=7) (Tz:=8315) (Uz:=57220) (mQ:=qn6) (Gz:=32) (Iz:=33) (Lz:=[(4095,6)]) (by decide +kernel) (bc z780 Nz) (by decide +kernel)
lemma z782:V 1044735 131195 qa11 7:=trC 0x38b48f3cc4d030940d34a44e z781 (by decide +kernel)
lemma z783:V 3822 520 qa23 5:=trC 0x1852880822862c90c3284247281 z763 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z784:V 4095 521 qa23 5:=ePV (Q:=521) (M:=4095) (A:=qa23) (K:=5) (Tz:=521) (Uz:=3574) (mQ:=134217727) (Gz:=32) (Iz:=31) (Lz:=[(3822,6)]) (by decide +kernel) (bc z783 Nz) (by decide +kernel)
lemma z785:V 65520 8336 qa0 5:=trC 0x2872c820524638b3cc30934a3833c4301342 z784 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z786:V 65535 8343 qa0 7:=ePV (Q:=8343) (M:=65535) (A:=qa0) (K:=7) (Tz:=8343) (Uz:=57192) (mQ:=qn14) (Gz:=32) (Iz:=33) (Lz:=[(65520,6)]) (by decide +kernel) (bc z785 Nz) (by decide +kernel)
lemma z787:V 1048560 133488 qa11 7:=trC 0x38b48f4874833cc4d04c84c430940d40540134a44e446442 z786 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z788:V qn0 133499 qa11 9:=ePV (Q:=133499) (M:=qn0) (A:=qa11) (K:=9) (Tz:=133499) (Uz:=915076) (mQ:=qn12) (Gz:=8521760) (Iz:=8788066) (Lz:=[(489223,7),(65535,8),(1044735,8),(1048560,8)]) (by decide +kernel) (bc z775 (bc z779 (bc z782 (bc z787 Nz)))) (by decide +kernel)
lemma z789:V qn60 139586572515 us2039 9:=trC 0x9cfa5398b9039475d08d444c144448a4d791a499458ce7d28ca7c6 z788 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z790:V 511 70 qa39 5:=ePV (Q:=70) (M:=511) (A:=qa39) (K:=5) (Tz:=70) (Uz:=441) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z791:V 61152 8384 qa0 5:=trC 0x2853881822c63c93832443472c1 z790 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z792:V 65535 8407 qa0 8:=ePV (Q:=8407) (M:=65535) (A:=qa0) (K:=8) (Tz:=8407) (Uz:=57128) (mQ:=qn6) (Gz:=32) (Iz:=34) (Lz:=[(61152,6)]) (by decide +kernel) (bc z791 Nz) (by decide +kernel)
lemma z793:V 3198686214336 414464479424 us2039 8:=trC 0x5cc8d05c44489cba4f94398748978d9817854ca7ce4427c6 z792 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z794:V 4095 1573 [7,56,3584,1170,1755] 6:=ePV (Q:=1573) (M:=4095) (A:=[7,56,3584,1170,1755]) (K:=6) (Tz:=1573) (Uz:=2522) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z795:V 978446 395274 qa11 6:=trC 0x38828508248b3c92c60c34cc34724424144a z794 (by decide +kernel)
lemma z796:V 768944 133424 qa11 6:=trC 0x3c94cc1c34c630740a1013c434844b4c2405 z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z797:V 65535 24699 qa0 7:=ePV (Q:=24699) (M:=65535) (A:=qa0) (K:=7) (Tz:=24699) (Uz:=40836) (mQ:=qn10) (Gz:=32) (Iz:=33) (Lz:=[(4095,6)]) (by decide +kernel) (bc z780 Nz) (by decide +kernel)
lemma z798:V 1044735 393339 qa11 7:=trC 0x3cc4d038b48f30940d34a44e z797 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z799:V qn0 395643 qa11 9:=ePV (Q:=395643) (M:=qn0) (A:=qa11) (K:=9) (Tz:=395643) (Uz:=652932) (mQ:=qn63) (Gz:=8521760) (Iz:=8788130) (Lz:=[(978446,7),(768944,7),(65535,8),(1044735,8)]) (by decide +kernel) (bc z795 (bc z796 (bc z779 (bc z798 Nz)))) (by decide +kernel)
lemma z800:V qn60 2338609828067 us2039 9:=trC 0x9cf98b903a539475d044c1448d44488ce8ca7d27c6a4da49791945 z799 (by decide +kernel)
lemma z801:V 879450 24658 qa24 6:=trC 0x4cc24610338948b3850c234840a1841814c7 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z802:V 255 71 qa65 3:=ePV (Q:=71) (M:=255) (A:=qa65) (K:=3) (Tz:=71) (Uz:=184) (mQ:=65535) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z803:V 24288 4320 qa66 3:=trC 0x3883072852c62443832c1302 z802 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z804:V 32767 4343 qa66 6:=ePV (Q:=4343) (M:=32767) (A:=qa66) (K:=6) (Tz:=4343) (Uz:=28424) (mQ:=72057594037927935) (Gz:=32) (Iz:=34) (Lz:=[(24288,4)]) (by decide +kernel) (bc z803 Nz) (by decide +kernel)
lemma z805:V 1016831 131319 qa24 6:=trC 0x4cf44d48e3cb40c z804 (by decide +kernel)
lemma z806:V 3855 1031 qa6 3:=trC 0x2c8287205246 z802 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z807:V 4095 1239 qa6 6:=ePV (Q:=1239) (M:=4095) (A:=qa6) (K:=6) (Tz:=1239) (Uz:=2856) (mQ:=qn3) (Gz:=32) (Iz:=34) (Lz:=[(3855,4)]) (by decide +kernel) (bc z806 Nz) (by decide +kernel)
lemma z808:V 777952 152800 qa24 6:=trC 0x4cc44b40a3c93883074c64454043833024c1 z807 (by decide +kernel)
def tc809:TreeB:=(.bZ 280 (.bZ 120 (.bZ 40 (.leaf (229984,3,[608,32768,163872,196672])) (.bZ 80 (.leaf (550936,4,[24,2048,8200,26624])) (.leaf (608850,5,[576,594,18432,67650,84034])))) (.bZ 200 (.bZ 160 (.leaf (229984,4,[608,33312,163872])) (.leaf (534554,5,[26,2050,10240,10242,10250]))) (.bZ 240 (.leaf (19008,3,[2112,18432])) (.leaf (26650,4,qa89))))) (.bZ 440 (.bZ 360 (.bZ 320 (.leaf (614424,4,[24,8200,73736,90112])) (.leaf (540696,3,[8,24,524312]))) (.bZ 400 (.leaf (543312,4,[592,2112,2624,18432])) (.leaf (19008,3,[576,2112])))) (.bZ 520 (.bZ 480 (.leaf (777952,6,[23552,24288,169120,202944])) (.leaf (33337,4,[25,544,32801,32809]))) (.bZ 560 (.leaf (777975,7,[736,759,23552,169125,202950])) (.leaf (1047583,6,[31,31744,168965,202758,270344]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc809:treeOK qn0 161015 tc809=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z809:V qn0 161015 qa24 9:=ePX (Q:=161015) (M:=qn0) (A:=qa24) (K:=9) (Tz:=161015) (Uz:=887560) (mQ:=qn13) (Gz:=133152) (Iz:=141474) (Lz:=[(879450,7),(1016831,7),(777952,7)]) (speedPick (marker5 tc809) oc809) (by decide +kernel) (bc z801 (bc z805 (bc z808 Nz))) (by decide +kernel)
lemma z810:V 1030805732595 1030792351971 us2039 9:=trC 0x5d49d25935d15902ca9482899479469459039449cf98d5ce5cc98b z809 (by decide +kernel)
lemma z811:V 65520 4144 qa0 6:=trC 0x2872c824520638b3cc34930a3833c4341302 z765 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z812:V 65535 4155 qa0 7:=ePV (Q:=4155) (M:=65535) (A:=qa0) (K:=7) (Tz:=4155) (Uz:=61380) (mQ:=qn14) (Gz:=32) (Iz:=32) (Lz:=[(65520,7)]) (by decide +kernel) (bc z811 Nz) (by decide +kernel)
lemma z813:V 65535 4155 qa9 7:=trC 0x0 z812 (by decide +kernel)
lemma z814:V 65520 24624 qa0 6:=trC 0x2c82872062453cc38b30a3493c4383302341 z754 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z815:V 65535 24635 qa0 7:=ePV (Q:=24635) (M:=65535) (A:=qa0) (K:=7) (Tz:=24635) (Uz:=40900) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(65520,7)]) (by decide +kernel) (bc z814 Nz) (by decide +kernel)
lemma z816:V 987135 393275 qa9 7:=trC 0x4d048f40d44e z815 (by decide +kernel)
lemma z817:V 4095 259 qa14 6:=trC 0x145249041 z765 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z818:V 65535 24835 qa14 7:=ePV (Q:=24835) (M:=65535) (A:=qa14) (K:=7) (Tz:=24835) (Uz:=40700) (mQ:=qn35) (Gz:=32) (Iz:=32) (Lz:=[(4095,7)]) (by decide +kernel) (bc z817 Nz) (by decide +kernel)
lemma z819:V 1048560 397360 qa9 7:=trC 0x2c83cc3c44d028738b38348f24634a34244e20530930140d z818 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z820:V 65535 24843 qa14 6:=ePV (Q:=24843) (M:=65535) (A:=qa14) (K:=6) (Tz:=24843) (Uz:=40692) (mQ:=qn14) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z821:V 1048335 397323 qa9 6:=trC 0x2c83cc4d028738b48f24634a44e20530940d z820 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z822:V qn0 397371 qa9 9:=ePV (Q:=397371) (M:=qn0) (A:=qa9) (K:=9) (Tz:=397371) (Uz:=651204) (mQ:=qn13) (Gz:=8521760) (Iz:=9050209) (Lz:=[(65535,8),(987135,8),(1048560,8),(1048335,7)]) (by decide +kernel) (bc z813 (bc z816 (bc z819 (bc z821 Nz)))) (by decide +kernel)
lemma z823:V 4092626471139 2201187516643 us2039 9:=trC 0x5cc7505c88d41449cba0f947a539038ca64e5c67d2a4960d945791 z822 (by decide +kernel)
lemma z824:V 4095 215 qa0 5:=trC 0x0 z739 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z825:V 4095 269 qa23 5:=ePV (Q:=269) (M:=4095) (A:=qa23) (K:=5) (Tz:=269) (Uz:=3826) (mQ:=qn8) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z826:V 65520 4304 qa0 5:=trC 0x2872c824620538b3cc34a3093833c4342301 z825 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z827:V 65535 4311 qa0 7:=ePV (Q:=4311) (M:=65535) (A:=qa0) (K:=7) (Tz:=4311) (Uz:=61224) (mQ:=qn6) (Gz:=2080) (Iz:=2145) (Lz:=[(4095,6),(65520,6)]) (by decide +kernel) (bc z824 (bc z826 Nz)) (by decide +kernel)
lemma z828:V 1048560 68976 qa11 7:=trC 0x3cc4d01c44c838b48f18348734a44e14244630940d101405 z827 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z829:V qn0 68991 qa11 8:=ePV (Q:=68991) (M:=qn0) (A:=qa11) (K:=8) (Tz:=68991) (Uz:=979584) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(1048560,8)]) (by decide +kernel) (bc z828 Nz) (by decide +kernel)
lemma z830:V 24895223 1070327 qa15 8:=trC 0x4d061424838c10444f59324730b40e55224654a60d511545609 z829 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z831:V 65535 24791 qa0 7:=ePV (Q:=24791) (M:=65535) (A:=qa0) (K:=7) (Tz:=24791) (Uz:=40744) (mQ:=qn10) (Gz:=32) (Iz:=33) (Lz:=[(4095,6)]) (by decide +kernel) (bc z824 Nz) (by decide +kernel)
lemma z832:V 1048560 396656 qa11 7:=trC 0x3cc4d01c44c838b48f18348730940d10140534a44e142446 z831 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z833:V qn0 396671 qa11 8:=ePV (Q:=396671) (M:=qn0) (A:=qa11) (K:=8) (Tz:=396671) (Uz:=651904) (mQ:=qn13) (Gz:=32) (Iz:=32) (Lz:=[(1048560,8)]) (by decide +kernel) (bc z832 Nz) (by decide +kernel)
lemma z834:V 772529911 201348343 qa15 8:=trC 0x4d075424838c10444f6d324730b74d65114574964e69224668a z833 (by decide +kernel)
lemma z835:V 4095 269 qa14 5:=trC 0x0 z825 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z836:V 65535 24845 qa14 7:=ePV (Q:=24845) (M:=65535) (A:=qa14) (K:=7) (Tz:=24845) (Uz:=40690) (mQ:=qn14) (Gz:=32) (Iz:=33) (Lz:=[(4095,6)]) (by decide +kernel) (bc z835 Nz) (by decide +kernel)
lemma z837:V 1048560 397520 qa9 7:=trC 0x2c83cc4d04c428738b48f48324634a44e44220530940d401 z836 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z838:V qn0 397535 qa9 8:=ePV (Q:=397535) (M:=qn0) (A:=qa9) (K:=8) (Tz:=397535) (Uz:=651040) (mQ:=qn63) (Gz:=32) (Iz:=32) (Lz:=[(1048560,8)]) (by decide +kernel) (bc z837 Nz) (by decide +kernel)
lemma z839:V 796646423 202396695 qa15 8:=trC 0x4cc61075438810444b58f6d330740a54e69274660950d651685 z838 (by decide +kernel)
lemma z840:V 65535 4311 qa9 7:=trC 0x0 z827 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z841:V qn0 397527 qa9 8:=ePV (Q:=397527) (M:=qn0) (A:=qa9) (K:=8) (Tz:=397527) (Uz:=651048) (mQ:=qn12) (Gz:=32) (Iz:=32) (Lz:=[(65535,8)]) (by decide +kernel) (bc z840 Nz) (by decide +kernel)
lemma z842:V 796647136 202396896 qa15 8:=trC 0x4cc61075424438844b58f6d358330740a54e69230274660950d651741685 z841 (by decide +kernel)
lemma z843:V 4095 397 qa102 6:=trC 0x0 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z844:V 32767 4493 qa102 7:=ePV (Q:=4493) (M:=32767) (A:=qa102) (K:=7) (Tz:=4493) (Uz:=28274) (mQ:=qn44) (Gz:=32) (Iz:=32) (Lz:=[(4095,7)]) (by decide +kernel) (bc z843 Nz) (by decide +kernel)
lemma z845:V 873294682 67133522 qa15 7:=trC 0x4cc24674f10374948b74570e0c270840a18468d1814c7 z844 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z846:V qn0 33015 qa104 7:=ePV (Q:=33015) (M:=qn0) (A:=qa104) (K:=7) (Tz:=33015) (Uz:=1015560) (mQ:=qn13) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z847:V qn0 33015 qa80 7:=trC 0x0 z846 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z848:V 65535 24839 qa14 6:=ePV (Q:=24839) (M:=65535) (A:=qa14) (K:=6) (Tz:=24839) (Uz:=40696) (mQ:=qn14) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z849:V 24895200 6324448 qa80 6:=trC 0x3884cc61024430744b58f5834c640a54e30244560950d4c1 z848 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z850:V 4095 267 [15,3840,819,546,1092] 5:=ePV (Q:=267) (M:=4095) (A:=[15,3840,819,546,1092]) (K:=5) (Tz:=267) (Uz:=3828) (mQ:=qn8) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z851:V 4095 267 qa103 5:=trC 0x0 z850 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z852:V 65535 8459 qa103 7:=ePV (Q:=8459) (M:=65535) (A:=qa103) (K:=7) (Tz:=8459) (Uz:=57076) (mQ:=qn35) (Gz:=32) (Iz:=33) (Lz:=[(4095,6)]) (by decide +kernel) (bc z851 Nz) (by decide +kernel)
lemma z853:V 31388701 4227093 qa80 7:=trC 0x3884cc61010430644a58e08258748b5cf10348560950d z852 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z854:V 33554431 6324471 qa80 9:=ePV (Q:=6324471) (M:=33554431) (A:=qa80) (K:=9) (Tz:=6324471) (Uz:=27229960) (mQ:=qn65) (Gz:=133152) (Iz:=137377) (Lz:=[(qn0,8),(24895200,7),(31388701,8)]) (by decide +kernel) (bc z847 (bc z849 (bc z853 Nz))) (by decide +kernel)
lemma z855:V 1073710079 202375415 qa15 9:=trC 0x4cf61475944d5926d748e5d371840c5516963cb510655 z854 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z856:V qn2 202405111 qa15 11:=ePV (Q:=202405111) (M:=qn2) (A:=qa15) (K:=11) (Tz:=202405111) (Uz:=871336712) (mQ:=26959946667150639794667015087019630673637144422540572481103610249215) (Gz:=qn7) (Iz:=36029737122) (Lz:=[(24895223,9),(772529911,9),(796646423,9),(796647136,9),(873294682,8),(1073710079,10)]) (by decide +kernel) (bc z830 (bc z834 (bc z839 (bc z842 (bc z845 (bc z855 Nz)))))) (by decide +kernel)
lemma z857:V 4384957086963 2682224054499 us2039 11:=trC 0x5d47598de2ca14544f9d2a17a5c94890398da1371889d28914440e8916567db94788ca108d579a94698b z856 (by decide +kernel)
lemma z858:V 48059 4243 qa9 6:=trC 0x2c73c50c624b34904a0cc3433013023c4 z82 (by decide +kernel)
lemma z859:V 987135 131223 qa9 7:=trC 0x48f4d040d44e z786 (by decide +kernel)
lemma z860:V 61695 8201 qa14 5:=trC 0x38b3cc30934a z784 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z861:V 4095 528 [240,3840,1365,1638] 5:=ePV (Q:=528) (M:=4095) (A:=[240,3840,1365,1638]) (K:=5) (Tz:=528) (Uz:=3567) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z862:V 65520 8448 qa14 5:=trC 0x1831c41421012872c824620538b3cc34a309 z861 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z863:V 65535 8457 qa14 7:=ePV (Q:=8457) (M:=65535) (A:=qa14) (K:=7) (Tz:=8457) (Uz:=57078) (mQ:=281474976710655) (Gz:=2080) (Iz:=2145) (Lz:=[(61695,6),(65520,6)]) (by decide +kernel) (bc z860 (bc z862 Nz)) (by decide +kernel)
lemma z864:V 1048560 135312 qa9 7:=trC 0x28738b48f4832c83cc4d04c424634a44e44220530940d401 z863 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z865:V 65535 8455 qa14 7:=ePV (Q:=8455) (M:=65535) (A:=qa14) (K:=7) (Tz:=8455) (Uz:=57080) (mQ:=qn35) (Gz:=32) (Iz:=33) (Lz:=[(65520,6)]) (by decide +kernel) (bc z862 Nz) (by decide +kernel)
lemma z866:V 1048335 135175 qa9 7:=trC 0x2c84d04cc28748f48b20540d40924644e44a z865 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z867:V qn0 135319 qa9 9:=ePV (Q:=135319) (M:=qn0) (A:=qa9) (K:=9) (Tz:=135319) (Uz:=913256) (mQ:=2475880078570760549798248447) (Gz:=8521760) (Iz:=8788066) (Lz:=[(48059,7),(987135,8),(1048560,8),(1048335,8)]) (by decide +kernel) (bc z858 (bc z859 (bc z864 (bc z866 Nz)))) (by decide +kernel)
lemma z868:V 4298785044672 139603349696 us2039 9:=trC 0x9cba0fa539879435cc7508d44485c48ca64e7d26467c2a4960d791605981 z867 (by decide +kernel)
lemma z869:V 777952 17504 qa24 6:=trC 0x44b4cc40a3c93073884c64453834043024c1 z751 (by decide +kernel)
lemma z870:V 24288 96 qa66 4:=trC 0x3073882852c63832442c1302 z735 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z871:V 32767 119 qa66 7:=ePV (Q:=119) (M:=32767) (A:=qa66) (K:=7) (Tz:=119) (Uz:=32648) (mQ:=qn44) (Gz:=32) (Iz:=34) (Lz:=[(24288,5)]) (by decide +kernel) (bc z870 Nz) (by decide +kernel)
lemma z872:V 1016831 119 qa24 7:=trC 0x44d4cf48e3cb40c z871 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z873:V qn0 25719 qa24 9:=ePV (Q:=25719) (M:=qn0) (A:=qa24) (K:=9) (Tz:=25719) (Uz:=1022856) (mQ:=qn12) (Gz:=133152) (Iz:=137378) (Lz:=[(879450,7),(777952,7),(1016831,8)]) (by decide +kernel) (bc z801 (bc z869 (bc z872 Nz))) (by decide +kernel)
lemma z874:V 1030805732595 68719677667 us2039 9:=trC 0x9d25d45935d15909482ca28994794698d9cf5ce5cc98b903945944 z873 (by decide +kernel)
lemma z875:V 879450 24658 qa15 6:=trC 0x4cc24610338948b3850c234840a1841814c7 z40 (by decide +kernel)
lemma z876:V 20565600 1066080 qa15 6:=trC 0x4c760524638840b5494ca3c35014c2404 z82 (by decide +kernel)
lemma z877:V 772529888 67126496 qa15 7:=trC 0x44b6cf3071c34cc7506c824474964d44514140a68e4c6642 z786 (by decide +kernel)
lemma z878:V 1073710079 72351991 qa15 9:=trC 0x4cf75444d6d248e7133cc65151614700264b690 z854 (by decide +kernel)
lemma z879:V 1044735 65595 qa18 6:=trC 0x3ca4c61ce0c238c48819008448b4474cf30940540d z333 (by decide +kernel)
lemma z880:V 768944 67888 qa18 6:=trC 0x3c74c51c62c834b4492ca3034014c2444 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z881:V qn0 68923 qa18 9:=ePV (Q:=68923) (M:=qn0) (A:=qa18) (K:=9) (Tz:=68923) (Uz:=979652) (mQ:=qn12) (Gz:=133152) (Iz:=141474) (Lz:=[(1044735,7),(61166,7),(768944,7)]) (by decide +kernel) (bc z879 (bc z50 (bc z880 Nz))) (by decide +kernel)
lemma z882:V 29224827 1074291 qa15 9:=trC 0x4d061424810438c48f5d320710334b40e5522065ca60d511205509 z881 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z883:V 15 6 [3,12,10,15] 3:=ePV (Q:=6) (M:=15) (A:=[3,12,10,15]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z884:V 60 24 [3,12,48,42,63] 3:=trC 0x144142103101 z883 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z885:V 63 27 [3,12,48,42,63] 4:=ePV (Q:=27) (M:=63) (A:=[3,12,48,42,63]) (K:=4) (Tz:=27) (Uz:=36) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(60,4)]) (by decide +kernel) (bc z884 Nz) (by decide +kernel)
lemma z886:V 219 83 [7,56,448,146,219] 4:=trC 0x1c6104185183 z885 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z887:V 511 87 [7,56,448,146,219] 5:=ePV (Q:=87) (M:=511) (A:=[7,56,448,146,219]) (K:=5) (Tz:=87) (Uz:=424) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(219,5)]) (by decide +kernel) (bc z886 Nz) (by decide +kernel)
lemma z888:V 3822 590 qa51 5:=trC 0x2c91c60c32881850c2247284281 z887 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z889:V 4095 607 qa51 5:=ePV (Q:=607) (M:=4095) (A:=qa51) (K:=5) (Tz:=607) (Uz:=3488) (mQ:=qn3) (Gz:=32) (Iz:=31) (Lz:=[(3822,6)]) (by decide +kernel) (bc z888 Nz) (by decide +kernel)
lemma z890:V 65295 9487 qa81 5:=trC 0x3cc38b30934a3c8387305346 z889 (by decide +kernel)
lemma z891:V 41130 8330 qa81 4:=trC 0x3c21c30c13453c4 z447 (by decide +kernel)
lemma z892:V 27 10 [7,56,18,27] 3:=trC 0x104103 z883 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z893:V 63 10 [7,56,18,27] 4:=ePV (Q:=10) (M:=63) (A:=[7,56,18,27]) (K:=4) (Tz:=10) (Uz:=53) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(27,4)]) (by decide +kernel) (bc z892 Nz) (by decide +kernel)
lemma z894:V 3808 576 qa51 4:=trC 0x1c31821412c6285244 z893 (by decide +kernel)
lemma z895:V 2570 520 qa51 3:=trC 0x2c10c2243 z73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z896:V 4095 601 qa51 7:=ePV (Q:=601) (M:=4095) (A:=qa51) (K:=7) (Tz:=601) (Uz:=3494) (mQ:=qn3) (Gz:=2080) (Iz:=2274) (Lz:=[(3808,5),(2570,4)]) (by decide +kernel) (bc z894 (bc z895 Nz)) (by decide +kernel)
lemma z897:V 65520 9616 qa81 7:=trC 0x38b3cc30934a1831c41011423873c8305346 z896 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z898:V 65535 9631 qa81 8:=ePV (Q:=9631) (M:=65535) (A:=qa81) (K:=8) (Tz:=9631) (Uz:=55904) (mQ:=qn6) (Gz:=133152) (Iz:=133346) (Lz:=[(65295,6),(41130,5),(65520,8)]) (by decide +kernel) (bc z890 (bc z891 (bc z897 Nz))) (by decide +kernel)
lemma z899:V 795892759 72369175 qa15 8:=trC 0x6cf30758b7506c860c10468e60654a64d585509 z898 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z900:V qn2 72377591 qa15 11:=ePV (Q:=72377591) (M:=qn2) (A:=qa15) (K:=11) (Tz:=72377591) (Uz:=1001364232) (mQ:=qn61) (Gz:=qn7) (Iz:=37069666596) (Lz:=[(879450,7),(20565600,7),(772529888,8),(1073710079,10),(29224827,10),(795892759,9)]) (by decide +kernel) (bc z875 (bc z876 (bc z877 (bc z878 (bc z882 (bc z899 Nz)))))) (by decide +kernel)
lemma z901:V 4384957086963 1307834519779 us2039 11:=trC 0x5d48de8d92ca44f1459d2a5ca1794898d903a1389d89828940e1448917db65694788ca1079a8d594698b z900 (by decide +kernel)
lemma z902:V 3549 201 qa90 4:=trC 0x2c91c60c32c71042882c52c2 z38 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z903:V 511 134 qa39 4:=ePV (Q:=134) (M:=511) (A:=qa39) (K:=4) (Tz:=134) (Uz:=377) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z904:V 48048 8352 qa90 4:=trC 0x2c63c91c32453482c23c4307241 z903 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z905:V 65535 8427 qa90 7:=ePV (Q:=8427) (M:=65535) (A:=qa90) (K:=7) (Tz:=8427) (Uz:=57108) (mQ:=qn6) (Gz:=2080) (Iz:=2210) (Lz:=[(3549,5),(48048,5)]) (by decide +kernel) (bc z902 (bc z904 Nz)) (by decide +kernel)
lemma z906:V 32471070 4222998 qa82 7:=trC 0x4cc61038810444a58e30608240954d4c508148b5cf5874c3 z905 (by decide +kernel)
lemma z907:V 878618 24594 qa24 4:=trC 0x4c93861034072c40414883452c2 z38 (by decide +kernel)
lemma z908:V 777952 21728 qa24 5:=trC 0x4cc44b40a3c93883074c64454043833024c1 z739 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z909:V qn0 29943 qa24 8:=ePV (Q:=29943) (M:=qn0) (A:=qa24) (K:=8) (Tz:=29943) (Uz:=1018632) (mQ:=qn12) (Gz:=133152) (Iz:=137379) (Lz:=[(878618,5),(777952,6),(879450,7)]) (by decide +kernel) (bc z907 (bc z908 (bc z801 Nz))) (by decide +kernel)
lemma z910:V qn0 29943 qa82 8:=trC 0x0 z909 (by decide +kernel)
lemma z911:V 3822 1036 qa23 4:=trC 0x1c62c90c31852880c2284247281 z903 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z912:V 4095 1293 qa23 4:=ePV (Q:=1293) (M:=4095) (A:=qa23) (K:=4) (Tz:=1293) (Uz:=2802) (mQ:=qn3) (Gz:=32) (Iz:=31) (Lz:=[(3822,5)]) (by decide +kernel) (bc z911 Nz) (by decide +kernel)
lemma z913:V 65520 20688 qa0 4:=trC 0x2c82872462053cc38b34a3093c4383342301 z912 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z914:V 65535 20695 qa0 7:=ePV (Q:=20695) (M:=65535) (A:=qa0) (K:=7) (Tz:=20695) (Uz:=44840) (mQ:=qn10) (Gz:=2080) (Iz:=2146) (Lz:=[(65520,5),(4095,6)]) (by decide +kernel) (bc z913 (bc z824 Nz)) (by decide +kernel)
lemma z915:V 24895200 5264608 qa82 7:=trC 0x4cc61024438844b58f58330740a54e3024c660950d4c1445 z914 (by decide +kernel)
def tc916:TreeB:=(.bZ 600 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (19008,3,[2112,18432])) (.bZ 80 (.leaf (550936,4,[24,2048,8200,26624])) (.leaf (26650,4,qa89)))) (.bZ 200 (.bZ 160 (.leaf (19008,3,[576,2112])) (.leaf (550938,4,[26,2050,8200,26624,540688]))) (.bZ 240 (.leaf (18383409,4,[544,561,1081377,17825792])) (.leaf (608850,5,[576,594,18432,67650]))))) (.bZ 440 (.bZ 360 (.bZ 320 (.leaf (777952,5,[736,6144,23552,169120,202944])) (.leaf (543312,5,[592,2112,18432,19008]))) (.bZ 400 (.leaf (878618,5,[26,26624,67586,337930])) (.leaf (474080,4,[14336,135328,202944,271328])))) (.bZ 520 (.bZ 480 (.leaf (879450,6,[26,832,26624,67650,271176])) (.leaf (21125120,4,[22528,4329472,4331520,20971520]))) (.bZ 560 (.leaf (24895200,7,[23552,24288,5412000,6494400,24117248])) (.leaf (23734296,6,[24,10240,4325376,6424576,23078920])))))) (.bZ 920 (.bZ 760 (.bZ 680 (.bZ 640 (.leaf (26650,4,[26,2050,8200])) (.leaf (6488800,4,[544,736,4325536,6291456]))) (.bZ 720 (.leaf (777952,5,[736,6336,23552,169120])) (.leaf (21723162,7,[26,30720,4329472,4397058,20979720])))) (.bZ 840 (.bZ 800 (.leaf (879450,6,[26,832,26624,270600,811800])) (.leaf (940056,6,[24,135168,137216,153600,284680]))) (.bZ 880 (.leaf (617050,7,[576,8200,26624,26650,67650])) (.leaf (777952,6,[736,169120,202944,754400]))))) (.bZ 1080 (.bZ 1000 (.bZ 960 (.leaf (777952,6,[736,23552,202944,608832])) (.leaf (1048383,6,[31,31744,168997,202758,271144]))) (.bZ 1040 (.leaf (27033625,4,[25,8650760,25952280,26214400])) (.leaf (6494400,4,[6144,6336,4329600,6291456])))) (.bZ 1160 (.bZ 1120 (.leaf (777952,5,[23552,169120,202944,236768,777216])) (.leaf (7209080,6,[24,262248,4325408,6291456,6422592]))) (.bZ 1200 (.leaf (777975,6,[736,759,23552,169125,575025])) (.leaf (879450,6,[26,832,26624,67650,270600])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc916:treeOK 33554431 5272823 tc916=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z916:V 33554431 5272823 qa82 10:=ePX (Q:=5272823) (M:=33554431) (A:=qa82) (K:=10) (Tz:=5272823) (Uz:=28281608) (mQ:=qn64) (Gz:=133152) (Iz:=141410) (Lz:=[(32471070,8),(qn0,9),(24895200,8)]) (speedPick (marker5 tc916) oc916) (by decide +kernel) (bc z906 (bc z910 (bc z915 Nz))) (by decide +kernel)
lemma z917:V 2131172998387 1580564943075 us2039 10:=trC 0x5d47592ca14544f9d2a1794890398da1371828914440e71165694770ca1075594698b z916 (by decide +kernel)
lemma z918:V 20565600 1066080 qa40 6:=trC 0x4c760524638840b5494ca3c35014c2404 z82 (by decide +kernel)
lemma z919:V 906882939 67134579 qa40 9:=trC 0x4d075424810438c48f71320710334b74d65114534964e69264670a z54 (by decide +kernel)
lemma z920:V 913275 32883 qa52 6:=trC 0x38a4c638e10238c48821038b40740f1034094054cd z333 (by decide +kernel)
lemma z921:V 28340091 2097267 qa52 6:=trC 0x38a60638e10238c5c821050760f00360954550d541 z333 (by decide +kernel)
lemma z922:V 980925 163893 qa52 6:=trC 0x38a3864ce1024cc20849030b20744f30944548d z333 (by decide +kernel)
lemma z923:V 642656 32864 qa52 3:=trC 0x3892c82874c34023c1246285244 z87 (by decide +kernel)
lemma z924:V 7576800 2261088 qa52 6:=trC 0x3065885874452825043033c12ca54c58b409 z356 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z925:V 33554431 2261111 qa52 9:=ePV (Q:=2261111) (M:=33554431) (A:=qa52) (K:=9) (Tz:=2261111) (Uz:=31293320) (mQ:=22300745198530623141535718272648361505980415) (Gz:=545392672) (Iz:=580266146) (Lz:=[(913275,7),(28340091,7),(980925,7),(642656,4),(7576800,7)]) (by decide +kernel) (bc z920 (bc z921 (bc z922 (bc z923 (bc z924 Nz))))) (by decide +kernel)
lemma z926:V 1073710079 72351863 qa40 9:=trC 0x4cf75975448e71871344d6d76d23cb65565040c696691 z925 (by decide +kernel)
lemma z927:V 29224827 1074291 qa40 9:=trC 0x4d061424810438c48f5d320710334b40e5522065ca60d511205509 z881 (by decide +kernel)
lemma z928:V 48048 4768 qa83 5:=trC 0x2c33c21c1308107246345244 z521 (by decide +kernel)
lemma z929:V 37017 4233 qa83 4:=trC 0x3c21c30c1305306 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z930:V 511 53 qa86 4:=ePV (Q:=53) (M:=511) (A:=qa86) (K:=4) (Tz:=53) (Uz:=458) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z931:V 511 53 qa91 4:=trC 0x0 z930 (by decide +kernel)
lemma z932:V 2605 549 qa91 4:=trC 0x2c21431412450c6 z447 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z933:V 4095 565 qa91 6:=ePV (Q:=565) (M:=4095) (A:=qa91) (K:=6) (Tz:=565) (Uz:=3530) (mQ:=qn3) (Gz:=2080) (Iz:=2145) (Lz:=[(511,5),(2605,5)]) (by decide +kernel) (bc z931 (bc z932 Nz)) (by decide +kernel)
lemma z934:V 56797 4297 qa83 6:=trC 0x2c93cc0c31c628838b0c21853c730a3c4 z933 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z935:V 65535 4843 qa83 8:=ePV (Q:=4843) (M:=65535) (A:=qa83) (K:=8) (Tz:=4843) (Uz:=60692) (mQ:=qn10) (Gz:=133152) (Iz:=137442) (Lz:=[(48048,6),(37017,5),(56797,7)]) (by decide +kernel) (bc z928 (bc z929 (bc z934 Nz))) (by decide +kernel)
lemma z936:V 1038120990 71331862 qa40 8:=trC 0x60c7501043885cb70f10334754968d04160558a6ce602686 z935 (by decide +kernel)
lemma z937:V 723899 131219 qa92 6:=trC 0x2c94cc0c31c64c740a10440844b405 z52 (by decide +kernel)
lemma z938:V 48059 4243 qa92 6:=trC 0x2c73c50c624b34904a0cc3433013023c4 z82 (by decide +kernel)
def tc939:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (53509,3,[5,4353,16388,53248])) (.leaf (53513,3,[9,4353,16393,53248]))) (.bZ 120 (.leaf (37131,3,[11,265,4353,36866])) (.leaf (48059,4,[11,2457,4369,8738,45746])))) (.bZ 240 (.bZ 200 (.leaf (48059,6,[11,176,4369,45602])) (.leaf (170,3,[34,160]))) (.bZ 280 (.leaf (48059,5,[11,4369,8882,45602])) (.leaf (197547,6,[11,160,65953,131618,196608]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (48048,4,[4368,8880,13104,45056])) (.leaf (443,4,[11,34,136,176,273]))) (.bZ 440 (.leaf (170,3,[10,34])) (.leaf (655520,3,[160,131104])))) (.bZ 560 (.bZ 520 (.leaf (907,4,[11,257,523,642])) (.leaf (37291,5,[11,34,160,4353,37026]))) (.bZ 600 (.leaf (3003,5,[11,176,546,2730])) (.leaf (48059,6,[11,176,4369,8738,45602]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc939:treeOK qn0 151763 tc939=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z939:V qn0 151763 qa92 9:=ePX (Q:=151763) (M:=qn0) (A:=qa92) (K:=9) (Tz:=151763) (Uz:=896812) (mQ:=qn13) (Gz:=2080) (Iz:=2210) (Lz:=[(723899,7),(48059,7)]) (speedPick (marker5 tc939) oc939) (by decide +kernel) (bc z937 (bc z938 Nz)) (by decide +kernel)
lemma z940:V 796647136 72373344 qa40 9:=trC 0x4cc75424461038844b6d338358f30740a69230254e74660965174150d685 z939 (by decide +kernel)
theorem expandV (f:Nat → List W → Bool) (cell Tz Uz mQ Gz k:ℕ) (L:List St)
    (h1:L.all (fun s => !isGoalW Tz s.ws) = true)
    (h2:(L.flatMap (kidsL cell mQ Gz (k + 2))).all
      (fun (s:St) => !vetoF f cell Tz Uz mQ Gz (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s:St) => !vetoF f cell Tz Uz mQ Gz (k + 3) s.ls s.pz s.ws) = true:=by
  rw [List.all_eq_true]; intro s hs
  change !(Bool.rec (motive:=fun _=> Bool) (stepF cell Tz mQ Gz (k + 2) (vetoF f cell Tz Uz mQ Gz (k + 2)) s.ls s.pz s.ws) false (f (k+3) s.ws)) = true
  cases f (k+3) s.ws
  swap; rfl
  change !stepF cell Tz mQ Gz (k+2) (vetoF f cell Tz Uz mQ Gz (k+2)) s.ls s.pz s.ws=true
  rw [stepF_eq]
  have hng:isGoalW Tz s.ws = false:=by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h:(kidsL cell mQ Gz (k + 2) s).any (fun c => vetoF f cell Tz Uz mQ Gz (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩:=List.any_eq_true.mp h
    have hm:c ∈ L.flatMap (kidsL cell mQ Gz (k + 2)):=List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have:=List.all_eq_true.mp h2 c hm
    simp [hnc] at this
lemma glueSlice {α:Type} {xs:List α} {p:α → Bool} {n d:Nat}
 (x:((xs.drop d).take n).all p=true) (y:(xs.drop (d+n)).all p=true):
 (xs.drop d).all p=true:=by
 rw [←List.take_append_drop n (xs.drop d),List.all_append,x,List.drop_drop,y];rfl
namespace Layer941
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 31)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 30))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 25)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 30)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn2 qn4 t=true) (y:treeOK qn2 qn4 u=true):
 treeOK qn2 qn4 (.bZ a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.bZ 93 (.bZ 31 (.leaf (22183968,3,[1081376,4325408,22020096])) (.bZ 62 (.leaf (603998208,3,[18432,67110912])) (.leaf (26650,4,qa89)))) (.bZ 155 (.bZ 124 (.leaf (19008,3,[2112,18432])) (.leaf (22053024,3,[160,1081376,4194432,22020096]))) (.bZ 186 (.leaf (550936,4,[24,2048,8200,26624])) (.leaf (878618,5,[26,26624,67586,337930])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn2 qn4 stg0=true:=by decide +kernel
def stg7:TreeB:=(.bZ 341 (.bZ 279 (.bZ 248 (.leaf (18383409,4,[544,561,1081377,17825792])) (.leaf (550938,4,[26,2050,8200,26624,540688]))) (.bZ 310 (.leaf (873293850,6,[26,26624,67176450,268724232,872415232])) (.leaf (33337,4,[25,544,32801,32809])))) (.bZ 403 (.bZ 372 (.leaf (17859168,3,[608,33312,1081376,17825856])) (.leaf (8921112,4,[24,8388608,8396800,8396808]))) (.bZ 434 (.leaf (614424,4,[24,8200,73736,90112])) (.leaf (540696,3,[8,24,524312])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn2 qn4 stg7=true:=by decide +kernel
def stg15:TreeB:=(.bZ 589 (.bZ 527 (.bZ 496 (.leaf (31359933,6,[29,1081377,4325508,8651688,30408704])) (.leaf (820025,4,[25,800,262408,787224]))) (.bZ 558 (.leaf (873293850,6,[26,26624,67176450,872685576])) (.leaf (873293850,6,[26,26624,268705800,806117400,872415232])))) (.bZ 651 (.bZ 620 (.leaf (21653528,6,[24,8200,26624,4325376,20973568])) (.leaf (19008,3,[576,2112]))) (.bZ 682 (.leaf (31359933,6,[29,928,1081377,4325508,30671112])) (.leaf (4325508,3,[132,4194432])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn2 qn4 stg15=true:=by decide +kernel
def stg23:TreeB:=(.bZ 837 (.bZ 775 (.bZ 744 (.leaf (598042,5,[26,65538,73730,73738])) (.leaf (4343808,3,[18432,4196352]))) (.bZ 806 (.leaf (30277660,4,[28,917532,4325380,8650760])) (.leaf (604045338,4,[26,67174402,67174410,603979776])))) (.bZ 899 (.bZ 868 (.leaf (617050,7,[576,8200,26624,26650,67650])) (.leaf (820025,4,[25,32801,262408,819225]))) (.bZ 930 (.leaf (608850,5,[576,594,67650,84034])) (.leaf (1099776,3,[18432,1050624])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg23:treeOK qn2 qn4 stg23=true:=by decide +kernel
def stg31:TreeB:=(.bZ 1085 (.bZ 1023 (.bZ 992 (.leaf (24117248,3,[3145728,6291456])) (.leaf (23199770,5,[8,26,2097154,6422530,23068674]))) (.bZ 1054 (.leaf (873293850,6,[26,26624,878618,67176450,268705800])) (.leaf (878680,6,[24,26624,67648,270408])))) (.bZ 1147 (.bZ 1116 (.leaf (873293850,5,[26,67176450,67201026,872685576])) (.leaf (21102620,4,[28,4325380,4325388,20971520]))) (.bZ 1178 (.leaf (614426,4,[26,8200,90114,540688])) (.leaf (19955738,5,[8,26,2097154,3178498,19922946])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg31:treeOK qn2 qn4 stg31=true:=by decide +kernel
def stg39:TreeB:=(.bZ 1333 (.bZ 1271 (.bZ 1240 (.leaf (24871648,6,[736,1081376,2162752,6488256,24117248])) (.leaf (33337,3,[25,528,544,32801]))) (.bZ 1302 (.leaf (23091904,5,[22528,2099264,4198528,23091200])) (.leaf (23091904,5,[704,22528,2099264,4198528])))) (.bZ 1395 (.bZ 1364 (.leaf (17859168,4,[608,33312,1081376])) (.leaf (878618,5,[26,26624,67586,354314]))) (.bZ 1426 (.leaf (27482,5,[832,858,2114,8456])) (.leaf (873267226,4,[26,268697608,806092824,872415232])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn2 qn4 stg39=true:=by decide +kernel
def stg47:TreeB:=(.bZ 1581 (.bZ 1519 (.bZ 1488 (.leaf (608850,5,[576,594,18432,67650,68178])) (.leaf (879450,6,[26,832,26624,67650,270600]))) (.bZ 1550 (.leaf (22200320,3,[1097728,4341760,22020096])) (.leaf (31359933,6,[29,1081377,4326308,8651016,30408704])))) (.bZ 1643 (.bZ 1612 (.leaf (873293850,6,[26,67176450,268705800,872415232,873267226])) (.leaf (32471070,5,[30,2164738,4356100,8658952,31553538]))) (.bZ 1674 (.leaf (604045920,3,[608,67174464,603979808])) (.leaf (543312,5,[592,2112,18432,19008])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg47:treeOK qn2 qn4 stg47=true:=by decide +kernel
def stg55:TreeB:=(.bZ 1829 (.bZ 1767 (.bZ 1736 (.leaf (29223963,6,[27,27648,1082369,8658952,28379138])) (.leaf (873293850,7,[26,26624,67176450,335882250,872415232]))) (.bZ 1798 (.leaf (873293850,6,[26624,67176450,268705800,268705818,872415232])) (.leaf (31359933,6,[29,1081377,8651688,12977068,30408704])))) (.bZ 1891 (.bZ 1860 (.leaf (604588050,5,[18432,67176450,603979776,604588032])) (.leaf (606800,4,[592,66112,81984]))) (.bZ 1922 (.leaf (879450,6,[832,26624,67650,289032,289050])) (.leaf (604588050,5,[18432,67176450,603979776,603979794])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg55:treeOK qn2 qn4 stg55=true:=by decide +kernel
def stg63:TreeB:=(.bZ 2077 (.bZ 2015 (.bZ 1984 (.leaf (29199200,3,[864,1081376,20547584,28379200])) (.leaf (369117184,4,[33572864,67110912,268453888]))) (.bZ 2046 (.leaf (813074,5,[0,2050,26624,270354,272386])) (.leaf (614426,5,[26,8200,73738,90114])))) (.bZ 2139 (.bZ 2108 (.leaf (873293850,6,[26,26624,67176450,872704008])) (.leaf (878618,4,[26,67586,92162,288776]))) (.bZ 2170 (.leaf (638176864,6,[20064,33606688,67176512,637534208])) (.leaf (20565600,6,[20064,1082400,2164800,19942400])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg63:treeOK qn2 qn4 stg63=true:=by decide +kernel
def stg71:TreeB:=(.bZ 2325 (.bZ 2263 (.bZ 2232 (.leaf (52832,5,[2112,19456,33824,52224])) (.leaf (55607456,5,[4194432,22020096,33554432,33554592,34635808]))) (.bZ 2294 (.leaf (31359933,6,[29,928,5406885,9732393,30408704])) (.leaf (29223963,5,[27,1108993,2164738,8658952,28404738])))) (.bZ 2387 (.bZ 2356 (.leaf (638176864,7,[608,19456,33588256,100764768,637534208])) (.leaf (30278556,5,[28,896,4325508,29623176]))) (.bZ 2418 (.leaf (67193408,5,[576,18432,67110912,67176512])) (.leaf (603979800,3,[8,24,536870936])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg71:treeOK qn2 qn4 stg71=true:=by decide +kernel
def stg79:TreeB:=(.bZ 2573 (.bZ 2511 (.bZ 2480 (.leaf (20565600,5,[608,1082400,2164800,2182208,19990592])) (.leaf (30277660,4,[28,8650760,25952280,29360128]))) (.bZ 2542 (.leaf (913248,6,[864,27648,67648,290048,322848])) (.leaf (24871648,4,[736,1081376,4883104,24182848])))) (.bZ 2635 (.bZ 2604 (.leaf (777952,6,[736,23552,67648,154752,187552])) (.leaf (603998208,3,[67110912,603979776]))) (.bZ 2666 (.leaf (31359933,5,[29,1081377,4326308,8651688,30408704])) (.leaf (30441632,5,[160,1081376,8388608,12583040,30408704])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn2 qn4 stg79=true:=by decide +kernel
def stg87:TreeB:=(.bZ 2821 (.bZ 2759 (.bZ 2728 (.leaf (30278556,5,[28,896,4326276,29622536])) (.leaf (32941,4,[13,160,32801,32809]))) (.bZ 2790 (.leaf (17877600,5,[608,2112,19040,1081376,17844288])) (.leaf (796622848,5,[24117248,69271552,103907328,207814656,771751936])))) (.bZ 2883 (.bZ 2852 (.leaf (101286520,6,[24,608,623216,33587232,67174464])) (.leaf (913275,7,[27,864,60449,67650,290056]))) (.bZ 2914 (.leaf (17859120,3,[560,1081376,17825792,17858576])) (.leaf (878682,6,[26,26624,67650,270408,337994])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg87:treeOK qn2 qn4 stg87=true:=by decide +kernel
def stg95:TreeB:=(.bZ 3069 (.bZ 3007 (.bZ 2976 (.leaf (1039104000,6,[30720,69273600,138547200,300163072,1038360576])) (.leaf (603998208,3,[18432,536887296]))) (.bZ 3038 (.leaf (879450,6,[858,26624,67650,68418,270600])) (.leaf (604588640,6,[608,18432,608832,67176512])))) (.bZ 3131 (.bZ 3100 (.leaf (22202368,5,[2048,1099776,4343808,22020096])) (.leaf (31359904,5,[928,4325504,8651008,9732384,30408704]))) (.bZ 3162 (.leaf (839774011,6,[27,27648,68386,33588257,268706056])) (.leaf (18880,4,[2112,18560,18688])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg95:treeOK qn2 qn4 stg95=true:=by decide +kernel
def stg103:TreeB:=(.bZ 3317 (.bZ 3255 (.bZ 3224 (.leaf (604588626,6,[594,18432,67176514,603980352])) (.leaf (22708917,6,[693,1081377,4325508,22020768]))) (.bZ 3286 (.leaf (115296,3,[608,49184,81984])) (.leaf (604064320,5,[19008,67176512,603998208])))) (.bZ 3379 (.bZ 3348 (.leaf (606296,5,[24,72,65600,81984])) (.leaf (906855291,6,[27,33587233,67174466,268698472,905969664]))) (.bZ 3410 (.leaf (4718616,3,[8,24,524312])) (.leaf (22183968,4,[4325408,21102592,22020096])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg103:treeOK qn2 qn4 stg103=true:=by decide +kernel
def stg111:TreeB:=(.bZ 3565 (.bZ 3503 (.bZ 3472 (.leaf (17875552,4,[608,49696,1081376,17842240,17874944])) (.leaf (28141594,5,[26,26624,2164738,10823690,27355138]))) (.bZ 3534 (.leaf (28141594,5,[26,26624,2164738,27355138,27617290])) (.leaf (32471040,5,[30720,2164736,8658944,12988416,31524864])))) (.bZ 3627 (.bZ 3596 (.leaf (22183968,4,[163872,1081376,4325408])) (.leaf (813072,4,[2048,26624,270352,272384]))) (.bZ 3658 (.leaf (242450656,6,[224,7340032,34635808,69271616,234881024])) (.leaf (951229,5,[29,928,131204,164005,262408])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg111:treeOK qn2 qn4 stg111=true:=by decide +kernel
def stg119:TreeB:=(.bZ 3813 (.bZ 3751 (.bZ 3720 (.leaf (642656,4,[608,33824,85056,541184])) (.leaf (638176864,7,[608,19456,33588256,67176512,637553664]))) (.bZ 3782 (.leaf (906882075,6,[27,27648,67176450,100697089,268705800])) (.leaf (879450,7,[26,832,27456,67650,270600])))) (.bZ 3875 (.bZ 3844 (.leaf (18383480,6,[8,24,608,1081376,17825856])) (.leaf (1013790,5,[30,30720,67586,337930,405516]))) (.bZ 3906 (.leaf (124813472,6,[160,24117248,69206016,103841824,104857728])) (.leaf (23812800,6,[704,2164800,2185280,4329600,23069376])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg119:treeOK qn2 qn4 stg119=true:=by decide +kernel
def tc941:TreeB:=(.bZ 1953 (.bZ 961 (.bZ 465 (.bZ 217 stg0 stg7) (.bZ 713 stg15 stg23)) (.bZ 1457 (.bZ 1209 stg31 stg39) (.bZ 1705 stg47 stg55))) (.bZ 2945 (.bZ 2449 (.bZ 2201 stg63 stg71) (.bZ 2697 stg79 stg87)) (.bZ 3441 (.bZ 3193 stg95 stg103) (.bZ 3689 stg111 stg119))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc941:treeOK qn2 qn4 tc941=true:=(joinTree (a:=1953) (joinTree (a:=961) (joinTree (a:=465) (joinTree (a:=217) ostg0 ostg7) (joinTree (a:=713) ostg15 ostg23)) (joinTree (a:=1457) (joinTree (a:=1209) ostg31 ostg39) (joinTree (a:=1705) ostg47 ostg55))) (joinTree (a:=2945) (joinTree (a:=2449) (joinTree (a:=2201) ostg63 ostg71) (joinTree (a:=2697) ostg79 ostg87)) (joinTree (a:=3441) (joinTree (a:=3193) ostg95 ostg103) (joinTree (a:=3689) ostg111 ostg119))))
abbrev coreR:List St:=(((mkInpwA qn2 qn4 [(20565600,7),(906882939,10),(1073710079,10),(29224827,10),(1038120990,9),(796647136,10)] qa40).sublists.filter (okRoot qn61 qn7 37103478949 12)).map (fun l=>⟨0,Nat.sub 37103478949 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn2 qn61 qn7 11)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc941 (marker5 tc941)) qn2 qn4 1001360264 qn61 qn7 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 8).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece8:((kidsR.drop 8).take 4).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece12:((kidsR.drop 12).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece14:((kidsR.drop 14).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece16:((kidsR.drop 16).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece17:((kidsR.drop 17).take 3).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece20:((kidsR.drop 20).take 1).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece21:((kidsR.drop 21).take 2).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece23:(kidsR.drop 23).all (funR 11)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 12)=true:=expandV (speedB tc941 (marker5 tc941)) qn2 qn4 1001360264 qn61 qn7 9 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 11) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=8) piece8 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=12) piece12 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=14) piece14 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=16) piece16 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=17) piece17 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=20) piece20 (glueSlice (xs:=kidsR) (p:=funR 11) (d:=21) piece21 piece23))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z941:V qn2 qn4 qa40 12:=ePX (Q:=qn4) (M:=qn2) (A:=qa40) (K:=12) (Tz:=qn4) (Uz:=1001360264) (mQ:=qn61) (Gz:=qn7) (Iz:=37103478949) (Lz:=[(20565600,7),(906882939,10),(1073710079,10),(29224827,10),(1038120990,9),(796647136,10)]) (speedPick (marker5 tc941) oc941) (by decide +kernel) (bc z918 (bc z919 (bc z926 (bc z927 (bc z936 (bc z940 Nz)))))) wholer
end Layer941
open Layer941 (z941)
lemma z942:V 64356335355 2298712299 us2039 12:=trC 0x5d48de2ca8d914544f59389d28989814440e55285c2c88571433cd8917db2c765688c85079a8868d584b z941 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2039:root 2039:=extension 2039 6 us2039 (fun w:Nat=>if w=63 then qn31 else if w=4032 then qn32 else if w=258048 then qn17 else if w=qn18 then qn33 else if w=qn19 then qn34 else if w=qn20 then 4330417819713 else if w=qn16 then 4331508605058 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(687203944640,549755814080,6),(755923421411,687194767587,7),(962081994944,274878042304,7),(1030801471715,412316995811,8),(962081994944,687194902720,7),(2062180825280,1099528540352,8),(3060173250560,826781335552,7),(3198686214336,2147619008,8),(qn60,139586572515,9),(3198686214336,414464479424,8),(qn60,2338609828067,9),(1030805732595,1030792351971,9),(4092626471139,2201187516643,9),(4384957086963,2682224054499,11),(4298785044672,139603349696,9),(1030805732595,68719677667,9),(4384957086963,1307834519779,11),(2131172998387,1580564943075,10),(64356335355,2298712299,12)]) (by decide +kernel) (bc z728 (bc z734 (bc z738 (bc z746 (bc z750 (bc z757 (bc z762 (bc z768 (bc z789 (bc z793 (bc z800 (bc z810 (bc z823 (bc z857 (bc z868 (bc z874 (bc z901 (bc z917 (bc z942 Nz))))))))))))))))))))
lemma z943:V 55118850343 3221260327 qa35 8:=trC 0x69259461321189034850a6098872c66833850447828cd7cf2ce70c68b z392 (by decide +kernel)
lemma z944:V 53818652711 2181109799 qa35 9:=trC 0x68f59360788330b3505145882c464c44d6910456898ce7d28825ca z328 (by decide +kernel)
lemma z945:V 1044735 327735 qa18 6:=trC 0x4cc48b44a409 z123 (by decide +kernel)
lemma z946:V 61166 3110 qa18 6:=trC 0x3c91cc0c31c638738a0c128434834b385 z52 (by decide +kernel)
lemma z947:V 768779 67843 qa18 6:=trC 0x3c74c50c62c834b44904a04c303401402444 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z948:V qn0 331063 qa18 9:=ePV (Q:=331063) (M:=qn0) (A:=qa18) (K:=9) (Tz:=331063) (Uz:=717512) (mQ:=qn63) (Gz:=8521760) (Iz:=9054370) (Lz:=[(1044735,7),(61166,7),(768779,7),(768944,7)]) (by decide +kernel) (bc z945 (bc z946 (bc z947 (bc z880 Nz)))) (by decide +kernel)
lemma z949:V 53008120103 1107400743 qa35 9:=trC 0x69021460888430c8ce7120825ca8cf69368730364b70d791705789 z948 (by decide +kernel)
lemma z950:V 1044735 65595 qa28 6:=trC 0x4874c844640548b4cc44a409 z92 (by decide +kernel)
lemma z951:V 489223 66819 qa28 6:=trC 0x38748508628834b44904a04c303401402444 z82 (by decide +kernel)
lemma z952:V 489328 66864 qa28 6:=trC 0x38748538628834b44938a38c303401482444 z82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z953:V qn0 68923 qa28 9:=ePV (Q:=68923) (M:=qn0) (A:=qa28) (K:=9) (Tz:=68923) (Uz:=979652) (mQ:=qn12) (Gz:=8521760) (Iz:=9054370) (Lz:=[(1044735,7),(61166,7),(489223,7),(489328,7)]) (by decide +kernel) (bc z950 (bc z327 (bc z951 (bc z952 Nz)))) (by decide +kernel)
lemma z954:V 53647446887 1075908711 qa35 9:=trC 0x68f21360788330b7506d424860454c8ce7128825ca70d791885789 z953 (by decide +kernel)
lemma z955:V 921326 131274 qa93 6:=trC 0x28948c1864874ca0c11c44c844b485 z52 (by decide +kernel)
lemma z956:V 30583 4179 qa93 6:=trC 0x28738508628824b34904a08c343301302384 z82 (by decide +kernel)
def tc957:TreeB:=(.bZ 240 (.bZ 120 (.bZ 40 (.leaf (37133,3,[13,4353,32776,36864])) (.bZ 80 (.leaf (37133,3,[13,4353,36872])) (.leaf (20743,3,[7,261,4353,20482])))) (.bZ 160 (.leaf (102,3,[34,96])) (.bZ 200 (.leaf (30583,5,[7,4369,8738,29218,29298])) (.leaf (2638,4,[14,526,578,2056]))))) (.bZ 360 (.bZ 280 (.leaf (102,3,[6,34])) (.bZ 320 (.leaf (393312,3,[96,131104])) (.leaf (197479,6,[7,96,65889,131618,196608])))) (.bZ 440 (.bZ 400 (.leaf (30583,6,[7,112,4369,8738,29218])) (.leaf (30583,5,[7,4369,8738,8818,29218]))) (.bZ 480 (.leaf (393735,3,[4,7,131586,393217])) (.leaf (655886,3,[14,131586,524296,655360]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc957:treeOK qn0 135387 tc957=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z957:V qn0 135387 qa93 9:=ePX (Q:=135387) (M:=qn0) (A:=qa93) (K:=9) (Tz:=135387) (Uz:=913188) (mQ:=qn13) (Gz:=2080) (Iz:=2210) (Lz:=[(921326,7),(30583,7)]) (speedPick (marker5 tc957) oc957) (by decide +kernel) (bc z955 (bc z956 Nz)) (by decide +kernel)
lemma z958:V 55782363469 3223392325 qa35 9:=trC 0x68b20f59388330774c6d00d43045488ca70e7d28825c67c978d7d17c5 z957 (by decide +kernel)
lemma z959:V 52607368036 35690596 qa35 9:=trC 0x68b20f61388330774c6d02543045488ca70e1528825c67096cd611741645 z957 (by decide +kernel)
lemma z960:V 37980991778 3254882338 qa35 9:=trC 0x68c59460421030834b51350320f6478ca7d214270e5c67c97d15c178d7c5 z939 (by decide +kernel)
namespace Layer961
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 37)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 36))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 31)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 36)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn1 qn5 t=true) (y:treeOK qn1 qn5 u=true):
 treeOK qn1 qn5 (.bZ a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.bZ 111 (.bZ 37 (.leaf (17180000835,3,[514,576,131075, qn36])) (.bZ 74 (.leaf (17716871235,3,[131075,536870978, qn36])) (.leaf (17716783168,3,[43008,536903744,17179871296])))) (.bZ 148 (.leaf (17196779523,3,[131075,16779266,17179871233])) (.bZ 185 (.leaf (17314129984,3,[43008,134217792,134250496,17179871296])) (.leaf (25169952,3,[8388640,8392704])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn1 qn5 stg0=true:=by decide +kernel
def stg6:TreeB:=(.bZ 333 (.bZ 259 (.leaf (35786236194,6,[17039394,1073872898,1342210304,34628173856,34628476960])) (.bZ 296 (.leaf (51539650564,3,[43008, qn11,34359771140])) (.leaf (17716871235,3,[131075,536870978, qn36,17180000257])))) (.bZ 407 (.bZ 370 (.leaf (2193620992,3,[41943040,2155872256])) (.leaf (1074168066,4,[262146,294912,393218,1073872898]))) (.bZ 444 (.leaf (53688141828,3,[2148534272, qn11,36507222020])) (.leaf (53687222277,3,[2147614721,17179869189,36507222020])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg6:treeOK qn1 qn5 stg6=true:=by decide +kernel
def stg13:TreeB:=(.bZ 592 (.bZ 518 (.leaf (54223962180,3,[2684354624, qn24,36507222020])) (.bZ 555 (.leaf (53699678212,5,[2160070656,17188261892, qn25])) (.leaf (58054944788,5,[2153261056,17179871252,36507222020,40802713620])))) (.bZ 629 (.leaf (18387959873,4,[134217792,1207959552, qn36,17314086976])) (.bZ 666 (.leaf (17718968899,5,[514,131075,538968640, qn36,17716871747])) (.leaf (51564777508,5,[25169952,17188261892, qn43])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg13:treeOK qn1 qn5 stg13=true:=by decide +kernel
def stg19:TreeB:=(.bZ 814 (.bZ 740 (.leaf (17718968385,3,[2228225,538968128, qn36])) (.bZ 777 (.leaf (34486038562,6,[17039394,42012672,42283008,42414082,34368127008])) (.leaf (55771808077,6,[1476395264,2822783048,17179869253,36775657476,37849546757])))) (.bZ 888 (.bZ 851 (.leaf (51665713188,6,[41947136,42219520,58996768, qn11, qn43])) (.leaf (327455008,5,[33849344,41947136,276824096,310415616]))) (.bZ 925 (.leaf (1074168066,4,[262146,1073774848,1073872898,1073873154])) (.leaf (1074168066,3,[262146,294912,1073774848,1073872898])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg19:treeOK qn1 qn5 stg19=true:=by decide +kernel
def stg26:TreeB:=(.bZ 1073 (.bZ 999 (.leaf (17213564929,3,[33564672,33685505,17179871233])) (.bZ 1036 (.leaf (54305755212,7,[10489856,538968136,2162167816, qn24, qn25])) (.leaf (17750304832,3,[33564672,570425408,17179871296])))) (.bZ 1110 (.leaf (1208123650,4,[134217730,134250498,1073872898,1207992576])) (.bZ 1147 (.leaf (51539608164,4,[544,576, qn24,17179869760])) (.leaf (58590756956,5,[2689073224,17179869268,36507222020,40802713620])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg26:treeOK qn1 qn5 stg26=true:=by decide +kernel
def stg32:TreeB:=(.bZ 1295 (.bZ 1221 (.leaf (40890941602,5,[16777378,2152349698,36507222048,40802713760])) (.bZ 1258 (.leaf (55101810949,6,[1342210304,2152785920,17179871237,36775657476,37849546757])) (.leaf (64500207637,6,[8598392832,8598523905,12893491217,17179869205,34368126980])))) (.bZ 1369 (.bZ 1332 (.leaf (35702349858,5,[262178,1342210048,34628173856,34628476960])) (.leaf (56170163476,6,[43008,268469504,17179871252,17247021312,34628173828]))) (.bZ 1406 (.leaf (51917142276,6,[33597440,310415616,17221818372,34636562436])) (.leaf (52170855012,6,[10489856,564138592, qn24, qn43])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg32:treeOK qn1 qn5 stg32=true:=by decide +kernel
def stg39:TreeB:=(.bZ 1554 (.bZ 1480 (.leaf (17180000835,4,[514,131075, qn36,17180000259])) (.bZ 1517 (.leaf (52957483269,6,[1082331137,1342177536,17188327429,34636562436])) (.leaf (19009022787,6,[688128578,688171586,1073872899,1207992576,17179871297])))) (.bZ 1628 (.bZ 1591 (.leaf (54305755212,6,[10489856,2699038792, qn24, qn25])) (.leaf (17324576836,5,[8388612,10489856,136314944,144707584]))) (.bZ 1665 (.leaf (51917142276,6,[41990144,268468480,17221818372,34636562436])) (.leaf (53691287556,4,[2151680000, qn11,17184065536])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn1 qn5 stg39=true:=by decide +kernel
def stg46:TreeB:=(.bZ 1813 (.bZ 1739 (.leaf (19059048513,5,[268435456,1342308353,1879048256, qn36])) (.bZ 1776 (.leaf (53767000069,6,[8458240,2151694336,17179869189,17251176448, qn25])) (.leaf (19009022787,6,[17082882,671089216,1073872899,1207992576,17179871297])))) (.bZ 1887 (.bZ 1850 (.leaf (52563323748,6,[305152,688128608,956597088,17179871300,34628173860])) (.leaf (52170855012,7,[10489856,27267616,538968640, qn24, qn43]))) (.bZ 1924 (.leaf (56455332596,5,[553648864,17179869268,34359738404,38654705844])) (.leaf (19009022787,6,[305152,17039874,1073872899,1744864064,17179871297])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg46:treeOK qn1 qn5 stg46=true:=by decide +kernel
def stg53:TreeB:=(.bZ 2072 (.bZ 1998 (.leaf (58054944788,4,[2153261056,17179871252,21547722768,40802713620])) (.bZ 2035 (.leaf (52613480453,4,[1073872897,17179869189,17180000257])) (.leaf (51615305733,5,[8458240,17179869189,34368126980,51606716420])))) (.bZ 2109 (.leaf (22011838529,3,[4295098369,4831838272, qn36,22011838529])) (.bZ 2146 (.leaf (58590756956,4,[2689073224,17179869268,22083534936,40802713620])) (.leaf (40890941602,4,[16777378,2152349698,4383719554,40802713760])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg53:treeOK qn1 qn5 stg53=true:=by decide +kernel
def stg59:TreeB:=(.bZ 2294 (.bZ 2220 (.leaf (51665713188,6,[17039392,33826816,41947136, qn11, qn43])) (.bZ 2257 (.leaf (57243993365,6,[1342178560,17179869205,35702046725,38923142164])) (.leaf (52890374405,7,[8458240,1073938433,1342177536,17188327429,34636562436])))) (.bZ 2368 (.bZ 2331 (.leaf (51665713188,6,[17039392,41947136, qn11,17263759360, qn43])) (.leaf (54295265356,4,[536870984, qn24,17788043336,19935526984]))) (.bZ 2405 (.leaf (51573172228,3,[33564672, qn11,34393292804])) (.leaf (52076478564,4,[536871008, qn24,17716740160])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg59:treeOK qn1 qn5 stg59=true:=by decide +kernel
def stg66:TreeB:=(.bZ 2553 (.bZ 2479 (.leaf (51648673796,5,[41947136, qn11,34368126980,51606716420])) (.bZ 2516 (.leaf (54895198277,6,[2281717824,17179869253,36507222020,37581111301,37715181572])) (.leaf (17716783168,4,[43008,17179871296,17179879424])))) (.bZ 2590 (.leaf (34376712226,3,[196610,16777250,34359803936])) (.bZ 2627 (.leaf (54223962180,4,[2684354624, qn24,17716740160])) (.leaf (53801400324,6,[41947136,2186291200, qn11, qn25])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg66:treeOK qn1 qn5 stg66=true:=by decide +kernel
def stg72:TreeB:=(.bZ 2775 (.bZ 2701 (.leaf (56170163476,6,[268469504,17179871252,34628216836,38923142164])) (.bZ 2738 (.leaf (36528193570,4,[16777250,20971522,2151677954])) (.leaf (1090683138,4,[16809986,16908290,1073872898])))) (.bZ 2849 (.bZ 2812 (.leaf (1115857152,5,[8388608,8388608,41984000,1073774848,1115815936])) (.leaf (52957483269,5,[1073938433,17179869189,34636562436,34636632068,35710304516]))) (.bZ 2886 (.leaf (52078575684,3,[538968128, qn24,34361835524])) (.leaf (17180265026,4,[0,131650,262658,395266,17179871296])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg72:treeOK qn1 qn5 stg72=true:=by decide +kernel
def stg79:TreeB:=(.bZ 3034 (.bZ 2960 (.leaf (37938979106,7,[17039394,1342210304,3226615810,36775657504,36777009184])) (.bZ 2997 (.leaf (17316227136,5,[43008,136314944,136347648,17179871296,17314129984])) (.leaf (56455463671,6,[131075,553648866,17179869269,34913387238,38654705844])))) (.bZ 3071 (.leaf (53695692805,6,[8454144,8601601,2147500032,17179869189, qn25])) (.bZ 3108 (.leaf (52170855012,5,[10489856,555745888, qn24,17246982144, qn43])) (.leaf (51665713188,6,[17039392,33826816, qn11,17264027648, qn43])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn1 qn5 stg79=true:=by decide +kernel
def stg85:TreeB:=(.bZ 3256 (.bZ 3182 (.leaf (35794391330,6,[8458240,16777250,84086786,1073938434,34636562464])) (.bZ 3219 (.leaf (52154273861,6,[10686465,547426368,17179869253,34368126980])) (.leaf (53730093060,6,[41943040,43001856,2148532224, qn11, qn25])))) (.bZ 3330 (.bZ 3293 (.leaf (53801613317,6,[42160129,2186307584,17179871237, qn25,36549234692])) (.leaf (52187641924,6,[44054528,580915264,17179871300,34368126980]))) (.bZ 3367 (.leaf (54027921668,4,[1091584, qn11,19399714816,36775690500])) (.leaf (18262130949,4,[1082130692,1082261505,17179869189,18253742337])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg85:treeOK qn1 qn5 stg85=true:=by decide +kernel
def stg92:TreeB:=(.bZ 3515 (.bZ 3441 (.leaf (51581691909,6,[41953280,42074113,17179871237,34368126980])) (.bZ 3478 (.leaf (17347684416,5,[33597440,134217792,134250496,17179871296,17314129984])) (.leaf (53801400324,6,[41947136,2194683904, qn11, qn25])))) (.bZ 3589 (.bZ 3552 (.leaf (1074233602,5,[262146,294912,1073774848,1073938434,1074168066])) (.leaf (60666544231,6,[536871010,17179869253,34359738404,42949672996,42949804071]))) (.bZ 3626 (.leaf (51917142276,4,[33597440, qn11,17280579840,34636595460,34670120964])) (.leaf (54312190575,6,[16777762,536871496,2151825419,17179869253,36507222052])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg92:treeOK qn1 qn5 stg92=true:=by decide +kernel
def stg99:TreeB:=(.bZ 3774 (.bZ 3700 (.leaf (47337046178,4,[131074,16777378,34368127008,47253029024])) (.bZ 3737 (.leaf (35427496736,7,[33857536,44044288,690225696,958694176,34636562464])) (.leaf (53801400324,4,[2186291200, qn11,17285789696, qn25,36549169156])))) (.bZ 3848 (.bZ 3811 (.leaf (53636891495,6,[687866466,1476395264,17179869253,34628173860,35702046759])) (.leaf (53801400324,7,[34613248,41947136,2194673664, qn11, qn25]))) (.bZ 3885 (.leaf (21559126163,5,[131075,272384,17039490,17179871249,17264158723])) (.leaf (36603908130,4,[16777250,88297474,2151890946,36515680288])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg99:treeOK qn1 qn5 stg99=true:=by decide +kernel
def tc961:TreeB:=(.bZ 1961 (.bZ 962 (.bZ 481 (.bZ 222 stg0 stg6) (.bZ 703 stg13 stg19)) (.bZ 1443 (.bZ 1184 stg26 stg32) (.bZ 1702 stg39 stg46))) (.bZ 2923 (.bZ 2442 (.bZ 2183 stg53 stg59) (.bZ 2664 stg66 stg72)) (.bZ 3404 (.bZ 3145 stg79 stg85) (.bZ 3663 stg92 stg99))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc961:treeOK qn1 qn5 tc961=true:=(joinTree (a:=1961) (joinTree (a:=962) (joinTree (a:=481) (joinTree (a:=222) ostg0 ostg6) (joinTree (a:=703) ostg13 ostg19)) (joinTree (a:=1443) (joinTree (a:=1184) ostg26 ostg32) (joinTree (a:=1702) ostg39 ostg46))) (joinTree (a:=2923) (joinTree (a:=2442) (joinTree (a:=2183) ostg53 ostg59) (joinTree (a:=2664) ostg66 ostg72)) (joinTree (a:=3404) (joinTree (a:=3145) ostg79 ostg85) (joinTree (a:=3663) ostg92 ostg99))))
abbrev coreR:List St:=(((mkInpwA qn1 qn5 [(55118850343,9),(53818652711,10),(53008120103,10),(53647446887,10),(55782363469,10),(52607368036,10),(37980991778,10)] qa35).sublists.filter (okRoot qn62 qn9 2443359172836 13)).map (fun l=>⟨0,Nat.sub 2443359172836 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn1 qn62 qn9 12)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc961 (marker5 tc961)) qn1 qn5 52577067784 qn62 qn9 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 3).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece3:((kidsR.drop 3).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece4:((kidsR.drop 4).take 5).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece9:((kidsR.drop 9).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece10:((kidsR.drop 10).take 6).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece16:((kidsR.drop 16).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece17:((kidsR.drop 17).take 1).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece18:((kidsR.drop 18).take 2).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece20:((kidsR.drop 20).take 5).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece25:(kidsR.drop 25).all (funR 12)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 13)=true:=expandV (speedB tc961 (marker5 tc961)) qn1 qn5 52577067784 qn62 qn9 10 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 12) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=3) piece3 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=4) piece4 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=9) piece9 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=10) piece10 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=16) piece16 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=17) piece17 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=18) piece18 (glueSlice (xs:=kidsR) (p:=funR 12) (d:=20) piece20 piece25)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z961:V qn1 qn5 qa35 13:=ePX (Q:=qn5) (M:=qn1) (A:=qa35) (K:=13) (Tz:=qn5) (Uz:=52577067784) (mQ:=qn62) (Gz:=qn9) (Iz:=2443359172836) (Lz:=[(55118850343,9),(53818652711,10),(53008120103,10),(53647446887,10),(55782363469,10),(52607368036,10),(37980991778,10)]) (speedPick (marker5 tc961) oc961) (by decide +kernel) (bc z943 (bc z944 (bc z949 (bc z954 (bc z958 (bc z959 (bc z960 Nz))))))) wholer
end Layer961
open Layer961 (z961)
lemma z962:V qn1 6661853679 (inpA 3063) 13:=trC 0x59b89729970912340d5de8c42ca5dc14745644e8552d35d08cc5da4e41c65dd0434584d278f1c229f86185484810b845 z961 (by decide +kernel)
lemma sol3063:root 3063:=killP (Ms:=qn1) (Ks:=13) (by decide +kernel) z962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute gMF 13:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 Nz)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125334__k14_aux
namespace PEqualNP.Outside.V_meta_125334__k14_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[6,5]⟩,⟨.or,[4,7]⟩,⟨.or,[1,9]⟩,⟨.or,[12,14]⟩,⟨.and,[15,13]⟩,⟨.and,[6,1]⟩,⟨.not,[10]⟩,⟨.not,[7]⟩,⟨.and,[18,0]⟩,⟨.or,[20,8]⟩,⟨.and,[19,2]⟩,⟨.or,[22,16]⟩,⟨.or,[21,23]⟩,⟨.or,[17,24]⟩],25⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤14 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6661853679 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125334__k14_aux
theorem PEqualNP.Outside.V_meta_125334__k14:((∃ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C) ∧
(∀ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C →
  14 ≤ C.size)):=by
  refine ⟨PEqualNP.Outside.V_meta_125334__k14_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125334__k14_aux.lower PEqualNP.Outside.V_meta_125334__k14_aux.all13 C hf rb hr
