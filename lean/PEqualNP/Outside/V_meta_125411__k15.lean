import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125411__k15_aux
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
def gTF:ℕ:=12425954474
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
lemma hGOAL_eq:enc (allCells.map (fun p => (12425954474:ℕ).testBit (6 * p.1.val + p.2.val))) = gTF:=by decide +kernel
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
abbrev root (a:Nat):=RootFree gMF (inpA a) 14 (inpA a)
def cases935:List Nat:=[2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈cases935,root a):SubRefute gMF 14:=
 subRefute_of_all (coverTop (masks:=cases935) (by decide +kernel) ha)
theorem refute_core (main_refute:SubRefute gMF 14) (C:Circuit) (hF:∀ g ∈ C.gates, okGateN g) (hs:C.size ≤ 14)
    (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6) => (12425954474:ℕ).testBit (6 * u.val + v.val)) C):False:=by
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
theorem lower (main_refute:SubRefute gMF 14) (C:Circuit) (hf:FanInTwo C)
    (_:NestedCover.ReadsBack 12 C)
    (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
      (12425954474:ℕ).testBit (6 * u.val + v.val)) C):15 ≤ C.size:=by
  by_contra h
  exact PEqualNP.Outside.V_meta_125411__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125411__k15_aux
namespace PEqualNP.Outside.V_meta_125411__k15_aux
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
def Y (j:Nat):Nat:=12425954474+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& gMF=gTF) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [hCELL_def,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y%68719476736=12425954474 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j<2^d, y%(68719476736*2^d)=12425954474+68719476736*j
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
end PEqualNP.Outside.V_meta_125411__k15_aux
namespace PEqualNP.Outside.V_meta_125411__k15_aux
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
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬liveTrace (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vkill (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>isFlatOn m w=true)).card)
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
end PEqualNP.Outside.V_meta_125411__k15_aux
namespace PEqualNP.Outside.V_meta_125411__k15_aux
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
end PEqualNP.Outside.V_meta_125411__k15_aux
namespace PEqualNP.Outside.V_meta_125411__k15_aux
abbrev CellC:= Nat × Nat × Nat
def chkC (d:Nat) (U:List Nat) (b:CellC):Bool:=
 (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
 decide (14≤b.2.2+(U.toFinset.filter (fun w=>isFlatOn b.1 w=true)).card)
abbrev qa0:List Nat:=[15,240,3840,61440,4369,17476,34952]
abbrev qa1:List Nat:=[7,56,448,3584,585,2340]
abbrev qa2:List Nat:=[15,240,3840,61440,4369,8738,34952]
abbrev qa3:List Nat:=[31,992,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa4:List Nat:=[31,31744,1015808,33825,67650,270600,541200]
abbrev qa5:List Nat:=[240,3840,61440,8738,17476,34952]
abbrev qa6:List Nat:=[15,240,3840,273,1092,2184]
abbrev qa7:List Nat:=[31,992,31744,1015808,33825,135300,270600,541200]
abbrev qa8:List Nat:=[7,56,448,73,292]
abbrev qa9:List Nat:=[7,448,3584,585,1170]
abbrev qa10:List Nat:=[15,3840,61440,4369,8738,17476]
abbrev qa11:List Nat:=[15,240,3840,4369,8738,34952]
abbrev qa12:List Nat:=[15,240,3840,273,546,2184]
abbrev qa13:List Nat:=[992,31744,1015808,32505856,1040187392,69273666,138547332,277094664,554189328]
abbrev qa14:List Nat:=[15,3840,61440,4369,8738,34952]
abbrev qa15:List Nat:=[31,992,31744,1015808,33825,67650,270600,541200]
abbrev qa16:List Nat:=[15,3840,61440,4369,17476,34952]
abbrev qa17:List Nat:=[7,56,73,292]
abbrev qa18:List Nat:=[15,240,61440,983040,69905,279620,559240]
abbrev qa19:List Nat:=[240,3840,61440,983040,139810,279620,559240]
abbrev qa20:List Nat:=[15,240,3840,983040,69905,139810,559240]
abbrev qa21:List Nat:=[992,31744,1015808,33825,135300,270600,541200]
abbrev qa22:List Nat:=[15,240,61440,4369,8738,34952]
abbrev qa23:List Nat:=[31,992,31744,1015808,32505856,2164802,4329604,8659208,17318416]
abbrev qa24:List Nat:=[15,240,3840,61440,8738,17476,34952]
abbrev qa25:List Nat:=[7,56,3584,585,2340]
abbrev qa26:List Nat:=[31,992,31744,1015808,33825,67650,135300,541200]
abbrev qa27:List Nat:=[7,56,448,3584,1170,2340]
abbrev qa28:List Nat:=[15,3840,61440,983040,69905,139810,279620]
abbrev qa29:List Nat:=[7,56,448,73,146]
abbrev qa30:List Nat:=[240,3840,61440,4369,8738,34952]
abbrev qa31:List Nat:=[7,56,448,146,292]
abbrev qa32:List Nat:=[7,448,73,146]
abbrev qa33:List Nat:=[7,56,448,585,2340]
abbrev qa34:List Nat:=[992,31744,1057,2114,4228,16912]
abbrev qa35:List Nat:=[63,4032,258048,16515072,266305,1065220,2130440,4260880,8521760]
abbrev qa36:List Nat:=[15,240,3840,61440,983040,69905,279620,559240]
abbrev qa37:List Nat:=[31,31744,1015808,32505856,1082401,2164802,4329604,17318416]
abbrev qa38:List Nat:=[63,4032,258048,1056964608,17043521,68174084,136348168,272696336,545392672]
abbrev qa39:List Nat:=[31,992,31744,1057,4228,8456,16912]
abbrev qa40:List Nat:=[15,240,3840,546,1092,2184]
abbrev qa41:List Nat:=[7,56,73,146]
abbrev qa42:List Nat:=[56,448,146,292]
abbrev qa43:List Nat:=[15,3840,273,546,1092]
abbrev qa44:List Nat:=[4032,258048,16515072,266305,532610,1065220,2130440,8521760]
abbrev qa45:List Nat:=[56,448,3584,1170,2340]
abbrev qa46:List Nat:=[31,992,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa47:List Nat:=[31,992,31744,1015808,2164802,4329604,8659208,17318416]
abbrev qa48:List Nat:=[992,31744,1015808,33825,67650,270600,541200]
abbrev qa49:List Nat:=[56,448,73,146]
abbrev qa50:List Nat:=[7,56,448,585,1170]
abbrev qa51:List Nat:=[31,31744,1015808,32505856,1082401,2164802,8659208,17318416]
abbrev qa52:List Nat:=[31,31744,1015808,67650,135300,270600,541200]
abbrev qa53:List Nat:=[992,31744,1015808,33825,67650,135300,541200]
abbrev qa54:List Nat:=[31,992,31744,1015808,32505856,34636833,69273666,277094664,554189328]
abbrev qa55:List Nat:=[15,240,3840,61440,69905,139810,559240]
abbrev qa56:List Nat:=[7,448,3584,1170,2340]
abbrev qa57:List Nat:=[7,56,3584,28672,4681,18724]
abbrev qa58:List Nat:=[31,31744,1015808,33825,67650,135300,541200]
abbrev qa59:List Nat:=[15,3840,61440,983040,69905,139810,559240]
abbrev qa60:List Nat:=[7,448,3584,585,2340]
abbrev qa61:List Nat:=[56,448,3584,585,1170]
abbrev qa62:List Nat:=[31,992,31744,33825,67650,270600,541200]
abbrev qa63:List Nat:=[31,992,31744,32505856,1082401,4329604,8659208,17318416]
abbrev qa64:List Nat:=[240,3840,273,546,2184]
abbrev qa65:List Nat:=[15,240,3840,4369,8738,17476]
abbrev qa66:List Nat:=[31,992,31744,32505856,1082401,2164802,4329604,8659208]
abbrev qa67:List Nat:=[31,992,31744,32505856,1040187392,34636833,69273666,138547332,277094664]
abbrev qa68:List Nat:=[15,240,3840,273,546,1092]
abbrev qa69:List Nat:=[56,448,73,292]
abbrev qa70:List Nat:=[7,448,3584,28672,4681,9362]
abbrev qa71:List Nat:=[31,992,31744,33825,135300,270600,541200]
abbrev qa72:List Nat:=[992,31744,1057,2114,4228,8456]
abbrev qa73:List Nat:=[31,992,31744,32505856,1082401,2164802,4329604,17318416]
abbrev qa74:List Nat:=[7,56,448,1170,2340]
abbrev qa75:List Nat:=[3,12,48,21]
abbrev qa76:List Nat:=[15,240,3840,61440,4369,8738,17476]
abbrev qa77:List Nat:=[7,56,448,3584,28672,4681,18724]
abbrev qa78:List Nat:=[15,240,3840,4369,17476,34952]
abbrev qa79:List Nat:=[240,3840,546,1092,2184]
abbrev qa80:List Nat:=[7,56,448,28672,4681,18724]
abbrev qa81:List Nat:=[15,240,61440,4369,17476,34952]
abbrev qa82:List Nat:=[15,240,61440,8738,17476,34952]
abbrev qa83:List Nat:=[15,240,273,546,2184]
abbrev qa84:List Nat:=[240,3840,273,1092,2184]
abbrev qa85:List Nat:=[7,56,448,73,146,292]
abbrev qn0:Nat:=1048575
abbrev qn1:Nat:=33554431
abbrev qn2:Nat:=8521760
abbrev qn3:Nat:=34359738367
abbrev qn4:Nat:=12084314
abbrev qn5:Nat:=34905131040
abbrev qn6:Nat:=9223372036854775807
abbrev qn7:Nat:=2233928386592
abbrev qn8:Nat:=545392672
abbrev qn9:Nat:=4294967295
abbrev qn10:Nat:=1152921504606846975
abbrev qn11:Nat:=1056964608
abbrev qn12:Nat:=67645734912
abbrev qn13:Nat:=1090785345
abbrev qn14:Nat:=2181570690
abbrev qn15:Nat:=4363141380
abbrev qn16:Nat:=8726282760
abbrev qn17:Nat:=17452565520
abbrev qn18:Nat:=68719476799
abbrev qn19:Nat:=137438957504
abbrev qn20:Nat:=274878164992
abbrev qn21:Nat:=549772328960
abbrev qn22:Nat:=1100568592384
abbrev qn23:Nat:=2266668990464
abbrev qn24:Nat:=68719476735
abbrev qn25:Nat:=69810262081
abbrev qn26:Nat:=139620524162
abbrev qn27:Nat:=279241048324
abbrev qn28:Nat:=558482096648
abbrev qn29:Nat:=1116964193296
abbrev qn30:Nat:=1073741823
abbrev qn31:Nat:=18446744073709551615
abbrev qn32:Nat:=633825300114114700748351602687
abbrev qn33:Nat:=2475880078570760549798248447
abbrev qn34:Nat:=79228162514264337593543950335
abbrev qn35:Nat:=585610922974906400
abbrev qn36:Nat:=1267650600228229401496703205375
abbrev qn37:Nat:=36028797018963967
abbrev qn38:Nat:=22835963083295358096932575511191922182123945983
abbrev qn39:Nat:=142971416741920
abbrev qn40:Nat:=1427247692705959881058285969449495136382746623
abbrev qn41:Nat:=91343852333181432387730302044767688728495783935
abbrev qn42:Nat:=22300745198530623141535718272648361505980415
abbrev qn43:Nat:=11150372599265311570767859136324180752990207
abbrev qn44:Nat:=822752278660603021077484591278675252491367932816789931674304511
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
 (hb:bank gMF z 14):root a:=rootFree_of_subRefuteFrom _ (subRefuteFrom_mono hh hb)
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
abbrev us2047:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn25, qn26, qn27, qn28, qn29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0:V 15 9 [12,5] 3:=ePV (Q:=9) (M:=15) (A:=[12,5]) (K:=3) (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1:V 325 257 qa49 3:=trC 0x82204183 z0 (by decide +kernel)
lemma z2:V 54 34 qa49 3:=trC 0x82081144103 z0 (by decide +kernel)
lemma z3:V 390 258 qa49 3:=trC 0x820812041c3 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4:V 511 299 qa49 7:=ePV (Q:=299) (M:=511) (A:=qa49) (K:=7) (Tz:=299) (Uz:=212) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(325,4),(54,4),(390,4)]) (by decide +kernel) (bc z1 (bc z2 (bc z3 Nz))) (by decide +kernel)
lemma z5:V 2405778063360 206703951872 us2047 7:=trC 0xa439429017496486075c64c5484 z4 (by decide +kernel)
lemma z6:V 3849244901376 1649814798336 us2047 7:=trC 0xa43a029c17497086c75c6585544 z4 (by decide +kernel)
lemma z7:V 2611987611648 412929228800 us2047 7:=trC 0xa439429815c94c8507746645684 z4 (by decide +kernel)
lemma z8:V 2543241396261 344201363488 us2047 7:=trC 0xa43902981149988a47746605684 z4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9:V 15 9 [3,5] 3:=ePV (Q:=9) (M:=15) (A:=[3,5]) (K:=3) (Tz:=9) (Uz:=6) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z10:V 325 257 qa41 3:=trC 0x204183182 z9 (by decide +kernel)
lemma z11:V 390 258 qa41 3:=trC 0x2041c31c21c1 z9 (by decide +kernel)
lemma z12:V 432 272 qa41 3:=trC 0x2041c3142101 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13:V 511 275 qa41 7:=ePV (Q:=275) (M:=511) (A:=qa41) (K:=7) (Tz:=275) (Uz:=236) (mQ:=qn0) (Gz:=133152) (Iz:=145635) (Lz:=[(325,4),(390,4),(432,4)]) (by decide +kernel) (bc z10 (bc z11 (bc z12 Nz))) (by decide +kernel)
lemma z14:V 3435974044800 2199023322240 us2047 7:=trC 0xa49947a084463444052c3a01282 z13 (by decide +kernel)
lemma z15:V 2442762651840 2202244481152 us2047 7:=trC 0xa499079482c69049458c37817c2 z13 (by decide +kernel)
lemma z16:V 360 96 qa32 3:=trC 0x144143202181 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z17:V 63 30 [3,48,21] 4:=ePV (Q:=30) (M:=63) (A:=[3,48,21]) (K:=4) (Tz:=30) (Uz:=33) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z18:V 438 180 qa32 4:=trC 0x1442060821031c51c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19:V 511 245 qa32 7:=ePV (Q:=245) (M:=511) (A:=qa32) (K:=7) (Tz:=245) (Uz:=266) (mQ:=262143) (Gz:=2080) (Iz:=2211) (Lz:=[(360,4),(438,5)]) (by decide +kernel) (bc z16 (bc z18 Nz)) (by decide +kernel)
lemma z20:V 2442771824640 2339692085248 us2047 7:=trC 0xa469049455c34814c28c97877c8 z19 (by decide +kernel)
lemma z21:V 2861521961001 2277406408744 us2047 7:=trC 0xa469c4905a439c19c28c9847788 z19 (by decide +kernel)
lemma z22:V 2442762649635 2270963957794 us2047 7:=trC 0xa46944905a430418c97c7788 z19 (by decide +kernel)
lemma z23:V 360 96 qa41 3:=trC 0x202181144143 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z24:V 511 98 qa41 7:=ePV (Q:=98) (M:=511) (A:=qa41) (K:=7) (Tz:=98) (Uz:=413) (mQ:=262143) (Gz:=32) (Iz:=35) (Lz:=[(360,4)]) (by decide +kernel) (bc z23 Nz) (by decide +kernel)
lemma z25:V 3849230450688 550292750336 us2047 7:=trC 0xa49a089c77467056c44434023c1 z24 (by decide +kernel)
lemma z26:V 3909359763456 1108638433280 us2047 7:=trC 0xa499c8a077466c57048c3842881 z24 (by decide +kernel)
lemma z27:V 3368076644352 69256413184 us2047 7:=trC 0xa49a08907746705604443402301 z24 (by decide +kernel)
lemma z28:V 3436812902400 137975889920 us2047 7:=trC 0xa49a08947746705644443402341 z24 (by decide +kernel)
lemma z29:V 3573426425088 274886296576 us2047 7:=trC 0xa49a089875c65855042c3282a41 z24 (by decide +kernel)
lemma z30:V 365 297 qa9 4:=trC 0x144086202005181 z17 (by decide +kernel)
lemma z31:V 2920 808 qa9 4:=trC 0x1442c62022c3245181 z17 (by decide +kernel)
lemma z32:V 3504 1328 qa9 4:=trC 0x1442c62021032851c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z33:V 4095 1849 qa9 8:=ePV (Q:=1849) (M:=4095) (A:=qa9) (K:=8) (Tz:=1849) (Uz:=2246) (mQ:=qn3) (Gz:=133152) (Iz:=145635) (Lz:=[(365,5),(2920,5),(3504,5)]) (by decide +kernel) (bc z30 (bc z31 (bc z32 Nz))) (by decide +kernel)
lemma z34:V 2932019825280 2897492312192 us2047 8:=trC 0xa462c38cc7499c524284b6c89446c17ca647 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z35:V 4095 1862 qa9 7:=ePV (Q:=1862) (M:=4095) (A:=qa9) (K:=7) (Tz:=1862) (Uz:=2233) (mQ:=qn24) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z36:V 723899 198922 qa28 7:=trC 0x1c64cc0c34c910440a4c71c544b408 z35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z37:V 4095 1798 qa9 7:=ePV (Q:=1798) (M:=4095) (A:=qa9) (K:=7) (Tz:=1798) (Uz:=2297) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z38:V 905437 360460 qa28 7:=trC 0x1c64cc3c90c310440a30730548b388302 z37 (by decide +kernel)
lemma z39:V 978656 429056 qa28 7:=trC 0x1c64cc3c94c31c444a34744134548b388482 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40:V 511 326 qa32 4:=ePV (Q:=326) (M:=511) (A:=qa32) (K:=4) (Tz:=326) (Uz:=185) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z41:V 3003 2314 qa10 4:=trC 0x1c60c32c91042c71c5248 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z42:V 511 262 qa32 4:=ePV (Q:=262) (M:=511) (A:=qa32) (K:=4) (Tz:=262) (Uz:=249) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z43:V 53469 32780 qa10 4:=trC 0x1c63c90c3104307305388302 z42 (by decide +kernel)
lemma z44:V 61152 35840 qa10 4:=trC 0x1c63c92c31c4347241345388282 z42 (by decide +kernel)
lemma z45:V 511 326 qa9 4:=trC 0x0 z40 (by decide +kernel)
lemma z46:V 3647 2054 qa9 4:=trC 0x2c9247288 z42 (by decide +kernel)
lemma z47:V 4088 2368 qa9 4:=trC 0x2c92c31042871c1248282 z42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48:V 4095 2374 qa9 6:=ePV (Q:=2374) (M:=4095) (A:=qa9) (K:=6) (Tz:=2374) (Uz:=1721) (mQ:=qn3) (Gz:=133152) (Iz:=137313) (Lz:=[(511,5),(3647,5),(4088,5)]) (by decide +kernel) (bc z45 (bc z46 (bc z47 Nz))) (by decide +kernel)
lemma z49:V 48059 35082 qa10 6:=trC 0x1c63cc0c33c910430a3c71c534b308 z48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z50:V 65535 36110 qa10 8:=ePV (Q:=36110) (M:=65535) (A:=qa10) (K:=8) (Tz:=36110) (Uz:=29425) (mQ:=qn6) (Gz:=qn2) (Iz:=8796387) (Lz:=[(3003,5),(53469,5),(61152,5),(48059,7)]) (by decide +kernel) (bc z41 (bc z43 (bc z44 (bc z49 Nz)))) (by decide +kernel)
lemma z51:V 65535 36110 qa28 8:=trC 0x0 z50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z52:V qn0 494862 qa28 10:=ePV (Q:=494862) (M:=qn0) (A:=qa28) (K:=10) (Tz:=494862) (Uz:=553713) (mQ:=qn36) (Gz:=qn2) (Iz:=8792226) (Lz:=[(723899,8),(905437,8),(978656,8),(65535,9)]) (by decide +kernel) (bc z36 (bc z38 (bc z39 (bc z51 Nz)))) (by decide +kernel)
lemma z53:V 3001841090603 12358778922 us2047 10:=trC 0xa488d47501445cc90579160d4899467d264e8ca9c78536cf94354b z52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047:root 2047:=extension 2047 6 us2047 (fun w:Nat=>if w=qn13 then qn25 else if w=qn14 then qn26 else if w=qn15 then qn27 else if w=qn16 then qn28 else if w=qn17 then qn29 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405778063360,206703951872,7),(3849244901376,1649814798336,7),(2611987611648,412929228800,7),(2543241396261,344201363488,7),(3435974044800,2199023322240,7),(2442762651840,2202244481152,7),(2442771824640,2339692085248,7),(2861521961001,2277406408744,7),(2442762649635,2270963957794,7),(3849230450688,550292750336,7),(3909359763456,1108638433280,7),(3368076644352,69256413184,7),(3436812902400,137975889920,7),(3573426425088,274886296576,7),(2932019825280,2897492312192,8),(3001841090603,12358778922,10)]) (by decide +kernel) (bc z5 (bc z6 (bc z7 (bc z8 (bc z14 (bc z15 (bc z20 (bc z21 (bc z22 (bc z25 (bc z26 (bc z27 (bc z28 (bc z29 (bc z34 (bc z53 Nz)))))))))))))))))
abbrev us3071:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn25, qn26, qn27, qn28, qn7]
lemma z54:V 3368076644352 69256413184 us3071 7:=trC 0xa09a48907406445304703742601 z24 (by decide +kernel)
lemma z55:V 3849244901376 1100058984448 us3071 7:=trC 0xa099c7a487066c47455835415c2 z13 (by decide +kernel)
lemma z56:V 1814623684224 1660004861056 us3071 7:=trC 0xa069449c52831c12428897c7848 z19 (by decide +kernel)
lemma z57:V 3489661132800 2201170804736 us3071 7:=trC 0xa09948a474063454448837c28c1 z24 (by decide +kernel)
lemma z58:V 3435974044800 2336462275712 us3071 7:=trC 0xa03a429414094483472862c5444 z4 (by decide +kernel)
lemma z59:V 3574285418548 3574016835616 us3071 8:=trC 0xa0610370c40998598268b388a44a0174a447 z33 (by decide +kernel)
lemma z60:V 3436812902400 137975889920 us3071 7:=trC 0xa09a48947406445344703742641 z24 (by decide +kernel)
lemma z61:V 3573426425088 274886296576 us3071 7:=trC 0xa09a489872862c5a045835c2501 z24 (by decide +kernel)
lemma z62:V 3419880554496 1100594020352 us3071 7:=trC 0xa09a479088868c47855835c1482 z13 (by decide +kernel)
lemma z63:V 1814630498304 1110251143168 us3071 7:=trC 0xa099479c85864c45458837c1842 z13 (by decide +kernel)
lemma z64:V 1924615112448 549822923776 us3071 7:=trC 0xa099889c7286a052447036826c1 z24 (by decide +kernel)
lemma z65:V 3574298836992 1100123996160 us3071 7:=trC 0xa09987a485865045c5703681742 z13 (by decide +kernel)
lemma z66:V 1744830464025 1109175304200 us3071 7:=trC 0xa099079c8106004005883781842 z13 (by decide +kernel)
lemma z67:V 2920 2656 qa50 4:=trC 0x2c42062022431852c1 z17 (by decide +kernel)
lemma z68:V 3126 3106 qa50 4:=trC 0x2c4086082283285281 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z69:V 4095 3682 qa50 8:=ePV (Q:=3682) (M:=4095) (A:=qa50) (K:=8) (Tz:=3682) (Uz:=413) (mQ:=qn24) (Gz:=2080) (Iz:=2275) (Lz:=[(2920,5),(3126,5)]) (by decide +kernel) (bc z67 (bc z68 Nz)) (by decide +kernel)
lemma z70:V 1305675116563 1305670385666 us3071 8:=trC 0xa0c10358940690a48730494b4c8345 z69 (by decide +kernel)
lemma z71:V 3490499993600 3438658256896 us3071 8:=trC 0xa0c70388940694a6417c7344a4b7428c8445 z69 (by decide +kernel)
lemma z72:V 4095 157 qa80 7:=trC 0x28604c1c910304410a1c7281 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z73:V 32767 4253 qa80 8:=ePV (Q:=4253) (M:=32767) (A:=qa80) (K:=8) (Tz:=4253) (Uz:=28514) (mQ:=18014398509481983) (Gz:=32) (Iz:=32) (Lz:=[(4095,8)]) (by decide +kernel) (bc z72 Nz) (by decide +kernel)
lemma z74:V 978670 132202 qa20 8:=trC 0x38b48e0823881853cc4cf0c33c94c648a44d0c14874c4 z73 (by decide +kernel)
lemma z75:V 61166 1130 qa11 7:=trC 0x38608c2891833c43ca1c134504b3c8382 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z76:V 65535 1130 qa11 8:=ePV (Q:=1130) (M:=65535) (A:=qa11) (K:=8) (Tz:=1130) (Uz:=64405) (mQ:=qn37) (Gz:=32) (Iz:=32) (Lz:=[(61166,8)]) (by decide +kernel) (bc z75 Nz) (by decide +kernel)
lemma z77:V 65535 1130 qa20 8:=trC 0x0 z76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z78:V 15 6 [3,12,5] 3:=ePV (Q:=6) (M:=15) (A:=[3,12,5]) (K:=3) (Tz:=6) (Uz:=9) (mQ:=15) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z79:V 1360 320 qa12 3:=trC 0x284182203101 z78 (by decide +kernel)
lemma z80:V 102 66 qa12 3:=trC 0x84182183141 z78 (by decide +kernel)
lemma z81:V 204 72 qa12 3:=trC 0x841821c1 z78 (by decide +kernel)
lemma z82:V 360 96 qa29 3:=trC 0x204142183201 z78 (by decide +kernel)
lemma z83:V 54 34 qa29 3:=trC 0x84142143101 z78 (by decide +kernel)
lemma z84:V 432 160 qa29 3:=trC 0x2041421c3101 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z85:V 511 226 qa29 6:=ePV (Q:=226) (M:=511) (A:=qa29) (K:=6) (Tz:=226) (Uz:=285) (mQ:=qn0) (Gz:=133152) (Iz:=141474) (Lz:=[(360,4),(54,4),(432,4)]) (by decide +kernel) (bc z82 (bc z83 (bc z84 Nz))) (by decide +kernel)
lemma z86:V 1911 834 qa12 6:=trC 0x289186287104248285 z85 (by decide +kernel)
lemma z87:V 3822 586 qa12 6:=trC 0x2832891862c10c71c4242248245 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z88:V 4095 842 qa12 8:=ePV (Q:=842) (M:=4095) (A:=qa12) (K:=8) (Tz:=842) (Uz:=3253) (mQ:=qn3) (Gz:=qn8) (Iz:=562448676) (Lz:=[(1360,4),(102,4),(204,4),(1911,7),(3822,7)]) (by decide +kernel) (bc z79 (bc z80 (bc z81 (bc z86 (bc z87 Nz))))) (by decide +kernel)
lemma z89:V 61695 12362 qa22 8:=trC 0x38b3093cc34a z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z90:V 65535 12362 qa22 8:=ePV (Q:=12362) (M:=65535) (A:=qa22) (K:=8) (Tz:=12362) (Uz:=53173) (mQ:=qn37) (Gz:=32) (Iz:=31) (Lz:=[(61695,9)]) (by decide +kernel) (bc z89 Nz) (by decide +kernel)
lemma z91:V 1048335 197642 qa20 8:=trC 0x38b48f48730940d4053cc4d04c834a44e446 z90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z92:V 4095 532 qa25 6:=ePV (Q:=532) (M:=4095) (A:=qa25) (K:=6) (Tz:=532) (Uz:=3563) (mQ:=134217727) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z93:V 905437 65608 qa20 6:=trC 0x38808248b18530740a3043c93034cc386 z92 (by decide +kernel)
lemma z94:V 4088 304 qa50 4:=trC 0x2c62c3244241285282 z42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z95:V 4095 306 qa50 6:=ePV (Q:=306) (M:=4095) (A:=qa50) (K:=6) (Tz:=306) (Uz:=3789) (mQ:=qn9) (Gz:=32) (Iz:=33) (Lz:=[(4088,5)]) (by decide +kernel) (bc z94 Nz) (by decide +kernel)
lemma z96:V 30583 1122 qa20 6:=trC 0x38c28918630a28710434b308345 z95 (by decide +kernel)
lemma z97:V 56797 4168 qa22 6:=trC 0x28808238b18520730a2042c92c33cc386 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z98:V 4095 541 qa25 6:=ePV (Q:=541) (M:=4095) (A:=qa25) (K:=6) (Tz:=541) (Uz:=3554) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z99:V 61166 8298 qa22 6:=trC 0x28838b0821852c93cc0c338624734a0c1384 z98 (by decide +kernel)
lemma z100:V 30583 12386 qa22 6:=trC 0x28808b38218500c30318624738a341384 z98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z101:V 65535 12394 qa22 8:=ePV (Q:=12394) (M:=65535) (A:=qa22) (K:=8) (Tz:=12394) (Uz:=53141) (mQ:=qn10) (Gz:=133152) (Iz:=137313) (Lz:=[(56797,7),(61166,7),(30583,7)]) (by decide +kernel) (bc z97 (bc z99 (bc z100 Nz))) (by decide +kernel)
lemma z102:V 1044735 196714 qa20 8:=trC 0x38b48f30940d3cc4d034a44e z101 (by decide +kernel)
lemma z103:V 489328 197728 qa20 7:=trC 0x38648c28918330440a28710134544b408382 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z104:V qn0 197738 qa20 10:=ePV (Q:=197738) (M:=qn0) (A:=qa20) (K:=10) (Tz:=197738) (Uz:=850837) (mQ:=qn33) (Gz:=qn7) (Iz:=2372492204129) (Lz:=[(978670,9),(65535,9),(1048335,9),(905437,7),(30583,7),(1044735,9),(489328,8)]) (by decide +kernel) (bc z74 (bc z77 (bc z91 (bc z93 (bc z96 (bc z102 (bc z103 Nz))))))) (by decide +kernel)
lemma z105:V 3559454358771 3221292194 us3071 10:=trC 0xa0f10389340b40790d791909785a501448d444c44894e7d294a7c6 z104 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071:root 3071:=extension 3071 6 us3071 (fun w:Nat=>if w=qn13 then qn25 else if w=qn14 then qn26 else if w=qn15 then qn27 else if w=qn16 then qn28 else if w=qn5 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3368076644352,69256413184,7),(3849244901376,1100058984448,7),(1814623684224,1660004861056,7),(3489661132800,2201170804736,7),(3435974044800,2336462275712,7),(3574285418548,3574016835616,8),(3436812902400,137975889920,7),(3573426425088,274886296576,7),(3419880554496,1100594020352,7),(1814630498304,1110251143168,7),(1924615112448,549822923776,7),(3574298836992,1100123996160,7),(1744830464025,1109175304200,7),(1305675116563,1305670385666,8),(3490499993600,3438658256896,8),(3559454358771,3221292194,10)]) (by decide +kernel) (bc z54 (bc z55 (bc z56 (bc z57 (bc z58 (bc z59 (bc z60 (bc z61 (bc z62 (bc z63 (bc z64 (bc z65 (bc z66 (bc z70 (bc z71 (bc z105 Nz)))))))))))))))))
abbrev us3583:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn25, qn26, qn27, qn29, qn7]
lemma z106:V 962311225344 137508159488 us3583 7:=trC 0x9c99889475465054c46c3682641 z24 (by decide +kernel)
lemma z107:V 1954210121472 283467842560 us3583 7:=trC 0x9c9a089878468858042432829c1 z24 (by decide +kernel)
lemma z108:V 1786706503296 549755880576 us3583 7:=trC 0x9c9947a083c6344405243a01282 z13 (by decide +kernel)
lemma z109:V 1814623684224 1660004861056 us3583 7:=trC 0x9c6944a058437c18822491c7288 z19 (by decide +kernel)
lemma z110:V 962311226240 962141880448 us3583 8:=trC 0x9cc6c324954694a6411c74c498b682948505 z69 (by decide +kernel)
lemma z111:V 3909359763456 1108638433280 us3583 7:=trC 0x9c9a48a078468c58846c3742701 z24 (by decide +kernel)
lemma z112:V 3908434919424 3307135303680 us3583 7:=trC 0x9c3a02a418498888c75465855c4 z4 (by decide +kernel)
lemma z113:V 3908420468736 2207613255680 us3583 7:=trC 0x9c9a08a478468858c43c3402441 z24 (by decide +kernel)
lemma z114:V 3909359992832 3857417568256 us3583 8:=trC 0x9cc6c33c9846a0a701407884a4b7424488c5 z69 (by decide +kernel)
lemma z115:V 893571301389 68786585608 us3583 7:=trC 0x9c99889070c60850046c3682601 z24 (by decide +kernel)
lemma z116:V 3978213457977 1658931118120 us3583 8:=trC 0x9cc903a49a060caa0710484b7828c8885 z69 (by decide +kernel)
lemma z117:V 3456 1280 qa33 3:=trC 0x2842c31c2201 z9 (by decide +kernel)
lemma z118:V 432 160 qa17 3:=trC 0x1c4203102141 z9 (by decide +kernel)
lemma z119:V 455 198 qa17 4:=trC 0x1c4206182183185 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z120:V 511 230 qa17 6:=ePV (Q:=230) (M:=511) (A:=qa17) (K:=6) (Tz:=230) (Uz:=281) (mQ:=qn0) (Gz:=2080) (Iz:=2146) (Lz:=[(432,4),(455,5)]) (by decide +kernel) (bc z118 (bc z119 Nz)) (by decide +kernel)
lemma z121:V 4088 1840 qa33 6:=trC 0x2882c92472852c62442822c3241 z120 (by decide +kernel)
lemma z122:V 219 209 qa17 4:=trC 0x1c40461021830051c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z123:V 511 241 qa17 6:=ePV (Q:=241) (M:=511) (A:=qa17) (K:=6) (Tz:=241) (Uz:=270) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(219,5)]) (by decide +kernel) (bc z122 Nz) (by decide +kernel)
lemma z124:V 3647 1585 qa33 6:=trC 0x2882c9247 z123 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z125:V 4095 1841 qa33 8:=ePV (Q:=1841) (M:=4095) (A:=qa33) (K:=8) (Tz:=1841) (Uz:=2254) (mQ:=qn24) (Gz:=133152) (Iz:=137316) (Lz:=[(3456,4),(4088,7),(3647,7)]) (by decide +kernel) (bc z117 (bc z121 (bc z124 Nz))) (by decide +kernel)
lemma z126:V 2886933678720 687742124160 us3583 8:=trC 0x9cb6c824254594a6476c14c4a4c749a435c6 z125 (by decide +kernel)
lemma z127:V 3141449809920 2759046725632 us3583 8:=trC 0x9cb988902a4584a8077818c46cc689603746 z125 (by decide +kernel)
lemma z128:V 1632 576 qa18 3:=trC 0x244283142181 z9 (by decide +kernel)
lemma z129:V 390 132 qa17 3:=trC 0x1c4203201 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z130:V 511 229 qa17 6:=ePV (Q:=229) (M:=511) (A:=qa17) (K:=6) (Tz:=229) (Uz:=282) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(390,4),(432,4)]) (by decide +kernel) (bc z129 (bc z118 Nz)) (by decide +kernel)
lemma z131:V 1911 837 qa18 6:=trC 0x248289287145286284 z130 (by decide +kernel)
lemma z132:V 15 6 [3,48,42] 3:=trC 0x84002 z9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z133:V 63 6 [3,48,42] 4:=ePV (Q:=6) (M:=63) (A:=[3,48,42]) (K:=4) (Tz:=6) (Uz:=57) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(15,4)]) (by decide +kernel) (bc z132 Nz) (by decide +kernel)
lemma z134:V 219 10 qa56 4:=trC 0xc31851841c6 z133 (by decide +kernel)
lemma z135:V 252 108 [3,48,192,170] 4:=trC 0x841061821c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z136:V 255 108 [3,48,192,170] 5:=ePV (Q:=108) (M:=255) (A:=[3,48,192,170]) (K:=5) (Tz:=108) (Uz:=147) (mQ:=65535) (Gz:=32) (Iz:=32) (Lz:=[(252,5)]) (by decide +kernel) (bc z135 Nz) (by decide +kernel)
lemma z137:V 2925 808 qa56 5:=trC 0xc31852471441422062c8 z136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z138:V 63 22 [3,48,42] 3:=ePV (Q:=22) (M:=63) (A:=[3,48,42]) (K:=3) (Tz:=22) (Uz:=41) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z139:V 219 74 [7,448,146,292] 3:=trC 0xc31851841c6 z138 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z140:V 511 106 [7,448,146,292] 5:=ePV (Q:=106) (M:=511) (A:=[7,448,146,292]) (K:=5) (Tz:=106) (Uz:=405) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(219,4)]) (by decide +kernel) (bc z139 Nz) (by decide +kernel)
lemma z141:V 3647 554 qa56 5:=trC 0x2472882c9 z140 (by decide +kernel)
lemma z142:V 365 101 qa42 4:=trC 0x4006182005201 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z143:V 511 101 qa42 5:=ePV (Q:=101) (M:=511) (A:=qa42) (K:=5) (Tz:=101) (Uz:=410) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(365,5)]) (by decide +kernel) (bc z142 Nz) (by decide +kernel)
lemma z144:V 4088 808 qa56 5:=trC 0xc11842471021c52881432062c9 z143 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z145:V 4095 810 qa56 7:=ePV (Q:=810) (M:=4095) (A:=qa56) (K:=7) (Tz:=810) (Uz:=3285) (mQ:=qn3) (Gz:=qn2) (Iz:=8788066) (Lz:=[(219,5),(2925,6),(3647,6),(4088,6)]) (by decide +kernel) (bc z134 (bc z137 (bc z141 (bc z144 Nz)))) (by decide +kernel)
lemma z146:V 978446 166404 qa18 7:=trC 0x24434704144a28538808248b2c63c94434cc z145 (by decide +kernel)
lemma z147:V 978656 166464 qa18 7:=trC 0x24434714144a28538834248b2c63c93834cc z145 (by decide +kernel)
lemma z148:V 28038 10624 qa57 5:=trC 0x1c30412853472041c22c6388 z136 (by decide +kernel)
lemma z149:V 28080 10624 qa57 5:=trC 0x1c31012853472041422c6388 z136 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z150:V 63 49 [3,12,21] 3:=ePV (Q:=49) (M:=63) (A:=[3,12,21]) (K:=3) (Tz:=49) (Uz:=14) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z151:V 219 193 qa25 3:=trC 0x1c6104185183 z150 (by decide +kernel)
lemma z152:V 1731 193 qa25 3:=trC 0x1c6284185243 z150 (by decide +kernel)
lemma z153:V 3504 2432 qa25 3:=trC 0x1c61042822051c32c1 z150 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z154:V 4095 2497 qa25 6:=ePV (Q:=2497) (M:=4095) (A:=qa25) (K:=6) (Tz:=2497) (Uz:=1598) (mQ:=qn3) (Gz:=133152) (Iz:=141474) (Lz:=[(219,4),(1731,4),(3504,4)]) (by decide +kernel) (bc z151 (bc z152 (bc z153 Nz))) (by decide +kernel)
lemma z155:V 4095 2497 qa57 6:=trC 0x0 z154 (by decide +kernel)
lemma z156:V 219 193 qa57 3:=trC 0x1c6104185183 z150 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z157:V 32767 14785 qa57 8:=ePV (Q:=14785) (M:=32767) (A:=qa57) (K:=8) (Tz:=14785) (Uz:=17982) (mQ:=72057594037927935) (Gz:=qn2) (Iz:=9574562) (Lz:=[(28038,6),(28080,6),(4095,7),(219,4)]) (by decide +kernel) (bc z148 (bc z149 (bc z155 (bc z156 Nz)))) (by decide +kernel)
lemma z158:V 768955 232193 qa18 8:=trC 0x24814534b44e2c92460c33cc4cf3c724430a40d z157 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z159:V qn0 232261 qa18 10:=ePV (Q:=232261) (M:=qn0) (A:=qa18) (K:=10) (Tz:=232261) (Uz:=816314) (mQ:=qn32) (Gz:=qn8) (Iz:=562702566) (Lz:=[(1632,4),(1911,7),(978446,8),(978656,8),(768955,9)]) (by decide +kernel) (bc z128 (bc z131 (bc z146 (bc z147 (bc z158 Nz))))) (by decide +kernel)
lemma z160:V 4048979996288 2897492378752 us3583 10:=trC 0x9ca3c69c26ce852a4c848a447508d4a0b407a0370f8939496c584164d7d1 z159 (by decide +kernel)
lemma z161:V 1911 1286 qa14 4:=trC 0x186289104287285248 z40 (by decide +kernel)
lemma z162:V 53469 20492 qa14 4:=trC 0x1863891043071c51c23c8 z40 (by decide +kernel)
lemma z163:V 61152 27648 qa14 4:=trC 0x1862833891842413471c52c23c8 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z164:V 65535 32014 qa14 7:=ePV (Q:=32014) (M:=65535) (A:=qa14) (K:=7) (Tz:=32014) (Uz:=33521) (mQ:=qn6) (Gz:=133152) (Iz:=141474) (Lz:=[(1911,5),(53469,5),(61152,5)]) (by decide +kernel) (bc z161 (bc z162 (bc z163 Nz))) (by decide +kernel)
lemma z165:V 913275 386074 qa58 7:=trC 0x2070c334b48f1453493cd3462ca40e2c840448c4d0 z164 (by decide +kernel)
lemma z166:V 3003 2314 qa43 4:=trC 0x1c60c32c91042c71c5248 z40 (by decide +kernel)
lemma z167:V 3549 2312 qa43 4:=trC 0x1c60c92c31842c72812882c2 z42 (by decide +kernel)
lemma z168:V 3822 2058 qa43 4:=trC 0x1c62c90c31842872811c5248 z42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z169:V 4095 2314 qa43 6:=ePV (Q:=2314) (M:=4095) (A:=qa43) (K:=6) (Tz:=2314) (Uz:=1781) (mQ:=qn9) (Gz:=133152) (Iz:=137313) (Lz:=[(3003,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z166 (bc z167 (bc z168 Nz))) (by decide +kernel)
lemma z170:V 15855 9226 qa58 6:=trC 0x20820714520634c30b30934a z169 (by decide +kernel)
lemma z171:V 951229 294936 qa58 6:=trC 0x20820714524624248c44b3c94ca z169 (by decide +kernel)
lemma z172:V 1014720 352256 qa58 6:=trC 0x2082072052463443032c138248c44b4094ca z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z173:V qn0 386074 qa58 9:=ePV (Q:=386074) (M:=qn0) (A:=qa58) (K:=9) (Tz:=386074) (Uz:=662501) (mQ:=qn32) (Gz:=qn2) (Iz:=9054369) (Lz:=[(913275,8),(15855,7),(951229,7),(1014720,7)]) (by decide +kernel) (bc z165 (bc z170 (bc z171 (bc z172 Nz)))) (by decide +kernel)
lemma z174:V 32538623 11559962 qa37 9:=trC 0x5d3592510551614 z173 (by decide +kernel)
lemma z175:V 30409661 9437208 qa37 6:=trC 0x2082071452462425cc58b50960a z169 (by decide +kernel)
lemma z176:V 31488960 10510336 qa37 6:=trC 0x2082072052463443032c13825cc58b54960a z169 (by decide +kernel)
lemma z177:V 30278556 9043992 qa37 7:=trC 0x20648c5c90c31c444a5871c14454cb608442 z37 (by decide +kernel)
lemma z178:V 30307200 9068544 qa37 7:=trC 0x20648c5c93431c444a5873014454cb608382 z37 (by decide +kernel)
lemma z179:V 987135 462094 qa59 7:=trC 0x48f40d44e4d0 z164 (by decide +kernel)
lemma z180:V 1911 1286 qa59 4:=trC 0x186289104287285248 z40 (by decide +kernel)
lemma z181:V 3647 1542 qa60 4:=trC 0x1060432892472c8 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z182:V 4095 1798 qa60 6:=ePV (Q:=1798) (M:=4095) (A:=qa60) (K:=6) (Tz:=1798) (Uz:=2297) (mQ:=qn3) (Gz:=32) (Iz:=33) (Lz:=[(3647,5)]) (by decide +kernel) (bc z181 Nz) (by decide +kernel)
lemma z183:V 905437 360460 qa59 6:=trC 0x18538808248b18430740a3863c93034cc z182 (by decide +kernel)
lemma z184:V 978656 429056 qa59 6:=trC 0x18538828248b14434724144a3863c92c34cc z182 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z185:V qn0 494862 qa59 9:=ePV (Q:=494862) (M:=qn0) (A:=qa59) (K:=9) (Tz:=494862) (Uz:=553713) (mQ:=qn36) (Gz:=qn2) (Iz:=9054497) (Lz:=[(987135,8),(1911,5),(905437,7),(978656,7)]) (by decide +kernel) (bc z179 (bc z180 (bc z183 (bc z184 Nz)))) (by decide +kernel)
lemma z186:V 29224827 12084250 qa37 9:=trC 0x20748f0c334b5d31453cd34951134650e2ca5522c84d05045cc614 z185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z187:V 4095 1348 qa9 6:=ePV (Q:=1348) (M:=4095) (A:=qa9) (K:=6) (Tz:=1348) (Uz:=2747) (mQ:=qn9) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z188:V 56797 18696 qa10 6:=trC 0x1c63cc0c33c910430a3c73c538b3c2388 z187 (by decide +kernel)
lemma z189:V 61166 18442 qa10 6:=trC 0x1c63cc3c30c91c434a34104704538b3823c8 z187 (by decide +kernel)
lemma z190:V 4095 2314 qa10 6:=trC 0x0 z169 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z191:V 65535 18698 qa10 8:=ePV (Q:=18698) (M:=65535) (A:=qa10) (K:=8) (Tz:=18698) (Uz:=46837) (mQ:=qn37) (Gz:=qn2) (Iz:=8788067) (Lz:=[(3003,5),(56797,7),(61166,7),(4095,7)]) (by decide +kernel) (bc z41 (bc z188 (bc z189 (bc z190 Nz)))) (by decide +kernel)
lemma z192:V 507375 140298 qa37 8:=trC 0x20849034c14548d28918640e40a28744f48b z191 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z193:V qn1 12215322 qa37 11:=ePV (Q:=12215322) (M:=qn1) (A:=qa37) (K:=11) (Tz:=12215322) (Uz:=21339109) (mQ:=qn38) (Gz:=qn7) (Iz:=2372492216609) (Lz:=[(32538623,10),(30409661,7),(31488960,7),(30278556,8),(30307200,8),(29224827,10),(507375,9)]) (by decide +kernel) (bc z174 (bc z175 (bc z176 (bc z177 (bc z178 (bc z186 (bc z192 Nz))))))) (by decide +kernel)
lemma z194:V 3281082122287 12425887786 us3583 11:=trC 0x9c96d354e85898869250d8179066106cb7959476514cc7d6a4a75490584f8d9 z193 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583:root 3583:=extension 3583 6 us3583 (fun w:Nat=>if w=qn13 then qn25 else if w=qn14 then qn26 else if w=qn15 then qn27 else if w=qn17 then qn29 else if w=qn5 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(962311225344,137508159488,7),(1954210121472,283467842560,7),(1786706503296,549755880576,7),(1814623684224,1660004861056,7),(962311226240,962141880448,8),(3909359763456,1108638433280,7),(3908434919424,3307135303680,7),(3908420468736,2207613255680,7),(3909359992832,3857417568256,8),(893571301389,68786585608,7),(3978213457977,1658931118120,8),(2886933678720,687742124160,8),(3141449809920,2759046725632,8),(4048979996288,2897492378752,10),(3281082122287,12425887786,11)]) (by decide +kernel) (bc z106 (bc z107 (bc z108 (bc z109 (bc z110 (bc z111 (bc z112 (bc z113 (bc z114 (bc z115 (bc z116 (bc z126 (bc z127 (bc z160 (bc z194 Nz))))))))))))))))
abbrev us3839:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn25, qn26, qn28, qn29, qn7]
lemma z195:V 1443461334336 68786586624 us3839 7:=trC 0x989a08907686705604983282901 z24 (by decide +kernel)
lemma z196:V 3070913150976 283478327296 us3839 7:=trC 0x989a479c88068c48455035c1542 z13 (by decide +kernel)
lemma z197:V 481155612672 137506324480 us3839 7:=trC 0x9899089476866056445034824c1 z24 (by decide +kernel)
lemma z198:V 3024406708224 825248186368 us3839 7:=trC 0x986a449c56837416c25095c7548 z19 (by decide +kernel)
lemma z199:V 1535819907072 1101726220288 us3839 7:=trC 0x989948a076866457048037c2881 z24 (by decide +kernel)
lemma z200:V 488554364928 278099394560 us3839 7:=trC 0x9899479085064c44858037c1782 z13 (by decide +kernel)
lemma z201:V 488671805440 484324933632 us3839 8:=trC 0x98650380c6899454c27cb64890448178a607 z33 (by decide +kernel)
lemma z202:V 962311225344 137508159488 us3839 7:=trC 0x9899c89476866c56445035424c1 z24 (by decide +kernel)
lemma z203:V 1924615112448 549822923776 us3839 7:=trC 0x989a089c76867056c4983282241 z24 (by decide +kernel)
lemma z204:V 1535450809728 277025391744 us3839 7:=trC 0x989a079488068847c5983281942 z13 (by decide +kernel)
lemma z205:V 1924622565376 1924214620160 us3839 8:=trC 0x98c3835096869ca3c15476c4a0b402588705 z69 (by decide +kernel)
lemma z206:V 907311841293 284541583368 us3839 7:=trC 0x9899079c8086004005803781842 z13 (by decide +kernel)
lemma z207:V 977108729856 285617422336 us3839 7:=trC 0x9899479c85064c45458037c1842 z13 (by decide +kernel)
lemma z208:V 962311226240 962141880448 us3839 8:=trC 0x98c50368694a4c11c76449cb5429486c5 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z209:V 63 33 [12,48,21] 4:=ePV (Q:=33) (M:=63) (A:=[12,48,21]) (K:=4) (Tz:=33) (Uz:=30) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z210:V 2605 2049 qa61 4:=trC 0x821442c62c3245 z209 (by decide +kernel)
lemma z211:V 3078 2050 qa61 3:=trC 0x820812c4283 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z212:V 511 275 qa49 6:=ePV (Q:=275) (M:=511) (A:=qa49) (K:=6) (Tz:=275) (Uz:=236) (mQ:=qn0) (Gz:=2080) (Iz:=2210) (Lz:=[(325,4),(390,4)]) (by decide +kernel) (bc z1 (bc z3 Nz)) (by decide +kernel)
lemma z213:V 3647 2067 qa61 6:=trC 0x2c9247288 z212 (by decide +kernel)
lemma z214:V 4039 2115 qa61 6:=trC 0x412c92872482c6244285 z212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z215:V 4095 2131 qa61 8:=ePV (Q:=2131) (M:=4095) (A:=qa61) (K:=8) (Tz:=2131) (Uz:=1964) (mQ:=qn3) (Gz:=qn2) (Iz:=8788259) (Lz:=[(2605,5),(3078,4),(3647,7),(4039,7)]) (by decide +kernel) (bc z210 (bc z211 (bc z213 (bc z214 Nz)))) (by decide +kernel)
lemma z216:V 481155613120 206225801344 us3839 8:=trC 0x98320650968c90118448760a9421c54c864b z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z217:V 511 116 qa69 5:=ePV (Q:=116) (M:=511) (A:=qa69) (K:=5) (Tz:=116) (Uz:=395) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z218:V 48048 6784 qa16 5:=trC 0x1421011c33483073c92453c42c6 z217 (by decide +kernel)
lemma z219:V 61152 19072 qa16 5:=trC 0x1421811c33483873c92452842c6 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z220:V 4095 1420 [15,3840,273,1092,2184] 6:=ePV (Q:=1420) (M:=4095) (A:=[15,3840,273,1092,2184]) (K:=6) (Tz:=1420) (Uz:=2675) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z221:V 61695 20620 qa16 6:=trC 0x34a30938b3cc z220 (by decide +kernel)
lemma z222:V 30471 20996 qa16 6:=trC 0x43349246307344388285 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z223:V 65535 23180 qa16 8:=ePV (Q:=23180) (M:=65535) (A:=qa16) (K:=8) (Tz:=23180) (Uz:=42355) (mQ:=qn6) (Gz:=qn2) (Iz:=8788130) (Lz:=[(48048,6),(61152,6),(61695,7),(30471,7)]) (by decide +kernel) (bc z218 (bc z219 (bc z221 (bc z222 Nz)))) (by decide +kernel)
lemma z224:V 31359933 10093080 qa51 8:=trC 0x1c608258e44a1c550d3c93c70c35cf48b4484446104cc z223 (by decide +kernel)
lemma z225:V 32472000 11166208 qa51 8:=trC 0x1c630258e44a1852c154d4094075835cf48b4485c46104cc z223 (by decide +kernel)
lemma z226:V 4095 2114 qa70 6:=trC 0x14808220b2c50c70ca2c914c z92 (by decide +kernel)
lemma z227:V 32263 14338 qa70 6:=trC 0x3892c6307244348285 z85 (by decide +kernel)
lemma z228:V 32704 14400 qa70 6:=trC 0x2033892c61c1347284342308245 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z229:V 32767 14402 qa70 8:=ePV (Q:=14402) (M:=32767) (A:=qa70) (K:=8) (Tz:=14402) (Uz:=18365) (mQ:=1125899906842623) (Gz:=133152) (Iz:=137313) (Lz:=[(4095,7),(32263,7),(32704,7)]) (by decide +kernel) (bc z226 (bc z227 (bc z228 Nz))) (by decide +kernel)
lemma z230:V 7576807 3277826 qa51 8:=trC 0x1c630958f44c1c428750d3ca28544854e40b z229 (by decide +kernel)
lemma z231:V 506895 140298 qa51 8:=trC 0x4473c540848604430b30934a z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z232:V 511 194 qa32 3:=ePV (Q:=194) (M:=511) (A:=qa32) (K:=3) (Tz:=194) (Uz:=317) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z233:V 3647 1538 qa9 3:=trC 0x2c9247288 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z234:V 4095 1602 qa9 4:=ePV (Q:=1602) (M:=4095) (A:=qa9) (K:=4) (Tz:=1602) (Uz:=2493) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3647,4)]) (by decide +kernel) (bc z233 Nz) (by decide +kernel)
lemma z235:V 30583 12546 qa14 4:=trC 0x18628938c10428730a28530834b z234 (by decide +kernel)
lemma z236:V 511 324 qa60 3:=trC 0x1060431c9 z232 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z237:V 4095 2884 qa60 4:=ePV (Q:=2884) (M:=4095) (A:=qa60) (K:=4) (Tz:=2884) (Uz:=1211) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc z236 Nz) (by decide +kernel)
lemma z238:V 56797 39176 qa14 4:=trC 0x18508228838b18420730a3862032c93cc z237 (by decide +kernel)
lemma z239:V 61166 43018 qa14 4:=trC 0x18528208838b14424138734a0862c32c93cc z237 (by decide +kernel)
lemma z240:V 4095 2314 qa14 4:=trC 0x1861031891cc10404710a285288 z234 (by decide +kernel)
lemma z241:V 61695 45066 qa14 4:=trC 0x18518214814b08408a3863033493cc z237 (by decide +kernel)
lemma z242:V 65520 47360 qa14 4:=trC 0x18514218818b1842412072ca3863433093cc z237 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z243:V 65535 47370 qa14 6:=ePV (Q:=47370) (M:=65535) (A:=qa14) (K:=6) (Tz:=47370) (Uz:=18165) (mQ:=qn6) (Gz:=qn5) (Iz:=35995916385) (Lz:=[(30583,5),(56797,5),(61166,5),(4095,5),(61695,5),(65520,5)]) (by decide +kernel) (bc z235 (bc z238 (bc z239 (bc z240 (bc z241 (bc z242 Nz)))))) (by decide +kernel)
lemma z244:V 507375 369674 qa4 6:=trC 0x1c71451c620830b3092ca34c44f3cd40e490 z243 (by decide +kernel)
lemma z245:V 754423 98834 qa4 6:=trC 0x1c61c524808224444a3c940b4cc z220 (by decide +kernel)
lemma z246:V 951229 295448 qa4 6:=trC 0x1c61c52072480820c324444a3c948b4cc z220 (by decide +kernel)
lemma z247:V 1014720 352768 qa4 6:=trC 0x1c61852072483022c134338444a40948b4cc z220 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z248:V qn0 386586 qa4 9:=ePV (Q:=386586) (M:=qn0) (A:=qa4) (K:=9) (Tz:=386586) (Uz:=661989) (mQ:=qn36) (Gz:=qn2) (Iz:=9054370) (Lz:=[(507375,7),(754423,7),(951229,7),(1014720,7)]) (by decide +kernel) (bc z244 (bc z245 (bc z246 (bc z247 Nz)))) (by decide +kernel)
lemma z249:V 32538623 11560474 qa51 9:=trC 0x5925105515d3614 z248 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z250:V qn1 12215834 qa51 11:=ePV (Q:=12215834) (M:=qn1) (A:=qa51) (K:=11) (Tz:=12215834) (Uz:=21338597) (mQ:=qn41) (Gz:=qn8) (Iz:=562702498) (Lz:=[(31359933,9),(32472000,9),(7576807,9),(506895,9),(32538623,10)]) (by decide +kernel) (bc z224 (bc z225 (bc z230 (bc z231 (bc z249 Nz))))) (by decide +kernel)
lemma z251:V 3281082122287 2211449143338 us3839 11:=trC 0x98850d81769290648b7956109474cc7d66519c97ce8586d3a4a90584f8d9754 z250 (by decide +kernel)
lemma z252:V 1911 596 qa78 6:=trC 0x43149246107244108285 z85 (by decide +kernel)
lemma z253:V 48059 2712 qa78 6:=trC 0x34804b14224530900c2433063c70ca341344 z98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z254:V 65535 2780 qa78 8:=ePV (Q:=2780) (M:=65535) (A:=qa78) (K:=8) (Tz:=2780) (Uz:=62755) (mQ:=qn6) (Gz:=2080) (Iz:=2145) (Lz:=[(1911,7),(48059,7)]) (by decide +kernel) (bc z252 (bc z253 Nz)) (by decide +kernel)
lemma z255:V 980925 21304 qa62 8:=trC 0x44e0821c630a3cd1c528948f0c328744b4d01c44c848c z254 (by decide +kernel)
lemma z256:V 1014750 21274 qa62 8:=trC 0x44e1c208630a40d1811c52c948f2c30c744b4d040448c z254 (by decide +kernel)
lemma z257:V 777975 21042 qa62 8:=trC 0x44b1cf3073c914d44540c0441504084ca4424ce406 z101 (by decide +kernel)
lemma z258:V 15855 4394 qa62 8:=trC 0x3072852c83460442cb34930c34a z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z259:V qn0 21306 qa62 10:=ePV (Q:=21306) (M:=qn0) (A:=qa62) (K:=10) (Tz:=21306) (Uz:=1027269) (mQ:=qn34) (Gz:=qn2) (Iz:=8788065) (Lz:=[(980925,9),(1014750,9),(777975,9),(15855,9)]) (by decide +kernel) (bc z255 (bc z256 (bc z257 (bc z258 Nz)))) (by decide +kernel)
lemma z260:V 3230616256559 614727722 us3839 10:=trC 0x9929109519d3a5468d60b64c6ce74f1455089c6a475495ca z259 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839:root 3839:=extension 3839 6 us3839 (fun w:Nat=>if w=qn13 then qn25 else if w=qn14 then qn26 else if w=qn16 then qn28 else if w=qn17 then qn29 else if w=qn5 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1443461334336,68786586624,7),(3070913150976,283478327296,7),(481155612672,137506324480,7),(3024406708224,825248186368,7),(1535819907072,1101726220288,7),(488554364928,278099394560,7),(488671805440,484324933632,8),(962311225344,137508159488,7),(1924615112448,549822923776,7),(1535450809728,277025391744,7),(1924622565376,1924214620160,8),(907311841293,284541583368,7),(977108729856,285617422336,7),(962311226240,962141880448,8),(481155613120,206225801344,8),(3281082122287,2211449143338,11),(3230616256559,614727722,10)]) (by decide +kernel) (bc z195 (bc z196 (bc z197 (bc z198 (bc z199 (bc z200 (bc z201 (bc z202 (bc z203 (bc z204 (bc z205 (bc z206 (bc z207 (bc z208 (bc z216 (bc z251 (bc z260 Nz))))))))))))))))))
abbrev us3967:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn25, qn27, qn28, qn29, qn7]
lemma z261:V 2405768890560 69256347776 us3967 7:=trC 0x949a48907a462c5904643742601 z24 (by decide +kernel)
lemma z262:V 2886933676032 137986310144 us3967 7:=trC 0x9499c7a486466c47454c35415c2 z13 (by decide +kernel)
lemma z263:V 962311226240 962141880448 us3967 8:=trC 0x94c4c36491c698a5016876449cb5426c8985 z69 (by decide +kernel)
lemma z264:V 3489661132800 2201170804736 us3967 7:=trC 0x949a08a477c68858c4343402441 z24 (by decide +kernel)
lemma z265:V 2931326189568 2347210113024 us3967 7:=trC 0x9469c4a457c38418c24c95475c8 z19 (by decide +kernel)
lemma z266:V 3489660931200 3300682368128 us3967 7:=trC 0x943a42a017c98c88878c62c5284 z4 (by decide +kernel)
lemma z267:V 2611350079872 274886295680 us3967 7:=trC 0x949a48987a462c59444c35c2501 z24 (by decide +kernel)
lemma z268:V 2611987611648 138051321856 us3967 7:=trC 0x949987a484c65045c5643681742 z13 (by decide +kernel)
lemma z269:V 2680724130279 612630690 us3967 10:=trC 0x94f6434d31cb04790d6014d104960599068451404c648a4e7425d274a z104 (by decide +kernel)
lemma z270:V 2442771824640 2339692085248 us3967 7:=trC 0x946904a457c37818c24c94875c8 z19 (by decide +kernel)
lemma z271:V 3711757716864 2337066189952 us3967 8:=trC 0x94b988a02a4598a2079412c464c689703746 z125 (by decide +kernel)
lemma z272:V 3489674240000 3438129774592 us3967 8:=trC 0x94c4c33497c6a0a581407884a4b5c24488c5 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967:root 3967:=extension 3967 6 us3967 (fun w:Nat=>if w=qn13 then qn25 else if w=qn15 then qn27 else if w=qn16 then qn28 else if w=qn17 then qn29 else if w=qn5 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(2405768890560,69256347776,7),(2886933676032,137986310144,7),(962311226240,962141880448,8),(3489661132800,2201170804736,7),(2931326189568,2347210113024,7),(3489660931200,3300682368128,7),(2611350079872,274886295680,7),(2611987611648,138051321856,7),(2680724130279,612630690,10),(2442771824640,2339692085248,7),(3711757716864,2337066189952,8),(3489674240000,3438129774592,8)]) (by decide +kernel) (bc z261 (bc z262 (bc z263 (bc z264 (bc z265 (bc z266 (bc z267 (bc z268 (bc z269 (bc z270 (bc z271 (bc z272 Nz)))))))))))))
abbrev us4031:List Nat:=[63,4032,258048,16515072, qn11, qn12, qn26, qn27, qn28, qn29, qn7]
lemma z273:V 1305670137024 68719543424 us4031 7:=trC 0x909947a08306344405943a01282 z13 (by decide +kernel)
lemma z274:V 1305675116544 137439281152 us4031 7:=trC 0x909a089474865854c4303402341 z24 (by decide +kernel)
lemma z275:V 481038172608 274878169216 us4031 7:=trC 0x9099489874864c5504983942901 z24 (by decide +kernel)
lemma z276:V 1326071153856 1171452331136 us4031 7:=trC 0x906944a057837c18821891c7288 z19 (by decide +kernel)
lemma z277:V 1466009911296 1100652478464 us4031 7:=trC 0x909988a07786805884603682701 z24 (by decide +kernel)
lemma z278:V 481155613120 481103708288 us4031 8:=trC 0x90c60318948694a6411c74c498b682505 z69 (by decide +kernel)
lemma z279:V 488554364928 415538348032 us4031 7:=trC 0x9039829414895084c77868057c4 z4 (by decide +kernel)
lemma z280:V 755917127691 206160789514 us4031 7:=trC 0x9069c49454835414c25499c74c8 z19 (by decide +kernel)
lemma z281:V 3419867910144 2200097062912 us4031 7:=trC 0x909a08a477868858c4303402441 z24 (by decide +kernel)
lemma z282:V 2405190860835 206167080994 us4031 7:=trC 0x906a449454835c14c25c99074c8 z19 (by decide +kernel)
lemma z283:V 3560309996736 2408939848832 us4031 10:=trC 0x90a30618260e792a4c788a447508d4a0b407a0370f89394960578164d7d1 z159 (by decide +kernel)
lemma z284:V 3420689993728 3368865038336 us4031 8:=trC 0x90c603309786a0a701407884a4b7424488c5 z69 (by decide +kernel)
lemma z285:V 839680825 34111744 qa13 6:=trC 0x600c6433c91047414c73cb702488 z187 (by decide +kernel)
lemma z286:V 489223 213248 qa19 6:=trC 0x630c20340904434a34144740538b382488 z187 (by decide +kernel)
lemma z287:V 723899 196992 qa19 6:=trC 0x610c20340904400a4470451cb4c8 z187 (by decide +kernel)
lemma z288:V 56797 16768 qa19 6:=trC 0x810230b20508708138a3043093cc3c6 z92 (by decide +kernel)
lemma z289:V 905437 82048 qa19 6:=trC 0x810230b40508708138a4844893cc4c6 z92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z290:V qn0 213376 qa19 9:=ePV (Q:=213376) (M:=qn0) (A:=qa19) (K:=9) (Tz:=213376) (Uz:=835199) (mQ:=37778931862957161709567) (Gz:=qn2) (Iz:=9054370) (Lz:=[(489223,7),(723899,7),(56797,7),(905437,7)]) (by decide +kernel) (bc z286 (bc z287 (bc z288 (bc z289 Nz)))) (by decide +kernel)
lemma z291:V 519552015 104898560 qa13 9:=trC 0x28550d3c96512c654e64a69250758f68b6d35485d06cc714 z290 (by decide +kernel)
lemma z292:V 727351317 55083008 qa13 7:=trC 0x650c6493c33c458a6c744160b7484c2 z37 (by decide +kernel)
lemma z293:V 369459563 100696384 qa13 7:=trC 0x600c3c96433ca48770104548b408682 z37 (by decide +kernel)
lemma z294:V 906882075 101228544 qa13 8:=trC 0x829028464c04564d40168904638e4c274a28748370b z191 (by decide +kernel)
lemma z295:V 487543 266272 qa19 6:=trC 0x840210b30540744114a34408948340c386 z92 (by decide +kernel)
lemma z296:V 908557 268288 qa19 6:=trC 0x820240b30508740148a3843892c34cc3c6 z92 (by decide +kernel)
lemma z297:V 48048 6304 qa19 6:=trC 0x2031093062413073442c23c5 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z298:V qn0 268448 qa19 9:=ePV (Q:=268448) (M:=qn0) (A:=qa19) (K:=9) (Tz:=268448) (Uz:=780127) (mQ:=37778931862957161709567) (Gz:=133152) (Iz:=141474) (Lz:=[(487543,7),(908557,7),(48048,7)]) (by decide +kernel) (bc z295 (bc z296 (bc z297 Nz))) (by decide +kernel)
lemma z299:V 16236015 4235584 qa13 9:=trC 0x2895111453cd2ca55218650e3cb5931c754f50c5d43c8590 z298 (by decide +kernel)
lemma z300:V 56589 6400 qa5 4:=trC 0x63093033043872813053c82c2 z42 (by decide +kernel)
lemma z301:V 48059 14624 qa5 6:=trC 0x500830220b0073c12ca306309343 z182 (by decide +kernel)
lemma z302:V 65295 14592 qa5 6:=trC 0x80870450c62042832412c230c38b3493ca z169 (by decide +kernel)
lemma z303:V 30583 12576 qa5 6:=trC 0xc10330610a18128738404b302108345 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z304:V 65535 14624 qa5 8:=ePV (Q:=14624) (M:=65535) (A:=qa5) (K:=8) (Tz:=14624) (Uz:=50911) (mQ:=qn37) (Gz:=qn2) (Iz:=8788067) (Lz:=[(56589,5),(48059,7),(65295,7),(30583,7)]) (by decide +kernel) (bc z300 (bc z301 (bc z302 (bc z303 Nz)))) (by decide +kernel)
lemma z305:V 772506359 101220416 qa13 8:=trC 0x14564d3c91c76cf44b1442487504cc24668e40a z304 (by decide +kernel)
lemma z306:V 908557 83968 qa19 6:=trC 0x820230b40508730138a4844892c33cc4c6 z92 (by decide +kernel)
lemma z307:V 723899 198816 qa19 6:=trC 0x620520740824124344444a2c940b4cc z220 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z308:V qn0 215200 qa19 9:=ePV (Q:=215200) (M:=qn0) (A:=qa19) (K:=9) (Tz:=215200) (Uz:=833375) (mQ:=19342813113834066795298815) (Gz:=133152) (Iz:=141474) (Lz:=[(905437,7),(908557,7),(723899,7)]) (by decide +kernel) (bc z289 (bc z306 (bc z307 Nz))) (by decide +kernel)
lemma z309:V 519060975 104866112 qa13 9:=trC 0x28914550d65150b1c758f6d32ca1c654e69254c5085d0714 z308 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z310:V qn30 122200384 qa13 12:=ePV (Q:=122200384) (M:=qn30) (A:=qa13) (K:=12) (Tz:=122200384) (Uz:=951541439) (mQ:=784637716923335095479473677900958302012794430558004314111) (Gz:=qn39) (Iz:=151975867074725) (Lz:=[(839680825,7),(519552015,10),(727351317,8),(369459563,8),(906882075,9),(16236015,10),(772506359,9),(519060975,10)]) (by decide +kernel) (bc z285 (bc z291 (bc z292 (bc z293 (bc z294 (bc z299 (bc z305 (bc z309 Nz)))))))) (by decide +kernel)
lemma z311:V 3839564414400 3833922688 us4031 12:=trC 0x90130b18661579a49098338d20869781c612a4560f2ca7598de5d494234c2077967db5d1a045ce8c971889d7d3 z310 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031:root 4031:=extension 4031 6 us4031 (fun w:Nat=>if w=qn14 then qn26 else if w=qn15 then qn27 else if w=qn16 then qn28 else if w=qn17 then qn29 else if w=qn5 then qn7 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1305670137024,68719543424,7),(1305675116544,137439281152,7),(481038172608,274878169216,7),(1326071153856,1171452331136,7),(1466009911296,1100652478464,7),(481155613120,481103708288,8),(488554364928,415538348032,7),(755917127691,206160789514,7),(3419867910144,2200097062912,7),(2405190860835,206167080994,7),(3560309996736,2408939848832,10),(3420689993728,3368865038336,8),(3839564414400,3833922688,12)]) (by decide +kernel) (bc z273 (bc z274 (bc z275 (bc z276 (bc z277 (bc z278 (bc z279 (bc z280 (bc z281 (bc z282 (bc z283 (bc z284 (bc z311 Nz))))))))))))))
abbrev us4063:List Nat:=[qn18, qn19, qn20, qn21, qn22, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z312:V 3479594600960 146565758976 us4063 7:=trC 0xa498c88479462c5244a037426c1 z24 (by decide +kernel)
lemma z313:V 3593042206720 1101659176960 us4063 7:=trC 0xa498887c7a06705644983402341 z24 (by decide +kernel)
lemma z314:V 3887558819840 2199635623936 us4063 7:=trC 0xa498078c89c65045c5a03681742 z13 (by decide +kernel)
lemma z315:V 2854014681122 2750934941730 us4063 7:=trC 0xa468c47c59c35c14c2909a474c8 z19 (by decide +kernel)
lemma z316:V 3891921944576 3307672174592 us4063 7:=trC 0xa468c4845a037416c29c95c7548 z19 (by decide +kernel)
lemma z317:V 3060173250560 277033779200 us4063 7:=trC 0xa498c87c79864453449c35c24c1 z24 (by decide +kernel)
lemma z318:V 3034397057024 835373236224 us4063 7:=trC 0xa437c28419893483c79c64c5544 z4 (by decide +kernel)
lemma z319:V 2939918224512 2750934942848 us4063 8:=trC 0xa4b8888c27c59ca5875c14c494ca49943886 z125 (by decide +kernel)
lemma z320:V 2457795038321 2406255428640 us4063 8:=trC 0xa4c8838c978690a10178710494b942a48785 z69 (by decide +kernel)
lemma z321:V 4328236248960 11351950464 us4063 12:=trC 0xa4180b8c689585a7d098338d4484177dc35294520f2ca8192de3549c288c5c741641b351a048897187dd853 z310 (by decide +kernel)
lemma z322:V 3042989121536 551903363072 us4063 7:=trC 0xa498887c79c65854c4983402341 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063:root 4063:=extension 4063 6 us4063 (fun w:Nat=>if w=63 then qn18 else if w=4032 then qn19 else if w=258048 then qn20 else if w=16515072 then qn21 else if w=qn11 then qn22 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(3479594600960,146565758976,7),(3593042206720,1101659176960,7),(3887558819840,2199635623936,7),(2854014681122,2750934941730,7),(3891921944576,3307672174592,7),(3060173250560,277033779200,7),(3034397057024,835373236224,7),(2939918224512,2750934942848,8),(2457795038321,2406255428640,8),(4328236248960,11351950464,12),(3042989121536,551903363072,7)]) (by decide +kernel) (bc z312 (bc z313 (bc z314 (bc z315 (bc z316 (bc z317 (bc z318 (bc z319 (bc z320 (bc z321 (bc z322 Nz))))))))))))
abbrev us4079:List Nat:=[qn18, qn19, qn20, qn21, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z323:V 1306005603604 68786586624 us4079 7:=trC 0xa09708687906084943282a01 z24 (by decide +kernel)
lemma z324:V 3479594600960 146565758976 us4079 7:=trC 0xa096c87479462452c4a438428c1 z24 (by decide +kernel)
lemma z325:V 3455603180672 1101659112576 us4079 7:=trC 0xa09707648a468847c5943281642 z13 (by decide +kernel)
lemma z326:V 1306240485538 1237487452322 us4079 7:=trC 0xa066447459431c12c29092c7a08 z19 (by decide +kernel)
lemma z327:V 3374887993351 3370542694402 us4079 8:=trC 0xa0660364c68990500200b608a447817ca807 z33 (by decide +kernel)
lemma z328:V 3625757900800 2199560192000 us4079 7:=trC 0xa09708747a468858c4983402441 z24 (by decide +kernel)
lemma z329:V 1443209699334 274945015810 us4079 7:=trC 0xa09648687986345384903901 z24 (by decide +kernel)
lemma z330:V 1305837830794 1099511627914 us4079 7:=trC 0xa096c7648946244645903241 z13 (by decide +kernel)
lemma z331:V 3859198509056 1110251143168 us4079 7:=trC 0xa096476c89c64c4545a437c1842 z13 (by decide +kernel)
lemma z332:V 3406513045540 2268346712096 us4079 7:=trC 0xa03682741a498088c7906a05904 z4 (by decide +kernel)
lemma z333:V 1786944947072 1786775601280 us4079 8:=trC 0xa0c6c364968694a9411c76449cb5424c8505 z69 (by decide +kernel)
lemma z334:V 1924486217728 549822988288 us4079 7:=trC 0xa097086879c6585504983402381 z24 (by decide +kernel)
lemma z335:V qn0 140808 qa63 9:=trC 0x4013c94d148544d4ca4920c608e1830cb4d33c71cf2c41d43c8 z298 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z336:V qn1 9577992 qa63 10:=ePV (Q:=9577992) (M:=qn1) (A:=qa63) (K:=10) (Tz:=9577992) (Uz:=23976439) (mQ:=85070591730234615865843651857942052863) (Gz:=32) (Iz:=32) (Lz:=[(qn0,10)]) (by decide +kernel) (bc z335 Nz) (by decide +kernel)
lemma z337:V 528349151 152081416 qa38 10:=trC 0x4d14905945535121c71c628a28928834c30b58f54e58d6566157196d8697 z336 (by decide +kernel)
lemma z338:V 65520 7312 qa81 7:=trC 0x24620c28928334430a3873c130530b388382 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z339:V 65535 7320 qa81 8:=ePV (Q:=7320) (M:=65535) (A:=qa81) (K:=8) (Tz:=7320) (Uz:=58215) (mQ:=qn10) (Gz:=32) (Iz:=32) (Lz:=[(65520,8)]) (by decide +kernel) (bc z338 Nz) (by decide +kernel)
lemma z340:V 664694823 26349600 qa38 8:=trC 0x4ca48950b5cc14464e60d68f750646605687448 z339 (by decide +kernel)
lemma z341:V 783813550 143654952 qa38 8:=trC 0x4cf54350b5c71cd2412c56506c468c74804e6c254a z76 (by decide +kernel)
lemma z342:V 65295 18956 qa82 7:=trC 0x20628c24928330438a3473c13c5048302 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z343:V 65535 19148 qa82 8:=ePV (Q:=19148) (M:=65535) (A:=qa82) (K:=8) (Tz:=19148) (Uz:=46387) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(65295,8)]) (by decide +kernel) (bc z342 Nz) (by decide +kernel)
lemma z344:V 783999022 143818792 qa38 8:=trC 0x4c954b50a5cc64d6cf68e7500410c30c21446857476c6448 z343 (by decide +kernel)
lemma z345:V 784001920 143818752 qa38 8:=trC 0x4cf54350b5c71cd2412c56506c468c7486424ca446 z76 (by decide +kernel)
lemma z346:V 33522687 5767444 qa63 9:=trC 0x4013c944548d4d118314b1c73cf2534ca1c60ce54450c5885d0614 z308 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z347:V qn1 5788948 qa63 10:=ePV (Q:=5788948) (M:=qn1) (A:=qa63) (K:=10) (Tz:=5788948) (Uz:=27765483) (mQ:=qn42) (Gz:=32) (Iz:=32) (Lz:=[(33522687,10)]) (by decide +kernel) (bc z346 Nz) (by decide +kernel)
lemma z348:V 1005567739 159552552 qa38 10:=trC 0x4d14905525935d41c71c62482892ca0c31042c56566156d771875934c30b6cd70e64f z347 (by decide +kernel)
lemma z349:V 777952 672768 qa71 6:=trC 0x40c3c34494c618a4c11c71c440b402308385 z95 (by decide +kernel)
lemma z350:V 984030 655384 qa71 6:=trC 0x40c4834494c618a4411c71c404b1c2488 z95 (by decide +kernel)
lemma z351:V 439309 140296 qa71 6:=trC 0x3c34894460c73c4282348305 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z352:V qn0 680984 qa71 9:=ePV (Q:=680984) (M:=qn0) (A:=qa71) (K:=9) (Tz:=680984) (Uz:=367591) (mQ:=qn33) (Gz:=133152) (Iz:=141474) (Lz:=[(777952,7),(984030,7),(439309,7)]) (by decide +kernel) (bc z349 (bc z350 (bc z351 Nz))) (by decide +kernel)
lemma z353:V 12516335 9605160 qa38 9:=trC 0x4d14905535125d41c71c62492482ca2c534c30b54e38d50f z352 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z354:V qn30 160601128 qa38 12:=ePV (Q:=160601128) (M:=qn30) (A:=qa38) (K:=12) (Tz:=160601128) (Uz:=913140695) (mQ:=1606938044258990275541962092341162602522202993782792835301375) (Gz:=qn7) (Iz:=2372492212449) (Lz:=[(528349151,11),(664694823,9),(783813550,9),(783999022,9),(784001920,9),(1005567739,11),(12516335,10)]) (by decide +kernel) (bc z337 (bc z340 (bc z341 (bc z344 (bc z345 (bc z348 (bc z353 Nz))))))) (by decide +kernel)
lemma z355:V 4120986783613 10278405160 us4079 12:=trC 0xa146136d6717695758948902a5a79985c89d81b8de9ce78d85089180f8d2 z354 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079:root 4079:=extension 4079 6 us4079 (fun w:Nat=>if w=63 then qn18 else if w=4032 then qn19 else if w=258048 then qn20 else if w=16515072 then qn21 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1306005603604,68786586624,7),(3479594600960,146565758976,7),(3455603180672,1101659112576,7),(1306240485538,1237487452322,7),(3374887993351,3370542694402,8),(3625757900800,2199560192000,7),(1443209699334,274945015810,7),(1305837830794,1099511627914,7),(3859198509056,1110251143168,7),(3406513045540,2268346712096,7),(1786944947072,1786775601280,8),(1924486217728,549822988288,7),(4120986783613,10278405160,12)]) (by decide +kernel) (bc z323 (bc z324 (bc z325 (bc z326 (bc z327 (bc z328 (bc z329 (bc z330 (bc z331 (bc z332 (bc z333 (bc z334 (bc z355 Nz))))))))))))))
abbrev us4087:List Nat:=[qn18, qn19, qn20, qn22, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z356:V 1786910868224 137508159488 us4087 7:=trC 0x9c95085479469c5244a036826c1 z24 (by decide +kernel)
lemma z357:V 962075337344 274880004224 us4087 7:=trC 0x9c94c85479863453c49434c2241 z24 (by decide +kernel)
lemma z358:V 2905550095488 551903298688 us4087 7:=trC 0x9c95874c8a468847c59432814c2 z13 (by decide +kernel)
lemma z359:V 755923159202 687203156130 us4087 7:=trC 0x9c64c45c59431c12c29092c79c8 z19 (by decide +kernel)
lemma z360:V 1787387972096 1237497937920 us4087 7:=trC 0x9c35425c19492482c7a066c5744 z4 (by decide +kernel)
lemma z361:V 755919226067 755914507394 us4087 8:=trC 0x9c65834cc48990590290b00894490190a z33 (by decide +kernel)
lemma z362:V 962077467776 549755880576 us4087 7:=trC 0x9c94c7588986344405943581282 z13 (by decide +kernel)
lemma z363:V 1786876789376 1099513725056 us4087 7:=trC 0x9c94c8547a066456c49434c2241 z24 (by decide +kernel)
lemma z364:V 3077357379584 3025812914176 us4087 8:=trC 0x9cc4c35895c698a341407444a4b7c28888c5 z69 (by decide +kernel)
lemma z365:V 3075209363456 2199031709696 us4087 7:=trC 0x9c95885c7a468858c4983402441 z24 (by decide +kernel)
lemma z366:V 893357723665 68719804416 us4087 7:=trC 0x9c9588487906004983402301 z24 (by decide +kernel)
lemma z367:V 65295 14602 qa22 7:=trC 0x28624c20324924404a04738534b3023c8 z35 (by decide +kernel)
lemma z368:V 4095 2346 qa22 7:=trC 0x28624c24318428a1071c128504b z37 (by decide +kernel)
lemma z369:V 65520 14624 qa22 7:=trC 0x28624c24924318428a1c710138534b3c8302 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z370:V 65535 14634 qa22 9:=ePV (Q:=14634) (M:=65535) (A:=qa22) (K:=9) (Tz:=14634) (Uz:=50901) (mQ:=qn6) (Gz:=133152) (Iz:=137313) (Lz:=[(65295,8),(4095,8),(65520,8)]) (by decide +kernel) (bc z367 (bc z368 (bc z369 Nz))) (by decide +kernel)
lemma z371:V 2992527640803 3229876386 us4087 9:=trC 0x9cb4ca4895cc9471c69455c89035c4a4f7ce78d8d0 z370 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087:root 4087:=extension 4087 6 us4087 (fun w:Nat=>if w=63 then qn18 else if w=4032 then qn19 else if w=258048 then qn20 else if w=qn11 then qn22 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1786910868224,137508159488,7),(962075337344,274880004224,7),(2905550095488,551903298688,7),(755923159202,687203156130,7),(1787387972096,1237497937920,7),(755919226067,755914507394,8),(962077467776,549755880576,7),(1786876789376,1099513725056,7),(3077357379584,3025812914176,8),(3075209363456,2199031709696,7),(893357723665,68719804416,7),(2992527640803,3229876386,9)]) (by decide +kernel) (bc z356 (bc z357 (bc z358 (bc z359 (bc z360 (bc z361 (bc z362 (bc z363 (bc z364 (bc z365 (bc z366 (bc z371 Nz)))))))))))))
abbrev us4091:List Nat:=[qn18, qn19, qn21, qn22, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z372:V 1443444637716 68786651136 us4091 7:=trC 0x989388407906085084a03682701 z24 (by decide +kernel)
lemma z373:V 3066617298944 283478327296 us4091 7:=trC 0x9894473c8a468c48459c35c1542 z13 (by decide +kernel)
lemma z374:V 3593042206720 1101659176960 us4091 7:=trC 0x989348407a06645704a437c2881 z24 (by decide +kernel)
lemma z375:V 2630667543680 2476048712832 us4091 7:=trC 0x986344405a437c18829491c7288 z19 (by decide +kernel)
lemma z376:V 2594160443440 2199023321120 us4091 7:=trC 0x989448407a468c5884903a428c1 z24 (by decide +kernel)
lemma z377:V 893360119834 893355360266 us4091 8:=trC 0x9863433cc4099c54c254b5889044c190a9c7 z33 (by decide +kernel)
lemma z378:V 1443679576098 275414777890 us4091 7:=trC 0x989347448a06644745903041a02 z13 (by decide +kernel)
lemma z379:V 3627938947072 3301219303424 us4091 8:=trC 0x98334644940ca0164474770aa427c58c888b z215 (by decide +kernel)
lemma z380:V 3627938947072 3576097210368 us4091 8:=trC 0x98c343449406a0a641747704a4b7c28c8885 z69 (by decide +kernel)
lemma z381:V 3042989121536 551903363072 us4091 7:=trC 0x9893484079c64c5584a437c2881 z24 (by decide +kernel)
lemma z382:V 2579128000546 277025390626 us4091 7:=trC 0x989447348a468c47c5903a41 z13 (by decide +kernel)
lemma z383:V 1924827086848 275425263616 us4091 7:=trC 0x9893c7448a066c47459c35415c2 z13 (by decide +kernel)
lemma z384:V 15855 1282 qa4 6:=trC 0x14218b20508714a309346 z92 (by decide +kernel)
lemma z385:V 951229 33040 qa4 6:=trC 0x14224b20508720a4493c34cc486 z92 (by decide +kernel)
lemma z386:V 1014720 82176 qa4 6:=trC 0x18224b2053072c138a3444494034cc486 z92 (by decide +kernel)
lemma z387:V 32767 17682 qa4 8:=trC 0x1c61c318924f18c1c404710d1ca28228828e z229 (by decide +kernel)
lemma z388:V 1016831 98578 qa4 8:=trC 0x1c61c324918f24c1c410704d1ca4453c24c840e48b z229 (by decide +kernel)
lemma z389:V 1048544 115968 qa4 8:=trC 0x1c61832491cf24c3042411c728d34a4454024c83ce48b z229 (by decide +kernel)
lemma z390:V 372075 99586 qa4 8:=trC 0x2070c53484864832843c220b3c940a z88 (by decide +kernel)
lemma z391:V 879450 82194 qa4 8:=trC 0x2073454880c62032c140424b3894cc34a z88 (by decide +kernel)
lemma z392:V 845625 50448 qa4 8:=trC 0x2070c54883463433c428224b3c94cc38a z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z393:V qn0 115986 qa4 10:=ePV (Q:=115986) (M:=qn0) (A:=qa4) (K:=10) (Tz:=115986) (Uz:=932589) (mQ:=qn33) (Gz:=9150170671482912) (Iz:=9436113504975075) (Lz:=[(15855,7),(951229,7),(1014720,7),(32767,9),(1016831,9),(1048544,9),(372075,9),(879450,9),(845625,9)]) (by decide +kernel) (bc z384 (bc z385 (bc z386 (bc z387 (bc z388 (bc z389 (bc z390 (bc z391 (bc z392 Nz))))))))) (by decide +kernel)
lemma z394:V 3147150864435 3229941794 us4091 10:=trC 0x98830634744a4099033053049cd48b4cc5cf58ea527907d18d4893 z393 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091:root 4091:=extension 4091 6 us4091 (fun w:Nat=>if w=63 then qn18 else if w=4032 then qn19 else if w=16515072 then qn21 else if w=qn11 then qn22 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1443444637716,68786651136,7),(3066617298944,283478327296,7),(3593042206720,1101659176960,7),(2630667543680,2476048712832,7),(2594160443440,2199023321120,7),(893360119834,893355360266,8),(1443679576098,275414777890,7),(3627938947072,3301219303424,8),(3627938947072,3576097210368,8),(3042989121536,551903363072,7),(2579128000546,277025390626,7),(1924827086848,275425263616,7),(3147150864435,3229941794,10)]) (by decide +kernel) (bc z372 (bc z373 (bc z374 (bc z375 (bc z376 (bc z377 (bc z378 (bc z379 (bc z380 (bc z381 (bc z382 (bc z383 (bc z394 Nz))))))))))))))
abbrev us4093:List Nat:=[qn18, qn20, qn21, qn22, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z395:V 1306005603604 68786586624 us4093 7:=trC 0x949948287906085084a03682701 z24 (by decide +kernel)
lemma z396:V 2929178184192 146039373824 us4093 7:=trC 0x9492c7248a468c48459c35c1542 z13 (by decide +kernel)
lemma z397:V 755923159202 687203156130 us4093 7:=trC 0x9462c41c59c35c14c29099474c8 z19 (by decide +kernel)
lemma z398:V 1786876789376 1099513725056 us4093 7:=trC 0x949248247a066c56449c35424c1 z24 (by decide +kernel)
lemma z399:V 2465311231544 2413771621416 us4093 8:=trC 0x9462c324c289a458c284b88890494190aa47 z33 (by decide +kernel)
lemma z400:V 1786825671104 1649334812800 us4093 8:=trC 0x9432061891cc9c15044874caa0268560864b z215 (by decide +kernel)
lemma z401:V 1512399054976 275414777984 us4093 7:=trC 0x9492c82c7986445344a03742641 z24 (by decide +kernel)
lemma z402:V 2896958063232 697934282880 us4093 7:=trC 0x9462441c59c35414c2a498477c8 z19 (by decide +kernel)
lemma z403:V 755916603977 137441312776 us4093 7:=trC 0x9492489060040059c3481542 z13 (by decide +kernel)
lemma z404:V 1787047183616 549822923776 us4093 7:=trC 0x9499482879c6505584a03682701 z24 (by decide +kernel)
lemma z405:V 2937770216448 2199031645184 us4093 7:=trC 0x9492c8287a468c58849c35c2581 z24 (by decide +kernel)
lemma z406:V 947072 545024 qa52 6:=trC 0x1c32492464414c7484302388345 z85 (by decide +kernel)
lemma z407:V 777975 544854 qa52 8:=trC 0x14e1c224618a3cd4414c540928f3c32872cb4504444c84cc z254 (by decide +kernel)
lemma z408:V 28539 16722 qa52 7:=trC 0x24c18328438a34738138538b388 z37 (by decide +kernel)
lemma z409:V 885627 524626 qa52 7:=trC 0x24c1833c44ca48740140540b3c8 z37 (by decide +kernel)
lemma z410:V 15855 4422 qa52 7:=trC 0x1cc18328430a3471c11c534b348 z37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z411:V qn0 545110 qa52 10:=ePV (Q:=545110) (M:=qn0) (A:=qa52) (K:=10) (Tz:=545110) (Uz:=503465) (mQ:=qn34) (Gz:=qn8) (Iz:=579479651) (Lz:=[(947072,7),(777975,9),(28539,8),(885627,8),(15855,8)]) (by decide +kernel) (bc z406 (bc z407 (bc z408 (bc z409 (bc z410 Nz))))) (by decide +kernel)
lemma z412:V 1856414158522 547357866 us4093 10:=trC 0x9462482ca2892c7a106d27547136519cb54d5cf58e74c9010c3945944 z411 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093:root 4093:=extension 4093 6 us4093 (fun w:Nat=>if w=63 then qn18 else if w=258048 then qn20 else if w=16515072 then qn21 else if w=qn11 then qn22 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1306005603604,68786586624,7),(2929178184192,146039373824,7),(755923159202,687203156130,7),(1786876789376,1099513725056,7),(2465311231544,2413771621416,8),(1786825671104,1649334812800,8),(1512399054976,275414777984,7),(2896958063232,697934282880,7),(755916603977,137441312776,7),(1787047183616,549822923776,7),(2937770216448,2199031645184,7),(1856414158522,547357866,10)]) (by decide +kernel) (bc z395 (bc z396 (bc z397 (bc z398 (bc z399 (bc z400 (bc z401 (bc z402 (bc z403 (bc z404 (bc z405 (bc z412 Nz)))))))))))))
abbrev us4094:List Nat:=[qn19, qn20, qn21, qn22, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z413:V 1305871385356 137506062344 us4094 7:=trC 0x9090880c7946905244a036826c1 z24 (by decide +kernel)
lemma z414:V 481036412050 343597450370 us4094 7:=trC 0x906104045983401342949287 z19 (by decide +kernel)
lemma z415:V 1306542476596 206762411040 us4094 8:=trC 0x90b08810214594a2079012c4a0c689703746 z125 (by decide +kernel)
lemma z416:V 1443411075090 1099511693314 us4094 7:=trC 0x909108047a06705644983402341 z24 (by decide +kernel)
lemma z417:V 1443679576098 1374926405666 us4094 7:=trC 0x903141989348447a06645744 z4 (by decide +kernel)
lemma z418:V 1306139821852 1305737167880 us4094 8:=trC 0x90c1090c694a101287944a0b6827086c5 z69 (by decide +kernel)
lemma z419:V 1443209699334 274945015810 us4094 7:=trC 0x909088047986385344a03682641 z24 (by decide +kernel)
lemma z420:V 1306039158166 1168298214530 us4094 8:=trC 0x90b108082085a0a70768164494c909903906 z125 (by decide +kernel)
lemma z421:V 893357989906 549755879426 us4094 7:=trC 0x9091080479c65854c4983402341 z24 (by decide +kernel)
lemma z422:V 3834097380530 2270427153570 us4094 10:=trC 0x90a986942a0ea5298ca489847508d410b40710370f893949a05a4164d7d1 z159 (by decide +kernel)
lemma z423:V 2456721296432 2199023256608 us4094 7:=trC 0x909108147a468858c49432822c1 z24 (by decide +kernel)
lemma z424:V 2820720558083 621696778242 us4094 7:=trC 0x9060040459c34814c2a497877c8 z19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z425:V 63 46 [56,9,36] 4:=ePV (Q:=46) (M:=63) (A:=[56,9,36]) (K:=4) (Tz:=46) (Uz:=17) (mQ:=255) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z426:V 221 156 qa64 4:=trC 0x820c31851841c6 z425 (by decide +kernel)
lemma z427:V 1285 260 qa64 3:=trC 0x84003282201 z9 (by decide +kernel)
lemma z428:V 1911 790 qa64 6:=trC 0x88009047045046044282003241 z130 (by decide +kernel)
lemma z429:V 3549 412 qa64 6:=trC 0x880090c72850062c42c2283281 z130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z430:V 4095 926 qa64 8:=ePV (Q:=926) (M:=4095) (A:=qa64) (K:=8) (Tz:=926) (Uz:=3169) (mQ:=qn3) (Gz:=qn2) (Iz:=8788259) (Lz:=[(221,5),(1285,4),(1911,7),(3549,7)]) (by decide +kernel) (bc z426 (bc z427 (bc z428 (bc z429 Nz)))) (by decide +kernel)
lemma z431:V 2855088685091 71949352994 us4094 8:=trC 0x9031449c74854c65c8a4b7897ca8cc z430 (by decide +kernel)
lemma z432:V 15855 166 qa34 6:=trC 0xcc00304900634a2810c730404b308305 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z433:V 32767 17078 qa34 7:=ePV (Q:=17078) (M:=32767) (A:=qa34) (K:=7) (Tz:=17078) (Uz:=15689) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(15855,7)]) (by decide +kernel) (bc z432 Nz) (by decide +kernel)
lemma z434:V 245499 133738 qa44 7:=trC 0x10410314540e30b40c3cd44f3c91861c724840a z433 (by decide +kernel)
lemma z435:V 28539 3602 qa34 6:=trC 0xc50080cb2041471413462c338c z182 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z436:V 32767 7702 qa34 7:=ePV (Q:=7702) (M:=32767) (A:=qa34) (K:=7) (Tz:=7702) (Uz:=25065) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(28539,7)]) (by decide +kernel) (bc z435 Nz) (by decide +kernel)
lemma z437:V 15708219 3014698 qa44 7:=trC 0x1041031454093063473c844a58e48b4cc54d5cf z436 (by decide +kernel)
lemma z438:V 13372659 788578 qa44 7:=trC 0x10600c04310928418a1c11c758548b4c25c8 z35 (by decide +kernel)
lemma z439:V 1911 35 qa30 4:=trC 0x86009043284007241245248 z42 (by decide +kernel)
lemma z440:V 53469 4233 qa30 4:=trC 0x860030c91841011c73853023c8 z40 (by decide +kernel)
lemma z441:V 60942 10250 qa30 4:=trC 0x860430c92842412c73853423c8 z40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z442:V 65535 14507 qa30 7:=ePV (Q:=14507) (M:=65535) (A:=qa30) (K:=7) (Tz:=14507) (Uz:=51028) (mQ:=qn31) (Gz:=133152) (Iz:=141474) (Lz:=[(1911,5),(53469,5),(60942,5)]) (by decide +kernel) (bc z439 (bc z440 (bc z441 Nz))) (by decide +kernel)
lemma z443:V 980925 180885 qa53 7:=trC 0xc30c210434b34930a38c3471451c630848f3cd44e4d0 z442 (by decide +kernel)
lemma z444:V 820025 33297 qa53 4:=trC 0xc60031091041012474853c24c8 z40 (by decide +kernel)
lemma z445:V 912411 51217 qa53 6:=trC 0xc50480c200b4844074c13ca3462c93834cc z182 (by decide +kernel)
lemma z446:V 1013790 149524 qa53 6:=trC 0xc50480c208b4844074c144a3462c938330c z182 (by decide +kernel)
lemma z447:V 15855 2181 qa53 6:=trC 0xc604c00300900418a1c734504b308 z187 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z448:V qn0 182933 qa53 9:=ePV (Q:=182933) (M:=qn0) (A:=qa53) (K:=9) (Tz:=182933) (Uz:=865642) (mQ:=qn32) (Gz:=qn8) (Iz:=579479841) (Lz:=[(980925,8),(820025,5),(912411,7),(1013790,7),(15855,7)]) (by decide +kernel) (bc z443 (bc z444 (bc z445 (bc z446 (bc z447 Nz))))) (by decide +kernel)
lemma z449:V 16510910 2771498 qa44 9:=trC 0x1040820811451432892871c62ca2c85935114d05d455250e38c50b54f5cd z448 (by decide +kernel)
lemma z450:V 24311 4130 qa72 6:=trC 0x10808200b08524708114a14438930330c306 z92 (by decide +kernel)
lemma z451:V 31710 4362 qa72 6:=trC 0x10608c0430c92441ca1811c738530b348 z187 (by decide +kernel)
lemma z452:V 28539 298 qa72 6:=trC 0x10c0030490c638a28110734438b342108345 z95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z453:V 32767 4394 qa72 8:=ePV (Q:=4394) (M:=32767) (A:=qa72) (K:=8) (Tz:=4394) (Uz:=28373) (mQ:=1125899906842623) (Gz:=133152) (Iz:=137313) (Lz:=[(24311,7),(31710,7),(28539,7)]) (by decide +kernel) (bc z450 (bc z451 (bc z452 Nz))) (by decide +kernel)
lemma z454:V 128991 16970 qa44 8:=trC 0x40f30b40d34c3ce40a186208207409 z453 (by decide +kernel)
lemma z455:V 30653 5652 qa34 6:=trC 0xc50080820cb20414734630338c z182 (by decide +kernel)
lemma z456:V 31710 4692 qa34 6:=trC 0xc50480c208b3442c738130a2062c930334c z182 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z457:V 32767 5716 qa34 8:=ePV (Q:=5716) (M:=32767) (A:=qa34) (K:=8) (Tz:=5716) (Uz:=27051) (mQ:=18014398509481983) (Gz:=2080) (Iz:=2145) (Lz:=[(30653,7),(31710,7)]) (by decide +kernel) (bc z455 (bc z456 Nz)) (by decide +kernel)
lemma z458:V 16240701 2506792 qa44 8:=trC 0x1040821031454093063873c844a58e48b50c54d5cf z457 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z459:V 16777215 3033706 qa44 11:=ePV (Q:=3033706) (M:=16777215) (A:=qa44) (K:=11) (Tz:=3033706) (Uz:=13743509) (mQ:=qn43) (Gz:=qn5) (Iz:=37086443747) (Lz:=[(245499,8),(15708219,8),(13372659,8),(16510910,10),(128991,9),(16240701,9)]) (by decide +kernel) (bc z434 (bc z437 (bc z438 (bc z449 (bc z454 (bc z458 Nz)))))) (by decide +kernel)
lemma z460:V 3968276889647 12425887786 us4094 11:=trC 0x905a1160d68f64e6d07529cb4875094c854a5cca577938157d48568d8 z459 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094:root 4094:=extension 4094 6 us4094 (fun w:Nat=>if w=4032 then qn19 else if w=258048 then qn20 else if w=16515072 then qn21 else if w=qn11 then qn22 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1305871385356,137506062344,7),(481036412050,343597450370,7),(1306542476596,206762411040,8),(1443411075090,1099511693314,7),(1443679576098,1374926405666,7),(1306139821852,1305737167880,8),(1443209699334,274945015810,7),(1306039158166,1168298214530,8),(893357989906,549755879426,7),(3834097380530,2270427153570,10),(2456721296432,2199023256608,7),(2820720558083,621696778242,7),(2855088685091,71949352994,8),(3968276889647,12425887786,11)]) (by decide +kernel) (bc z413 (bc z414 (bc z415 (bc z416 (bc z417 (bc z418 (bc z419 (bc z420 (bc z421 (bc z422 (bc z423 (bc z424 (bc z431 (bc z460 Nz)))))))))))))))
lemma z461:V 4088 784 qa25 7:=trC 0x1c91881060c52832422c1 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z462:V 4095 789 qa25 8:=ePV (Q:=789) (M:=4095) (A:=qa25) (K:=8) (Tz:=789) (Uz:=3306) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(4088,8)]) (by decide +kernel) (bc z461 Nz) (by decide +kernel)
lemma z463:V 30278556 4718868 qa73 8:=trC 0x4885cb0c22054c960c4c324644758a4c1484 z462 (by decide +kernel)
lemma z464:V 1911 577 qa83 7:=trC 0x289288247246244002 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z465:V 4095 2633 qa83 8:=ePV (Q:=2633) (M:=4095) (A:=qa83) (K:=8) (Tz:=2633) (Uz:=1462) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(1911,8)]) (by decide +kernel) (bc z464 Nz) (by decide +kernel)
lemma z466:V 912411 598033 qa73 8:=trC 0x48b3c940a4cc3474854c63880c3484 z465 (by decide +kernel)
lemma z467:V 3003 296 qa43 7:=trC 0x1c91081470c60050442c3002241 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z468:V 4095 1320 qa43 8:=ePV (Q:=1320) (M:=4095) (A:=qa43) (K:=8) (Tz:=1320) (Uz:=2775) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(3003,8)]) (by decide +kernel) (bc z467 Nz) (by decide +kernel)
lemma z469:V 16235520 5316608 qa73 8:=trC 0x4883c54474063442813032c25cc50958b54a z468 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z470:V qn1 5841205 qa73 12:=ePV (Q:=5841205) (M:=qn1) (A:=qa73) (K:=12) (Tz:=5841205) (Uz:=27713226) (mQ:=qn40) (Gz:=133152) (Iz:=145635) (Lz:=[(30278556,9),(912411,9),(16235520,9)]) (by decide +kernel) (bc z463 (bc z466 (bc z469 Nz))) (by decide +kernel)
lemma z471:V 67612438462 11341464746 (inpA 3055) 12:=trC 0x7136d265069175468e64d68b38c6cf6892482466876ca8988577d58168d91041030411026c5 z470 (by decide +kernel)
lemma sol3055:root 3055:=killP (Ms:=67612438462) (Ks:=12) (by decide +kernel) z471
lemma z472:V 978432 164864 qa20 7:=trC 0x3893483c72862452c44834424c1 z24 (by decide +kernel)
lemma z473:V 30471 5122 qa20 7:=trC 0x389348307286245384 z24 (by decide +kernel)
lemma z474:V 905437 102472 qa20 8:=trC 0x38338648918c30130440710a3c23054c84cb z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z475:V qn0 234602 qa20 11:=ePV (Q:=234602) (M:=qn0) (A:=qa20) (K:=11) (Tz:=234602) (Uz:=813973) (mQ:=qn32) (Gz:=133152) (Iz:=141539) (Lz:=[(978432,8),(30471,8),(905437,9)]) (by decide +kernel) (bc z472 (bc z473 (bc z474 Nz))) (by decide +kernel)
lemma z476:V 54774414579 3229942946 (inpA 3063) 11:=trC 0x58f10389340b40788d7918897855d01448d444c4488ce7d28ca7c6 z475 (by decide +kernel)
lemma sol3063:root 3063:=killP (Ms:=54774414579) (Ks:=11) (by decide +kernel) z476
lemma z477:V 47883 14346 qa65 7:=trC 0x3c33023412c92c82470c6345304 z4 (by decide +kernel)
lemma z478:V 61152 10304 qa65 7:=trC 0x3c93883472c62852443833422c1 z24 (by decide +kernel)
lemma z479:V 56784 6208 qa65 7:=trC 0x3c93883072c62853c4383302281 z24 (by decide +kernel)
lemma z480:V 53469 4168 qa65 7:=trC 0x3c93883070c6085004383302381 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z481:V 65535 14410 qa65 10:=ePV (Q:=14410) (M:=65535) (A:=qa65) (K:=10) (Tz:=14410) (Uz:=51125) (mQ:=qn10) (Gz:=qn2) (Iz:=9054370) (Lz:=[(47883,8),(61152,8),(56784,8),(53469,8)]) (by decide +kernel) (bc z477 (bc z478 (bc z479 (bc z480 Nz)))) (by decide +kernel)
lemma z482:V 55616679987 3758161954 (inpA 2015) 10:=trC 0x8d088f78d7ce74c70b60964a4484077857c67c4783 z481 (by decide +kernel)
lemma sol2015:root 2015:=killP (Ms:=55616679987) (Ks:=10) (by decide +kernel) z482
lemma z483:V 3822 2154 qa28 7:=trC 0x1c31821412c92882470c6285244 z4 (by decide +kernel)
lemma z484:V 905424 98368 qa28 7:=trC 0x1c91083c63053844c3402481 z24 (by decide +kernel)
lemma z485:V 60 36 [3,48,21] 3:=trC 0xc2081144103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z486:V 63 39 [3,48,21] 4:=ePV (Q:=39) (M:=63) (A:=[3,48,21]) (K:=4) (Tz:=39) (Uz:=24) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(60,4)]) (by decide +kernel) (bc z485 Nz) (by decide +kernel)
lemma z487:V 438 278 qa9 4:=trC 0x1442060821031c51c1 z486 (by decide +kernel)
lemma z488:V 3126 2070 qa9 4:=trC 0x1442c6082103285281 z486 (by decide +kernel)
lemma z489:V 4088 2384 qa9 6:=trC 0x1432c12021092870c6244285 z212 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z490:V 4095 2390 qa9 8:=ePV (Q:=2390) (M:=4095) (A:=qa9) (K:=8) (Tz:=2390) (Uz:=1705) (mQ:=qn24) (Gz:=133152) (Iz:=137443) (Lz:=[(438,5),(3126,5),(4088,7)]) (by decide +kernel) (bc z487 (bc z488 (bc z489 Nz))) (by decide +kernel)
lemma z491:V 48059 35114 qa28 8:=trC 0x1c63cc0c33c910430a3c71c534b308 z490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z492:V qn0 231786 qa28 11:=ePV (Q:=231786) (M:=qn0) (A:=qa28) (K:=11) (Tz:=231786) (Uz:=816789) (mQ:=qn32) (Gz:=133152) (Iz:=141539) (Lz:=[(3822,8),(905424,8),(48059,9)]) (by decide +kernel) (bc z483 (bc z484 (bc z491 Nz))) (by decide +kernel)
lemma z493:V 55629843699 3766748322 (inpA 2045) 11:=trC 0x2c88d47501445cc28789370f10358b58579160d8895c67d264e8ca z492 (by decide +kernel)
lemma sol2045:root 2045:=killP (Ms:=55629843699) (Ks:=11) (by decide +kernel) z493
lemma z494:V 25082033600 3288401024 (inpA 3039) 10:=trC 0x89080f78d7ce40c80b7897ca708687605646804783681702 z481 (by decide +kernel)
lemma sol3039:root 3039:=killP (Ms:=25082033600) (Ks:=10) (by decide +kernel) z494
lemma z495:V 503441310 67175562 (inpA 3070) 10:=trC 0x11008f0cd04e40c08b10904a7086876c56460846c3041702 z481 (by decide +kernel)
lemma sol3070:root 3070:=killP (Ms:=503441310) (Ks:=10) (by decide +kernel) z495
lemma z496:V 65431146300 9193915432 (inpA 3567) 10:=trC 0x6d070f68d74e84c88b8098ca8c8887805846803801842 z481 (by decide +kernel)
lemma sol3567:root 3567:=killP (Ms:=65431146300) (Ks:=10) (by decide +kernel) z496
lemma z497:V 511182750 69207178 (inpA 3581) 10:=trC 0x25020f28d1ce54c50b5894ca6c8687705646701 z481 (by decide +kernel)
lemma sol3581:root 3581:=killP (Ms:=511182750) (Ks:=10) (by decide +kernel) z497
lemma z498:V 42540468711 3833856162 (inpA 3951) 11:=trC 0x6486500447cc68751320f80b60551168d7897465d27ce7428ca z492 (by decide +kernel)
lemma sol3951:root 3951:=killP (Ms:=42540468711) (Ks:=11) (by decide +kernel) z498
lemma z499:V 255591375 69468298 (inpA 3959) 10:=trC 0x4d050f48d54e1cc20b1896486876056c6044 z481 (by decide +kernel)
lemma sol3959:root 3959:=killP (Ms:=255591375) (Ks:=10) (by decide +kernel) z499
lemma z500:V 57811619840 1686437888 (inpA 4015) 10:=trC 0x61070f68d74e78c88b8098ca6884077054464845835015c2 z481 (by decide +kernel)
lemma sol4015:root 4015:=killP (Ms:=57811619840) (Ks:=10) (by decide +kernel) z500
lemma z501:V 25087968704 3288597632 (inpA 4029) 10:=trC 0x19020f28d1ce48c50b5894ca6086877056467848038817c2 z481 (by decide +kernel)
lemma sol4029:root 4029:=killP (Ms:=25087968704) (Ks:=10) (by decide +kernel) z501
lemma z502:V 28115776 11010112 qa66 7:=trC 0x4c94874082464c44856035c1542 z13 (by decide +kernel)
lemma z503:V 777239 672786 qa66 8:=trC 0x4cc3c340944610a0473c438b3824c8305 z69 (by decide +kernel)
lemma z504:V 1013790 679962 qa66 8:=trC 0x4c640348c44938548234b30838448138a407 z33 (by decide +kernel)
lemma z505:V 979997 680984 qa66 8:=trC 0x4c63c348c4490020cb3c838438134a307 z33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z506:V qn1 12215386 qa66 12:=ePV (Q:=12215386) (M:=qn1) (A:=qa66) (K:=12) (Tz:=12215386) (Uz:=21339045) (mQ:=qn41) (Gz:=qn2) (Iz:=9320676) (Lz:=[(28115776,8),(777239,9),(1013790,9),(979997,9)]) (by decide +kernel) (bc z502 (bc z503 (bc z504 (bc z505 Nz)))) (by decide +kernel)
lemma z507:V 51266718703 12425887914 (inpA 2031) 12:=trC 0x7546106d36516922ca1862c91c72c82c55cf6cb54e74c50d8d97958587d6817 z506 (by decide +kernel)
lemma sol2031:root 2031:=killP (Ms:=51266718703) (Ks:=12) (by decide +kernel) z507
lemma z508:V 64356093691 12358780074 (inpA 3965) 12:=trC 0x1d41902532d129264a6066c97477080456026037cf78b84e8cc88d719655558 z506 (by decide +kernel)
lemma sol3965:root 3965:=killP (Ms:=64356093691) (Ks:=12) (by decide +kernel) z508
lemma z509:V 1911 834 qa14 7:=trC 0x189107148086004045283041242 z13 (by decide +kernel)
lemma z510:V 28791 12354 qa14 7:=trC 0x189107148086004045383301342 z13 (by decide +kernel)
lemma z511:V 56784 6464 qa14 7:=trC 0x1891c71083863c43052832c1302 z13 (by decide +kernel)
lemma z512:V 61152 10816 qa14 7:=trC 0x1891c71483863c43452832c1242 z13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z513:V 65535 15178 qa14 10:=ePV (Q:=15178) (M:=65535) (A:=qa14) (K:=10) (Tz:=15178) (Uz:=50357) (mQ:=qn31) (Gz:=qn2) (Iz:=9054370) (Lz:=[(1911,8),(28791,8),(56784,8),(61152,8)]) (by decide +kernel) (bc z509 (bc z510 (bc z511 (bc z512 Nz)))) (by decide +kernel)
lemma z514:V 61218459705 9674489896 (inpA 3067) 10:=trC 0x4073054483c63033c43c288f78d8d084e58b4895cc54a z513 (by decide +kernel)
lemma sol3067:root 3067:=killP (Ms:=61218459705) (Ks:=10) (by decide +kernel) z514
lemma z515:V 61218229881 9674425384 (inpA 3069) 10:=trC 0x2872852c824628324424288f78d8d084e58b4895cc54a z513 (by decide +kernel)
lemma sol3069:root 3069:=killP (Ms:=61218229881) (Ks:=10) (by decide +kernel) z515
lemma z516:V 16361717775 11880628234 (inpA 3823) 10:=trC 0x6876056486c604450f48d4d054e80b7897cc84a z513 (by decide +kernel)
lemma sol3823:root 3823:=killP (Ms:=16361717775) (Ks:=10) (by decide +kernel) z516
lemma z517:V 879424 532800 qa67 7:=trC 0x4c94074883862c43452434014c2 z13 (by decide +kernel)
lemma z518:V 638156819 101220370 qa67 7:=trC 0x4c64043c53c3041749687648 z19 (by decide +kernel)
lemma z519:V 204 132 qa10 3:=trC 0x1c41831c2181 z9 (by decide +kernel)
lemma z520:V 39312 6288 qa10 4:=trC 0x1c43c62c2103305201 z17 (by decide +kernel)
lemma z521:V 56797 6292 qa10 7:=trC 0x1c43c71c12ca3c53880823c630938330c z145 (by decide +kernel)
lemma z522:V 4095 2708 qa10 7:=trC 0x1c414714110a1c504808214b2c60892c3 z145 (by decide +kernel)
lemma z523:V 48048 6800 qa10 6:=trC 0x1491073c23433012c5246244 z123 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z524:V 65535 6804 qa10 9:=ePV (Q:=6804) (M:=65535) (A:=qa10) (K:=9) (Tz:=6804) (Uz:=58731) (mQ:=qn10) (Gz:=qn8) (Iz:=579213605) (Lz:=[(204,4),(39312,5),(56797,8),(4095,8),(48048,7)]) (by decide +kernel) (bc z519 (bc z520 (bc z521 (bc z522 (bc z523 Nz))))) (by decide +kernel)
lemma z525:V 1004438432 55083264 qa67 9:=trC 0x4c84464873c57506ce70f64d2444c220344160c58a5cb509 z524 (by decide +kernel)
lemma z526:V 24870935 21528594 qa67 8:=trC 0x4cc4434093c610a44104744460b582548505 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z527:V qn30 122200402 qa67 13:=ePV (Q:=122200402) (M:=qn30) (A:=qa67) (K:=13) (Tz:=122200402) (Uz:=951541421) (mQ:=qn44) (Gz:=qn2) (Iz:=9582949) (Lz:=[(879424,8),(638156819,8),(1004438432,10),(24870935,9)]) (by decide +kernel) (bc z517 (bc z518 (bc z525 (bc z526 Nz)))) (by decide +kernel)
lemma z528:V 59993193975 3833922722 (inpA 2039) 13:=trC 0x5d444f2ca8de1458d951250d20881c69749050b18679a8d569340e8c989d18489889188c8c77db796 z527 (by decide +kernel)
lemma sol2039:root 2039:=killP (Ms:=59993193975) (Ks:=13) (by decide +kernel) z528
lemma z529:V 484456448 71311360 qa54 7:=trC 0x6c97086875865c55443033422c1 z24 (by decide +kernel)
lemma z530:V 449852416 37756928 qa54 7:=trC 0x6c97086475865c5504303342281 z24 (by decide +kernel)
lemma z531:V 242450656 104890432 qa54 8:=trC 0x6c31c644958c6411c43c750a6823c540854b z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z532:V 63 25 [3,12,21] 3:=ePV (Q:=25) (M:=63) (A:=[3,12,21]) (K:=3) (Tz:=25) (Uz:=38) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z533:V 219 81 qa17 3:=trC 0x1c6104185183 z532 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z534:V 511 117 qa17 5:=ePV (Q:=117) (M:=511) (A:=qa17) (K:=5) (Tz:=117) (Uz:=394) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(219,4)]) (by decide +kernel) (bc z533 Nz) (by decide +kernel)
lemma z535:V 60942 11274 qa11 5:=trC 0x3883c93472852c6244082243241 z534 (by decide +kernel)
lemma z536:V 30471 13314 qa11 6:=trC 0x383301342289287248386304345 z212 (by decide +kernel)
lemma z537:V 30576 13344 qa11 6:=trC 0x383301342289287248286104285 z212 (by decide +kernel)
lemma z538:V 216 80 qa17 3:=trC 0x1c2181104103 z0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z539:V 511 116 qa17 6:=ePV (Q:=116) (M:=511) (A:=qa17) (K:=6) (Tz:=116) (Uz:=395) (mQ:=qn0) (Gz:=32) (Iz:=34) (Lz:=[(216,4)]) (by decide +kernel) (bc z538 Nz) (by decide +kernel)
lemma z540:V 56589 7176 qa11 6:=trC 0x3883c93070820c32852c63c4 z539 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z541:V 65535 15402 qa11 9:=ePV (Q:=15402) (M:=65535) (A:=qa11) (K:=9) (Tz:=15402) (Uz:=50133) (mQ:=qn6) (Gz:=qn2) (Iz:=9054371) (Lz:=[(60942,6),(30471,7),(30576,7),(56589,7)]) (by decide +kernel) (bc z535 (bc z536 (bc z537 (bc z540 Nz)))) (by decide +kernel)
lemma z542:V 795869943 121634898 qa54 9:=trC 0x6cf75064d68e1c724814524658b60c50954a544 z541 (by decide +kernel)
lemma z543:V 61695 12298 qa11 6:=trC 0x38c3c330934618a1c11073443cb342345 z95 (by decide +kernel)
lemma z544:V 65520 14592 qa11 6:=trC 0x38c3c334930618a1c1307104382308345 z95 (by decide +kernel)
lemma z545:V 65295 14602 qa11 7:=trC 0x3863cc30334930430a0472853cb342308 z35 (by decide +kernel)
def tc546:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (28722,4,[50,4114,8226])) (.bZ 80 (.leaf (28707,4,[3,35,4097,8226])) (.leaf (36873,3,[9,32776])))) (.bZ 160 (.leaf (43520,3,[2560,34816])) (.bZ 200 (.leaf (29456,4,[784,4368,8704,8960])) (.leaf (36873,3,[9,4097]))))) (.bZ 360 (.bZ 280 (.leaf (43520,3,[2560,8704])) (.bZ 320 (.leaf (28710,4,[6,32,4102,8226])) (.leaf (20505,4,[9,24,4113])))) (.bZ 400 (.leaf (41006,4,[14,46,8226,32776])) (.bZ 440 (.leaf (4369,3,[1,257,272])) (.leaf (65295,7,[15,3855,4353,8706,34824])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (28688,3,[16,4112,20496])) (.bZ 560 (.leaf (13059,4,[3,768,8706])) (.leaf (65295,7,[3840,3855,4353,8706,34824])))) (.bZ 640 (.leaf (61152,4,[3584,8736,35040])) (.bZ 680 (.leaf (13059,4,[3,768,4353])) (.leaf (61695,6,[240,4113,8226,8239,32904]))))) (.bZ 840 (.bZ 760 (.leaf (29953,4,[1,1281,4353,9472])) (.bZ 800 (.leaf (65520,6,[240,4368,7952,8736,34944])) (.leaf (2702,3,[14,514,2184,2560])))) (.bZ 920 (.bZ 880 (.leaf (61695,6,[15,4113,8226,32904,33016])) (.leaf (65039,7,[15,4097,7681,8706,34824]))) (.bZ 960 (.leaf (28704,3,[32,8224,24608])) (.leaf (65295,7,[15,3840,8706,34824,39177])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc546:treeOK 65535 14602 tc546=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z546:V 65535 14602 qa11 9:=ePX (Q:=14602) (M:=65535) (A:=qa11) (K:=9) (Tz:=14602) (Uz:=50933) (mQ:=qn10) (Gz:=133152) (Iz:=137378) (Lz:=[(61695,7),(65520,7),(65295,8)]) (speedPick (marker5 tc546) oc546) (by decide +kernel) (bc z543 (bc z544 (bc z545 Nz))) (by decide +kernel)
lemma z547:V 772529175 101220370 qa54 9:=trC 0x6cf75064d68e6476c82852c628444b4cc74940a z546 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z548:V qn30 122200402 qa54 13:=ePV (Q:=122200402) (M:=qn30) (A:=qa54) (K:=13) (Tz:=122200402) (Uz:=951541421) (mQ:=qn44) (Gz:=qn8) (Iz:=596527461) (Lz:=[(484456448,8),(449852416,8),(242450656,9),(795869943,10),(772529175,10)]) (by decide +kernel) (bc z529 (bc z530 (bc z531 (bc z542 (bc z547 Nz))))) (by decide +kernel)
lemma z549:V 59993193975 3833922722 (inpA 3807) 13:=trC 0x81c38d20851269779a38b18649061589d10440e3896938987db40c3874d17968de38560f4ca8948d9 z548 (by decide +kernel)
lemma sol3807:root 3807:=killP (Ms:=59993193975) (Ks:=13) (by decide +kernel) z549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z550:V 511 247 qa42 5:=ePV (Q:=247) (M:=511) (A:=qa42) (K:=5) (Tz:=247) (Uz:=264) (mQ:=16383) (Gz:=32) (Iz:=32) (Lz:=[(365,5)]) (by decide +kernel) (bc z142 Nz) (by decide +kernel)
lemma z551:V 47883 14859 qa5 5:=trC 0xc33073c93483c42c6245 z550 (by decide +kernel)
lemma z552:V 219 139 qa45 4:=trC 0x41860020031c51c1 z17 (by decide +kernel)
lemma z553:V 365 269 qa45 4:=trC 0x4186002205181 z17 (by decide +kernel)
lemma z554:V 2885 773 qa45 4:=trC 0x41862422052c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z555:V 4095 1935 qa45 7:=ePV (Q:=1935) (M:=4095) (A:=qa45) (K:=7) (Tz:=1935) (Uz:=2160) (mQ:=qn9) (Gz:=133152) (Iz:=141474) (Lz:=[(219,5),(365,5),(2885,5)]) (by decide +kernel) (bc z552 (bc z553 (bc z554 Nz))) (by decide +kernel)
lemma z556:V 48059 14875 qa5 7:=trC 0x20710430a1032c91c63cc30830534b z555 (by decide +kernel)
lemma z557:V 1911 595 qa5 6:=trC 0x8089047082283241286284 z123 (by decide +kernel)
lemma z558:V 3549 2137 qa5 6:=trC 0x80890c70822832c10c62c4 z123 (by decide +kernel)
lemma z559:V 119 83 qa79 4:=trC 0x4086103185181 z17 (by decide +kernel)
lemma z560:V 221 89 qa79 4:=trC 0x40860021031851c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z561:V 4095 859 qa79 7:=ePV (Q:=859) (M:=4095) (A:=qa79) (K:=7) (Tz:=859) (Uz:=3236) (mQ:=qn3) (Gz:=2080) (Iz:=2210) (Lz:=[(119,5),(221,5)]) (by decide +kernel) (bc z559 (bc z560 Nz)) (by decide +kernel)
lemma z562:V 61695 12379 qa5 7:=trC 0x30938b3cc34a z561 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z563:V 65535 14939 qa5 9:=ePV (Q:=14939) (M:=65535) (A:=qa5) (K:=9) (Tz:=14939) (Uz:=50596) (mQ:=qn6) (Gz:=qn8) (Iz:=562702435) (Lz:=[(47883,6),(48059,8),(1911,7),(3549,7),(61695,8)]) (by decide +kernel) (bc z551 (bc z556 (bc z557 (bc z558 (bc z562 Nz))))) (by decide +kernel)
lemma z564:V 1014750 217430 qa21 9:=trC 0x412c940d1850c334b48f2c72c448c4d024848240a44e406 z563 (by decide +kernel)
lemma z565:V 642067 115730 qa21 7:=trC 0x460044033c14c22c9287388 z19 (by decide +kernel)
lemma z566:V 2827 778 qa84 4:=trC 0x440062432052c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z567:V 4095 1838 qa84 7:=ePV (Q:=1838) (M:=4095) (A:=qa84) (K:=7) (Tz:=1838) (Uz:=2257) (mQ:=qn3) (Gz:=32) (Iz:=34) (Lz:=[(2827,5)]) (by decide +kernel) (bc z566 Nz) (by decide +kernel)
lemma z568:V 754423 229462 qa21 7:=trC 0x10418618524824740a3c94cc44b z567 (by decide +kernel)
lemma z569:V 28539 17746 qa21 8:=trC 0x4b0080c218a147201144149343386 z125 (by decide +kernel)
lemma z570:V 15855 5446 qa21 8:=trC 0x4b0080c208518a147201204343306 z125 (by decide +kernel)
lemma z571:V 885627 98642 qa21 8:=trC 0x4c0030c910618a1010c740b3c24884c5 z69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z572:V qn0 251222 qa21 11:=ePV (Q:=251222) (M:=qn0) (A:=qa21) (K:=11) (Tz:=251222) (Uz:=797353) (mQ:=qn32) (Gz:=qn5) (Iz:=37086705889) (Lz:=[(1014750,10),(642067,8),(754423,8),(28539,9),(15855,9),(885627,9)]) (by decide +kernel) (bc z564 (bc z565 (bc z568 (bc z569 (bc z570 (bc z571 Nz)))))) (by decide +kernel)
lemma z573:V 63366237947 11821909162 (inpA 3966) 11:=trC 0x1041451431c71c62892ca2c87d17908938d48528cc88b58e5cf54d z572 (by decide +kernel)
lemma sol3966:root 3966:=killP (Ms:=63366237947) (Ks:=11) (by decide +kernel) z573
lemma z574:V 15744480 3147072 qa46 6:=trC 0x3063452c72885825c154350428a2cb30c z220 (by decide +kernel)
lemma z575:V 439712 132352 qa46 7:=trC 0x3093482874464853c4343302441 z24 (by decide +kernel)
lemma z576:V 236768 132160 qa46 7:=trC 0x3092c82874464053c42c3282441 z24 (by decide +kernel)
lemma z577:V 236551 132098 qa46 7:=trC 0x3092c82874464053c4 z24 (by decide +kernel)
lemma z578:V 24141559 3163218 qa46 9:=trC 0x30b2ca30938c1c71c61c538838458f54e50d610 z370 (by decide +kernel)
lemma z579:V 3003 2689 qa16 5:=trC 0x1421011c31481070c92452c6 z217 (by decide +kernel)
lemma z580:V 3822 2692 qa16 5:=trC 0x1421811c31481470c92452842c6 z217 (by decide +kernel)
lemma z581:V 30471 4613 qa16 6:=trC 0x343049246381347284302388305 z85 (by decide +kernel)
def tc582:TreeB:=(.bZ 440 (.bZ 200 (.bZ 80 (.bZ 40 (.leaf (1542,3,[6,1028])) (.leaf (37008,3,[4112,36864]))) (.bZ 120 (.leaf (204,3,[12,68])) (.bZ 160 (.leaf (13056,3,[4352,12288])) (.leaf (771,3,[257,768]))))) (.bZ 320 (.bZ 240 (.leaf (153,3,[9,136])) (.bZ 280 (.leaf (204,3,[12,136])) (.leaf (13056,3,[768,4352])))) (.bZ 360 (.leaf (20503,3,[7,4113,20484])) (.bZ 400 (.leaf (3822,5,[14,1092,2190,3584])) (.leaf (30583,6,[7,819,1792,4369])))))) (.bZ 640 (.bZ 520 (.bZ 480 (.leaf (48048,5,[4368,6928,34944,45056])) (.leaf (3822,5,[14,1092,1638,3584]))) (.bZ 560 (.leaf (3822,6,[1092,2184,3584,3598])) (.bZ 600 (.leaf (48048,6,[2816,34944,39312,45056])) (.leaf (3003,5,[11,187,273,2184]))))) (.bZ 760 (.bZ 680 (.leaf (48048,5,[2816,4368,13104,45056])) (.bZ 720 (.leaf (3822,5,[1092,2184,3584,3808])) (.leaf (3003,4,[11,51,273])))) (.bZ 800 (.leaf (53439,6,[15,4113,32904,37017,53252])) (.bZ 840 (.leaf (61695,6,[15,20565,37017,61440])) (.leaf (30519,7,[7,1799,4369,17412,28672])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc582:treeOK 65535 6789 tc582=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z582:V 65535 6789 qa16 9:=ePX (Q:=6789) (M:=65535) (A:=qa16) (K:=9) (Tz:=6789) (Uz:=58746) (mQ:=qn10) (Gz:=qn2) (Iz:=9058531) (Lz:=[(3003,6),(48048,6),(3822,6),(30471,7)]) (speedPick (marker5 tc582) oc582) (by decide +kernel) (bc z579 (bc z218 (bc z580 (bc z581 Nz)))) (by decide +kernel)
lemma z583:V 32472000 2769216 qa46 9:=trC 0x3063472c538858e5cf54d61044a48b4094cc5c2403581444 z582 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z584:V qn1 3818834 qa46 12:=ePV (Q:=3818834) (M:=qn1) (A:=qa46) (K:=12) (Tz:=3818834) (Uz:=29735597) (mQ:=qn40) (Gz:=qn5) (Iz:=37087234341) (Lz:=[(15744480,7),(439712,8),(236768,8),(236551,8),(24141559,10),(32472000,10)]) (by decide +kernel) (bc z574 (bc z575 (bc z576 (bc z577 (bc z578 (bc z583 Nz)))))) (by decide +kernel)
lemma z585:V 59992968695 3833857186 (inpA 3831) 12:=trC 0x50d81720869280e10489828971370b79518661088f1858d92ca75474c7d6707651 z584 (by decide +kernel)
lemma sol3831:root 3831:=killP (Ms:=59992968695) (Ks:=12) (by decide +kernel) z585
lemma z586:V 3148803 3146754 qa47 4:=trC 0x5040062825432852c1 z17 (by decide +kernel)
lemma z587:V 7576583 3277826 qa47 7:=trC 0x5040073c128a58508844230b546449403 z145 (by decide +kernel)
lemma z588:V 22708245 1703952 qa47 7:=trC 0x5095876080060843c34414c2 z13 (by decide +kernel)
lemma z589:V 19942419 3163154 qa47 7:=trC 0x5066045452833812c23895472c8 z19 (by decide +kernel)
lemma z590:V 20565600 3687488 qa47 8:=trC 0x50b3c814250554a4074012c460c4c9543386 z125 (by decide +kernel)
lemma z591:V 2600 544 qa74 3:=trC 0x2442c3242141 z9 (by decide +kernel)
lemma z592:V 4088 1648 qa74 6:=trC 0x2480c92c52822c3241 z120 (by decide +kernel)
lemma z593:V 1731 1602 qa74 4:=trC 0x2440061822831851c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z594:V 4095 1650 qa74 8:=ePV (Q:=1650) (M:=4095) (A:=qa74) (K:=8) (Tz:=1650) (Uz:=2445) (mQ:=qn24) (Gz:=133152) (Iz:=145508) (Lz:=[(2600,4),(4088,7),(1731,5)]) (by decide +kernel) (bc z591 (bc z592 (bc z593 Nz))) (by decide +kernel)
lemma z595:V 11545963 3147074 qa47 8:=trC 0x50a1442875cc14320634954b5455c8 z594 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z596:V qn1 3818834 qa47 12:=ePV (Q:=3818834) (M:=qn1) (A:=qa47) (K:=12) (Tz:=3818834) (Uz:=29735597) (mQ:=qn40) (Gz:=qn5) (Iz:=38177753383) (Lz:=[(3148803,5),(7576583,8),(22708245,8),(19942419,8),(20565600,9),(11545963,9)]) (by decide +kernel) (bc z586 (bc z587 (bc z588 (bc z589 (bc z590 (bc z595 Nz)))))) (by decide +kernel)
lemma z597:V 59992968695 3833857186 (inpA 3999) 12:=trC 0x79561018648b89810471370958e81769270878d7d66517074cc8d970575474a88f z596 (by decide +kernel)
lemma sol3999:root 3999:=killP (Ms:=59992968695) (Ks:=12) (by decide +kernel) z597
lemma z598:V 59992968695 3833857186 (inpA 4023) 12:=trC 0x49519060678b49808421368980e10379270888d6966022d17478cc4d94c571464a7cf z596 (by decide +kernel)
lemma sol4023:root 4023:=killP (Ms:=59992968695) (Ks:=12) (by decide +kernel) z598
lemma z599:V 51266715695 12425887786 (inpA 2046) 11:=trC 0x14208414574760668964a6c85d14905135528cc78b80e7cf84d z572 (by decide +kernel)
lemma sol2046:root 2046:=killP (Ms:=51266715695) (Ks:=11) (by decide +kernel) z599
lemma z600:V 48059 14602 qa10 7:=trC 0x1c63cc0c33c910430a3c71c534b308 z35 (by decide +kernel)
lemma z601:V 53469 4168 qa10 7:=trC 0x1c91080c60050843c3302381 z24 (by decide +kernel)
lemma z602:V 61152 10304 qa10 7:=trC 0x1c91482c62452843c3342381 z24 (by decide +kernel)
lemma z603:V 4095 2378 qa10 8:=trC 0x1c310610918c0c10471ca z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z604:V 65535 14666 qa10 10:=ePV (Q:=14666) (M:=65535) (A:=qa10) (K:=10) (Tz:=14666) (Uz:=50869) (mQ:=qn6) (Gz:=qn2) (Iz:=8792226) (Lz:=[(48059,8),(53469,8),(61152,8),(4095,9)]) (by decide +kernel) (bc z600 (bc z601 (bc z602 (bc z603 Nz)))) (by decide +kernel)
lemma z605:V 54774411315 3229941794 (inpA 2043) 10:=trC 0x4488d01445cc40788f10358b30578d4893467ce4ca z604 (by decide +kernel)
lemma sol2043:root 2043:=killP (Ms:=54774411315) (Ks:=10) (by decide +kernel) z605
lemma z606:V 54774411315 3229941794 (inpA 3963) 10:=trC 0x3484d00447cc40758f10388b30548d7894465ce4428ca z604 (by decide +kernel)
lemma sol3963:root 3963:=killP (Ms:=54774411315) (Ks:=10) (by decide +kernel) z606
lemma z607:V 54774411315 3229941794 (inpA 4027) 10:=trC 0x30801048478c40710f58388b34504d4c17c944644e5c28ca z604 (by decide +kernel)
lemma sol4027:root 4027:=killP (Ms:=54774411315) (Ks:=10) (by decide +kernel) z607
lemma z608:V 31710 8778 qa4 7:=trC 0x1c620c24918330434a38734138530b388 z37 (by decide +kernel)
lemma z609:V 918428 131592 qa4 7:=trC 0x1c92474464854c44c2481 z24 (by decide +kernel)
lemma z610:V 710304 132608 qa4 7:=trC 0x1c91482474463c54c4303282381 z24 (by decide +kernel)
lemma z611:V 473536 139328 qa4 7:=trC 0x1c94464854043033422c1 z24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z612:V qn0 140874 qa4 11:=ePV (Q:=140874) (M:=qn0) (A:=qa4) (K:=11) (Tz:=140874) (Uz:=907701) (mQ:=qn33) (Gz:=qn2) (Iz:=9320675) (Lz:=[(31710,8),(918428,8),(710304,8),(473536,8)]) (by decide +kernel) (bc z608 (bc z609 (bc z610 (bc z611 Nz)))) (by decide +kernel)
lemma z613:V 528222175 69469322 (inpA 3837) 11:=trC 0x20818624928a2876926106d371465150d6cb54e58f70c z612 (by decide +kernel)
lemma sol3837:root 3837:=killP (Ms:=528222175) (Ks:=11) (by decide +kernel) z613
lemma z614:V 15855 8485 qa21 7:=trC 0x460cc08900334a307281305 z37 (by decide +kernel)
lemma z615:V 473102 73732 qa21 7:=trC 0x490c80874064854442c3342301 z24 (by decide +kernel)
lemma z616:V 371723 73729 qa21 7:=trC 0x490c80074064853c42c3342281 z24 (by decide +kernel)
lemma z617:V 754423 589877 qa21 8:=trC 0x4608c1030091841ca1c104740544b4c23c8 z490 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z618:V qn0 598325 qa21 11:=ePV (Q:=598325) (M:=qn0) (A:=qa21) (K:=11) (Tz:=598325) (Uz:=450250) (mQ:=qn34) (Gz:=qn2) (Iz:=9058531) (Lz:=[(15855,8),(473102,8),(371723,8),(754423,9)]) (by decide +kernel) (bc z614 (bc z615 (bc z616 (bc z617 Nz)))) (by decide +kernel)
lemma z619:V 1040445374 604046506 (inpA 3838) 11:=trC 0x8210410310114538c40e3cd40b44f6917136d26507542076892482466ca z618 (by decide +kernel)
lemma sol3838:root 3838:=killP (Ms:=1040445374) (Ks:=11) (by decide +kernel) z619
lemma z620:V 63366237947 11821909162 (inpA 3935) 11:=trC 0x7c28c18847858431c72c62891ca7d12d07938d48928cc5cb58e78f54d z572 (by decide +kernel)
lemma sol3935:root 3935:=killP (Ms:=63366237947) (Ks:=11) (by decide +kernel) z620
lemma z621:V 918428 131348 qa4 6:=trC 0x1c34411c24870c82464c4 z212 (by decide +kernel)
lemma z622:V 710325 180244 qa4 6:=trC 0x1c530808244b1444473ca3c63893034cc z182 (by decide +kernel)
lemma z623:V 236775 165892 qa4 6:=trC 0x1c630c4491c428a3c73c530b408 z187 (by decide +kernel)
lemma z624:V 744150 149524 qa4 7:=trC 0x1c630c44918430a40704130538b4c8302 z37 (by decide +kernel)
lemma z625:V 14798 2308 qa4 7:=trC 0x1c91880860453032c2341 z24 (by decide +kernel)
lemma z626:V 947072 147712 qa4 7:=trC 0x1c92482474464c5484303382341 z24 (by decide +kernel)
lemma z627:V 951229 164116 qa4 8:=trC 0x1c324924c1c11c41071ca4423c54c848b z215 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z628:V qn0 182548 qa4 11:=ePV (Q:=182548) (M:=qn0) (A:=qa4) (K:=11) (Tz:=182548) (Uz:=866027) (mQ:=qn33) (Gz:=qn7) (Iz:=2374639700260) (Lz:=[(918428,7),(710325,7),(236775,7),(744150,8),(14798,8),(947072,8),(951229,9)]) (by decide +kernel) (bc z621 (bc z622 (bc z623 (bc z624 (bc z625 (bc z626 (bc z627 Nz))))))) (by decide +kernel)
lemma z629:V 66521911357 10267721768 (inpA 3579) 11:=trC 0x3c838730644a4090c30c23053048528117908d48936cd68c60b74f70e z628 (by decide +kernel)
lemma sol3579:root 3579:=killP (Ms:=66521911357) (Ks:=11) (by decide +kernel) z629
lemma z630:V 1542 516 qa18 3:=trC 0x244283281 z9 (by decide +kernel)
lemma z631:V 771 513 qa18 3:=trC 0x244203 z9 (by decide +kernel)
lemma z632:V 723723 199169 qa18 6:=trC 0x2482c70450064424034c1 z120 (by decide +kernel)
lemma z633:V 698880 166400 qa18 4:=trC 0x2443464422c33c54c1 z17 (by decide +kernel)
lemma z634:V 1911 581 qa18 7:=trC 0x249247288104245043 z13 (by decide +kernel)
lemma z635:V 768779 231937 qa18 8:=trC 0x24b0483424452ca0c73c14c420c3c9303406 z125 (by decide +kernel)
lemma z636:V 1048560 232000 qa18 9:=trC 0x2482062872c535030e2042c228324144c40a48b4c9 z524 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z637:V qn0 232005 qa18 11:=ePV (Q:=232005) (M:=qn0) (A:=qa18) (K:=11) (Tz:=232005) (Uz:=816570) (mQ:=qn34) (Gz:=qn39) (Iz:=147510175353319) (Lz:=[(1542,4),(771,4),(723723,7),(698880,5),(978446,8),(1911,8),(768779,9),(1048560,10)]) (by decide +kernel) (bc z630 (bc z631 (bc z632 (bc z633 (bc z146 (bc z634 (bc z635 (bc z636 Nz)))))))) (by decide +kernel)
lemma z638:V 63265549952 11284841600 (inpA 3575) 11:=trC 0x54a3c65426ce8525cc8485c47508d48c96c584164d7d158b7c758370f893 z637 (by decide +kernel)
lemma sol3575:root 3575:=killP (Ms:=63265549952) (Ks:=11) (by decide +kernel) z638
lemma z639:V 3647 2580 qa45 5:=trC 0x20c81071492452842c6 z217 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z640:V 4095 2708 qa45 6:=ePV (Q:=2708) (M:=4095) (A:=qa45) (K:=6) (Tz:=2708) (Uz:=1387) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(3647,6)]) (by decide +kernel) (bc z639 Nz) (by decide +kernel)
lemma z641:V 845625 565520 qa13 6:=trC 0x1442873ca1033c63894cc3c238534848b z640 (by decide +kernel)
lemma z642:V 455 326 qa42 4:=trC 0x40460821831c5201 z486 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z643:V 511 342 qa42 5:=ePV (Q:=342) (M:=511) (A:=qa42) (K:=5) (Tz:=342) (Uz:=169) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(455,5)]) (by decide +kernel) (bc z642 Nz) (by decide +kernel)
lemma z644:V 623219 557138 qa13 5:=trC 0x1031442461853c74c9408 z643 (by decide +kernel)
lemma z645:V 207 66 [12,48,192,170] 4:=trC 0x20841861c5 z209 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z646:V 255 66 [12,48,192,170] 5:=ePV (Q:=66) (M:=255) (A:=[12,48,192,170]) (K:=5) (Tz:=66) (Uz:=189) (mQ:=4095) (Gz:=32) (Iz:=32) (Lz:=[(207,5)]) (by decide +kernel) (bc z645 Nz) (by decide +kernel)
lemma z647:V 570443313 33554448 qa13 5:=trC 0x143285647282244386748 z646 (by decide +kernel)
lemma z648:V 36873 4104 qa5 3:=trC 0x20c13043c3 z0 (by decide +kernel)
lemma z649:V 1911 38 qa5 4:=trC 0x6089043044287241288242 z42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z650:V 65535 28718 qa5 8:=ePV (Q:=28718) (M:=65535) (A:=qa5) (K:=8) (Tz:=28718) (Uz:=36817) (mQ:=qn6) (Gz:=2080) (Iz:=2276) (Lz:=[(36873,4),(1911,5)]) (by decide +kernel) (bc z648 (bc z649 Nz)) (by decide +kernel)
lemma z651:V 771776247 234881110 qa13 8:=trC 0x10428938c30b38a14538838738664d7506cf68e z650 (by decide +kernel)
lemma z652:V 838861625 33554704 qa13 7:=trC 0x90c8107646705744643002241 z24 (by decide +kernel)
lemma z653:V 371723 40962 qa13 7:=trC 0x90c80473c64854042833422c1 z24 (by decide +kernel)
lemma z654:V 1911 834 qa5 5:=trC 0x2081108149145284246 z217 (by decide +kernel)
lemma z655:V 3549 2376 qa5 5:=trC 0x20810c31081092842c6 z217 (by decide +kernel)
lemma z656:V 61695 32842 qa5 6:=trC 0x608c0430c930438a3413c73cb342 z187 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z657:V 65535 35658 qa5 8:=ePV (Q:=35658) (M:=65535) (A:=qa5) (K:=8) (Tz:=35658) (Uz:=29877) (mQ:=qn6) (Gz:=133152) (Iz:=137378) (Lz:=[(1911,6),(3549,6),(61695,7)]) (by decide +kernel) (bc z654 (bc z655 (bc z656 Nz))) (by decide +kernel)
lemma z658:V 31388701 17473556 qa13 8:=trC 0xc30c210450d5cf58e6102855875065c860948b44a4cc z657 (by decide +kernel)
lemma z659:V 47883 14338 qa5 5:=trC 0x20c10c32082c72493053c4346 z217 (by decide +kernel)
lemma z660:V 53469 20612 qa5 5:=trC 0x20c11081071093053c4386 z217 (by decide +kernel)
lemma z661:V 4095 2214 qa5 7:=trC 0x60cc08904304404a2870411cb z37 (by decide +kernel)
def tc662:TreeB:=(.bZ 560 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (3084,3,[2056,3072])) (.bZ 80 (.leaf (39168,3,[2304,34816])) (.leaf (2570,3,[2056,2560])))) (.bZ 200 (.bZ 160 (.leaf (53469,5,[208,16596,32904,53248])) (.leaf (615,4,[68,96,546,608]))) (.bZ 240 (.leaf (37008,3,[144,32896])) (.leaf (204,3,[68,192]))))) (.bZ 400 (.bZ 320 (.leaf (53469,5,[208,16452,20565,53248])) (.bZ 360 (.leaf (53469,5,[208,16452,32904,53384])) (.leaf (2744,3,[176,544,2184,2560])))) (.bZ 480 (.bZ 440 (.leaf (204,3,[136,192])) (.leaf (56589,5,[3328,19716,34824,53248]))) (.bZ 520 (.leaf (47883,5,[2816,8706,13059,45056])) (.leaf (61695,6,[240,16452,24678,32904,61440])))))) (.bZ 840 (.bZ 680 (.bZ 600 (.leaf (53469,5,[208,32904,37017,53248])) (.bZ 640 (.leaf (61695,6,[240,16452,32904,61474])) (.leaf (2570,3,[514,2560])))) (.bZ 760 (.bZ 720 (.leaf (47883,5,[2816,8706,34824,47112])) (.leaf (56589,5,[3328,3341,17412,34824]))) (.bZ 800 (.leaf (4095,6,[240,546,1092,2184,3840])) (.leaf (47883,5,[8706,34824,45056,45067]))))) (.bZ 960 (.bZ 880 (.leaf (53469,4,[153,208,32904])) (.bZ 920 (.leaf (4095,7,[240,1092,2184,2730,3840])) (.leaf (1911,4,[112,546,1092,1792])))) (.bZ 1040 (.bZ 1000 (.leaf (1911,4,[546,1092,1792,1904])) (.leaf (47883,5,[2816,11010,34824,45056]))) (.bZ 1080 (.leaf (615,4,[100,512,546,608])) (.leaf (47883,6,[2816,8706,43530,45056])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc662:treeOK 65535 30886 tc662=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z662:V 65535 30886 qa5 9:=ePX (Q:=30886) (M:=65535) (A:=qa5) (K:=9) (Tz:=30886) (Uz:=34649) (mQ:=qn31) (Gz:=133152) (Iz:=137443) (Lz:=[(47883,6),(53469,6),(4095,8)]) (speedPick (marker5 tc662) oc662) (by decide +kernel) (bc z659 (bc z660 (bc z661 Nz))) (by decide +kernel)
lemma z663:V 503332335 234889542 qa13 9:=trC 0x28934c30b34a14530830730664d7106cf68e z662 (by decide +kernel)
lemma z664:V 13059 258 qa5 4:=trC 0x2304206343245 z209 (by decide +kernel)
lemma z665:V 1799 1286 qa5 4:=trC 0x4046082203245281 z486 (by decide +kernel)
def tc666:TreeB:=(.bZ 680 (.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (53469,4,[208,16452,32904,53248])) (.leaf (8263,4,[68,8192,8194,8258]))) (.bZ 120 (.leaf (771,3,[3,514])) (.leaf (771,3,[257,768])))) (.bZ 240 (.bZ 200 (.leaf (816,3,[544,560,768])) (.leaf (1638,4,[96,546,1536]))) (.bZ 280 (.leaf (1911,5,[112,546,1092,1792,1826])) (.leaf (1911,4,[112,512,546,1860]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (45243,4,[8226,8370,32904,45056])) (.leaf (819,5,[48,546,816]))) (.bZ 440 (.leaf (2730,4,[160,546,2560])) (.leaf (18183,5,[514,1792,17412,18176])))) (.bZ 560 (.bZ 520 (.leaf (61695,6,[240,8226,16452,32904,61440])) (.leaf (45243,5,[8226,32904,45056,45234]))) (.bZ 600 (.leaf (3003,5,[176,546,2184,2816,2850])) (.bZ 640 (.leaf (61695,6,[8226,8434,16452,32904,61440])) (.leaf (49356,3,[192,32904,49152]))))))) (.bZ 1000 (.bZ 840 (.bZ 760 (.bZ 720 (.leaf (8963,5,[8192,8195,8706])) (.leaf (1895,6,[96,546,1638,1792]))) (.bZ 800 (.leaf (869,5,[544,608,612,768])) (.leaf (45243,5,[8226,32904,45056,45232])))) (.bZ 920 (.bZ 880 (.leaf (63239,6,[1792,8706,17412,34560,61440])) (.leaf (3003,5,[176,512,546,2184,2816]))) (.bZ 960 (.leaf (65295,6,[8706,17412,20228,53004,61440])) (.leaf (30583,6,[112,119,1792,8738,17476]))))) (.bZ 1160 (.bZ 1080 (.bZ 1040 (.leaf (53469,4,[208,16452,32904,53384])) (.leaf (61695,6,[8434,16452,24678,32904,61440]))) (.bZ 1120 (.leaf (25863,5,[8194,9474,17412,25856])) (.leaf (3855,4,[514,3844,3848])))) (.bZ 1240 (.bZ 1200 (.leaf (2987,6,[160,546,2730,2816])) (.leaf (57589,6,[8432,16452,32896,41120,57344]))) (.bZ 1280 (.leaf (41913,6,[768,32904,40960,41504,41648])) (.bZ 1320 (.leaf (1911,6,[546,1092,1792,1904])) (.leaf (49671,5,[514,33280,49152,49668]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc666:treeOK 65535 36142 tc666=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z666:V 65535 36142 qa5 9:=ePX (Q:=36142) (M:=65535) (A:=qa5) (K:=9) (Tz:=36142) (Uz:=29393) (mQ:=qn31) (Gz:=2080) (Iz:=2340) (Lz:=[(13059,5),(1799,5)]) (speedPick (marker5 tc666) oc666) (by decide +kernel) (bc z664 (bc z665 Nz)) (by decide +kernel)
lemma z667:V 24871671 17465430 qa13 9:=trC 0x10450d58f54e6101451c71c624860944b40a4cc z666 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z668:V qn30 252354902 qa13 13:=ePV (Q:=252354902) (M:=qn30) (A:=qa13) (K:=13) (Tz:=252354902) (Uz:=821386921) (mQ:=3369993333393829974333376885877453834204643052817571560137951281151) (Gz:=9150170671482912) (Iz:=10008070072728038) (Lz:=[(845625,7),(623219,6),(570443313,6),(771776247,9),(838861625,8),(371723,8),(31388701,9),(503332335,10),(24871671,10)]) (by decide +kernel) (bc z641 (bc z644 (bc z647 (bc z651 (bc z652 (bc z653 (bc z658 (bc z663 (bc z667 Nz))))))))) (by decide +kernel)
lemma z669:V 64356335355 12358845610 (inpA 4030) 13:=trC 0x61530b18649079a10471840e30959389d1036d76cd24855285c79640c2474d17db24575978f4ca8948de z668 (by decide +kernel)
lemma sol4030:root 4030:=killP (Ms:=64356335355) (Ks:=13) (by decide +kernel) z669
lemma z670:V 3549 1157 qa16 6:=trC 0x1031891c61812872c42821082c5 z85 (by decide +kernel)
lemma z671:V 30471 9221 qa16 6:=trC 0x243049346041047304282248385 z85 (by decide +kernel)
lemma z672:V 57582 8324 qa16 7:=trC 0x1491883463853c40433c1 z24 (by decide +kernel)
lemma z673:V 45243 8321 qa16 7:=trC 0x1491081073463053c40430023c1 z24 (by decide +kernel)
lemma z674:V 61152 9344 qa16 7:=trC 0x1491883463853c42432822c1 z24 (by decide +kernel)
def tc675:TreeB:=(.bZ 200 (.bZ 80 (.bZ 40 (.leaf (12291,3,[4097,12288])) (.leaf (204,3,[12,136]))) (.bZ 120 (.leaf (153,3,[9,136])) (.bZ 160 (.leaf (26112,3,[17408,24576])) (.leaf (24814,5,[14,136,16452,24576]))))) (.bZ 320 (.bZ 240 (.leaf (24582,3,[6,16388])) (.bZ 280 (.leaf (12475,4,[11,51,4113])) (.leaf (204,3,[12,68])))) (.bZ 360 (.leaf (4095,6,[15,1092,2184,3857])) (.bZ 400 (.leaf (153,3,[9,17])) (.leaf (28384,5,[2176,3584,17472,24576]))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc675:treeOK 65535 9349 tc675=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z675:V 65535 9349 qa16 10:=ePX (Q:=9349) (M:=65535) (A:=qa16) (K:=10) (Tz:=9349) (Uz:=56186) (mQ:=qn37) (Gz:=qn8) (Iz:=579479779) (Lz:=[(3549,7),(30471,7),(57582,8),(45243,8),(61152,8)]) (speedPick (marker5 tc675) oc675) (by decide +kernel) (bc z670 (bc z671 (bc z672 (bc z673 (bc z674 Nz))))) (by decide +kernel)
lemma z676:V 511303710 69271562 (inpA 3835) 10:=trC 0x3863453c740868e64d6cf71050a4c954b58c0820810c3684 z675 (by decide +kernel)
lemma sol3835:root 3835:=killP (Ms:=511303710) (Ks:=10) (by decide +kernel) z676
lemma z677:V 396 260 qa48 3:=trC 0x841c2201 z9 (by decide +kernel)
lemma z678:V 688149 163860 qa48 4:=trC 0x840061024433c54c1 z17 (by decide +kernel)
lemma z679:V 1638 516 qa30 4:=trC 0x185281044242 z133 (by decide +kernel)
lemma z680:V 63 34 qa69 4:=trC 0x43005041044046 z133 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z681:V 511 226 qa69 5:=ePV (Q:=226) (M:=511) (A:=qa69) (K:=5) (Tz:=226) (Uz:=285) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc z680 Nz) (by decide +kernel)
lemma z682:V 53469 20612 qa30 5:=trC 0x821853881843073033863c9 z681 (by decide +kernel)
lemma z683:V 238 132 qa30 4:=trC 0x450c11841c2 z133 (by decide +kernel)
lemma z684:V 3598 516 qa30 4:=trC 0xc50412842c6242 z133 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z685:V 65535 21124 qa30 8:=ePV (Q:=21124) (M:=65535) (A:=qa30) (K:=8) (Tz:=21124) (Uz:=44411) (mQ:=qn37) (Gz:=qn2) (Iz:=9320611) (Lz:=[(1638,5),(53469,6),(238,5),(3598,5)]) (by decide +kernel) (bc z679 (bc z682 (bc z683 (bc z684 Nz)))) (by decide +kernel)
lemma z686:V 507375 166148 qa48 8:=trC 0x1c730b44f1453093cd1c62ca40e3c840c490 z685 (by decide +kernel)
lemma z687:V 709653 180244 qa48 6:=trC 0x880091073022833814453c64c4 z123 (by decide +kernel)
lemma z688:V 777239 182292 qa48 8:=trC 0x8b04800244a4073c14c430c309386 z125 (by decide +kernel)
lemma z689:V 980925 180500 qa48 9:=trC 0x880060c731028e28f28d08400220324144c28a48b4c9 z524 (by decide +kernel)
def tc690:TreeB:=(.bZ 1440 (.bZ 720 (.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (396,3,[132,384])) (.leaf (459008,3,[65792,262400]))) (.bZ 120 (.leaf (924,5,[528,792,896])) (.leaf (396,3,[12,264])))) (.bZ 240 (.bZ 200 (.leaf (557073,3,[524304,557056])) (.leaf (675840,3,[20480,540672]))) (.bZ 280 (.leaf (7174,5,[1024,3074,7168])) (.bZ 320 (.leaf (557077,5,[524304,557056,557073])) (.leaf (557073,3,[32769,557056])))))) (.bZ 520 (.bZ 440 (.bZ 400 (.leaf (295341,6,[416,262408,294912,294912,295209])) (.leaf (428,5,[32,296,416]))) (.bZ 480 (.leaf (393612,5,[262408,393216,393600])) (.leaf (6150,3,[2050,6144])))) (.bZ 600 (.bZ 560 (.leaf (360705,4,[65792,262400,360448])) (.leaf (6150,3,[6,2050]))) (.bZ 640 (.leaf (14798,6,[2114,8456,14336,14784])) (.bZ 680 (.leaf (688149,4,[21,32769,524304])) (.leaf (202758,5,[67586,196608,202752]))))))) (.bZ 1080 (.bZ 880 (.bZ 800 (.bZ 760 (.leaf (792,3,[528,768])) (.leaf (492015,6,[66018,98787,262408,491520]))) (.bZ 840 (.leaf (557073,3,[17,524304])) (.leaf (492015,6,[32801,66018,262408,491520,492002])))) (.bZ 960 (.bZ 920 (.leaf (1420,5,[1024,1288,1408])) (.leaf (743446,6,[67586,540688,720896,720918]))) (.bZ 1000 (.leaf (675840,3,[540672,655360])) (.bZ 1040 (.leaf (984030,5,[66498,262408,393228,983040])) (.leaf (426413,6,[416,262408,425984,426017])))))) (.bZ 1240 (.bZ 1160 (.bZ 1120 (.leaf (918428,6,[896,924,262408,524816])) (.leaf (236551,6,[7168,33793,67586,236544]))) (.bZ 1200 (.leaf (574481,5,[17408,33793,574464])) (.leaf (918428,6,[896,131204,524816,917504])))) (.bZ 1320 (.bZ 1280 (.leaf (557585,5,[512,529,524816])) (.leaf (984030,5,[66498,262408,590802,983040]))) (.bZ 1360 (.leaf (709653,6,[21504,33793,574481,688128])) (.bZ 1400 (.leaf (743442,6,[22528,67586,540688,720896])) (.leaf (990,6,[264,528,594,960])))))))) (.bZ 2160 (.bZ 1800 (.bZ 1600 (.bZ 1520 (.bZ 1480 (.leaf (14798,6,[448,2114,8456,14784])) (.leaf (105479,7,[7168,33793,98304,101379]))) (.bZ 1560 (.leaf (990,6,[594,792,960])) (.leaf (203909,6,[7168,67712,196608,199809])))) (.bZ 1680 (.bZ 1640 (.leaf (942096,4,[286720,540688,917504])) (.leaf (14798,6,[448,462,2114,8456]))) (.bZ 1720 (.leaf (709653,6,[21504,33793,540688,709632])) (.bZ 1760 (.leaf (439725,6,[416,33825,275720,425984])) (.leaf (743446,6,[22528,67586,202758,720896])))))) (.bZ 1960 (.bZ 1880 (.bZ 1840 (.leaf (23254,5,[2754,16912,23056])) (.leaf (777975,6,[21525,23552,33825,609010,753664]))) (.bZ 1920 (.leaf (708629,6,[20480,540688,675860,688128])) (.leaf (979997,6,[291848,324617,540688,950272])))) (.bZ 2040 (.bZ 2000 (.leaf (744471,7,[22550,23552,67586,540688,720896])) (.leaf (709653,5,[21504,33793,540688,557056]))) (.bZ 2080 (.leaf (709653,5,[21504,21525,540688,689153])) (.bZ 2120 (.leaf (14798,6,[448,8456,12684,14336])) (.leaf (108549,5,[10240,43009,67584,108544]))))))) (.bZ 2520 (.bZ 2320 (.bZ 2240 (.bZ 2200 (.leaf (426413,6,[32801,262408,425984,425997])) (.leaf (23060,4,[2560,4100,22528]))) (.bZ 2280 (.leaf (506895,5,[67586,277512,492545,506888])) (.leaf (709653,6,[21,21504,33793,540688])))) (.bZ 2400 (.bZ 2360 (.leaf (6308,5,[32,2208,6176])) (.leaf (295341,7,[416,32801,294912,295209]))) (.bZ 2440 (.leaf (15822,6,[1472,2114,8456,15360,15808])) (.bZ 2480 (.leaf (295200,3,[262400,294912])) (.leaf (14798,7,[2114,8456,14336,14784])))))) (.bZ 2720 (.bZ 2600 (.bZ 2560 (.leaf (709653,6,[33793,540688,688128,688149])) (.leaf (14798,6,[448,2114,10570,14336]))) (.bZ 2640 (.leaf (502789,6,[33793,67584,273408,491520,502784])) (.bZ 2680 (.leaf (15855,6,[480,2114,8456,15393])) (.leaf (777975,7,[23552,24311,68322,102115,541200]))))) (.bZ 2800 (.bZ 2760 (.leaf (979997,6,[291848,540688,950272,951297])) (.leaf (23558,6,[1024,2050,17408,23552]))) (.bZ 2840 (.leaf (675844,5,[540672,655360,675840])) (.bZ 2880 (.leaf (974869,6,[32769,286720,434181,688149,950272])) (.leaf (980925,7,[928,292104,541200,656020,950272])))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc690:treeOK qn0 182548 tc690=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z690:V qn0 182548 qa48 11:=ePX (Q:=182548) (M:=qn0) (A:=qa48) (K:=11) (Tz:=182548) (Uz:=866027) (mQ:=qn33) (Gz:=qn5) (Iz:=36013484455) (Lz:=[(396,4),(688149,5),(507375,9),(709653,7),(777239,9),(980925,10)]) (speedPick (marker5 tc690) oc690) (by decide +kernel) (bc z677 (bc z678 (bc z686 (bc z687 (bc z688 (bc z689 Nz)))))) (by decide +kernel)
lemma z691:V 66521665405 10267657256 (inpA 3582) 11:=trC 0xc30c21041452482072062892ca8528117908938d46cd68c60b70e74f z690 (by decide +kernel)
lemma sol3582:root 3582:=killP (Ms:=66521665405) (Ks:=11) (by decide +kernel) z691
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z692:V 4095 1847 qa33 7:=ePV (Q:=1847) (M:=4095) (A:=qa33) (K:=7) (Tz:=1847) (Uz:=2248) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc z121 Nz) (by decide +kernel)
lemma z693:V 908557 363533 qa55 7:=trC 0x48b38848508240a3072044cc3c94c63c3 z692 (by decide +kernel)
lemma z694:V 4088 1392 qa33 6:=trC 0x2882891072452462c2283241 z130 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z695:V 4095 1392 qa33 7:=ePV (Q:=1392) (M:=4095) (A:=qa33) (K:=7) (Tz:=1392) (Uz:=2703) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc z694 Nz) (by decide +kernel)
lemma z696:V 978656 306176 qa55 7:=trC 0x48b18238848544a1413474444cc3833c94c6 z695 (by decide +kernel)
lemma z697:V 855504 330768 qa55 6:=trC 0x4884c94074024831012852c64c4 z123 (by decide +kernel)
lemma z698:V 908752 363536 qa55 8:=trC 0x48b38818248540a3074812044cc3c93834c6 z125 (by decide +kernel)
lemma z699:V 56797 22733 qa11 7:=trC 0x38b38818508230a2072043cc3c93863c3 z692 (by decide +kernel)
lemma z700:V 30576 21056 qa11 5:=trC 0x384345306308349281242343 z140 (by decide +kernel)
lemma z701:V 60942 18956 qa11 6:=trC 0x3882890873452460443c22c33c1 z130 (by decide +kernel)
lemma z702:V 61152 19136 qa11 6:=trC 0x3882893452462443c22c3381 z130 (by decide +kernel)
lemma z703:V 53456 20672 qa11 4:=trC 0x3843c63021831c51c1 z17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z704:V 65535 23245 qa11 9:=ePV (Q:=23245) (M:=65535) (A:=qa11) (K:=9) (Tz:=23245) (Uz:=42290) (mQ:=qn6) (Gz:=qn8) (Iz:=613034209) (Lz:=[(56797,8),(30576,6),(60942,7),(61152,7),(53456,5)]) (by decide +kernel) (bc z699 (bc z700 (bc z701 (bc z702 (bc z703 Nz))))) (by decide +kernel)
lemma z705:V 1048335 371725 qa55 9:=trC 0x48f48b48744e44a44640d4094054d04cc4c8 z704 (by decide +kernel)
def tc706:TreeB:=(.bZ 1200 (.bZ 600 (.bZ 280 (.bZ 120 (.bZ 40 (.leaf (417792,3,[24576,139264])) (.bZ 80 (.leaf (26112,3,[8704,24576])) (.leaf (24582,3,[8194,24576])))) (.bZ 200 (.bZ 160 (.leaf (263504,5,[272,1280,1360])) (.leaf (329040,4,[80,1280,65808]))) (.bZ 240 (.leaf (974848,5,[57344,139264,417792])) (.leaf (835584,3,[49152,557056]))))) (.bZ 440 (.bZ 360 (.bZ 320 (.leaf (417792,3,[139264,393216])) (.leaf (974862,6,[57344,57358,139266,557064]))) (.bZ 400 (.leaf (592128,3,[2304,526336])) (.leaf (417792,3,[24576,278528])))) (.bZ 520 (.bZ 480 (.leaf (487536,6,[28672,28784,69648,139296])) (.leaf (419328,5,[1536,26112,139776]))) (.bZ 560 (.leaf (854272,5,[2304,65792,592128])) (.leaf (487424,5,[28672,69632,208896,225280])))))) (.bZ 880 (.bZ 720 (.bZ 640 (.leaf (1360,3,[80,272])) (.bZ 680 (.leaf (847360,6,[8704,57344,60928,559104,585216])) (.leaf (974862,6,[14,57344,139266,557064,581640])))) (.bZ 800 (.bZ 760 (.leaf (975086,6,[57344,139490,139502,557192])) (.leaf (835584,3,[49152,278528]))) (.bZ 840 (.leaf (855296,4,[3328,65792,526336])) (.leaf (986896,6,[3840,65808,526336,657936]))))) (.bZ 1040 (.bZ 960 (.bZ 920 (.leaf (26112,3,[1536,8704])) (.leaf (855504,6,[208,3328,526464,592272]))) (.bZ 1000 (.leaf (417798,5,[6,24582,139266])) (.leaf (417872,5,[24576,24592,24656,139264])))) (.bZ 1120 (.bZ 1080 (.leaf (855504,6,[208,3536,65808,526464])) (.leaf (974848,5,[57344,557056,835584]))) (.bZ 1160 (.leaf (487543,6,[112,28672,69655,94231,139298])) (.leaf (487536,6,[28672,69648,69744,139296]))))))) (.bZ 1800 (.bZ 1480 (.bZ 1320 (.bZ 1240 (.leaf (978432,6,[57344,60928,139776,419328])) (.bZ 1280 (.leaf (905424,6,[208,53248,557184,626832])) (.leaf (839888,6,[4112,53248,53456,557184,557184])))) (.bZ 1400 (.bZ 1360 (.leaf (974862,6,[14,57344,139266,696330])) (.leaf (906709,6,[1280,53248,69905,557264]))) (.bZ 1440 (.leaf (978446,7,[57358,60928,139778,559112])) (.leaf (974862,6,[14,139266,557064,917518]))))) (.bZ 1640 (.bZ 1560 (.bZ 1520 (.leaf (329040,4,[80,1280,263232])) (.leaf (975086,6,[14,57344,139490,188642,557192]))) (.bZ 1600 (.leaf (1048320,7,[3840,127232,139776,559104,587776])) (.leaf (208900,5,[12288,69632,208896])))) (.bZ 1720 (.bZ 1680 (.leaf (974862,6,[14,57344,139266,557070])) (.leaf (987120,6,[3840,65808,526576,658080]))) (.bZ 1760 (.leaf (855517,7,[208,221,3328,65809,526472])) (.leaf (987120,6,[3840,65808,131824,658160])))))) (.bZ 2120 (.bZ 1960 (.bZ 1880 (.bZ 1840 (.leaf (975360,6,[57856,139776,557568])) (.leaf (987120,5,[3840,65808,328960,526576]))) (.bZ 1920 (.leaf (978432,6,[3584,57344,139776,560640])) (.leaf (489216,6,[1792,28672,139776,419328])))) (.bZ 2040 (.bZ 2000 (.leaf (484624,6,[1280,24576,65808,345344])) (.leaf (855304,5,[3328,65800,526344,592136]))) (.bZ 2080 (.leaf (91904,5,[1792,8704,24576,90368])) (.leaf (487536,6,[112,28672,69648,348240]))))) (.bZ 2280 (.bZ 2200 (.bZ 2160 (.leaf (855376,6,[80,3328,65808,329040])) (.leaf (855376,6,[3328,65808,526336,855296]))) (.bZ 2240 (.leaf (942154,6,[10,24576,524360,663562])) (.leaf (977024,6,[57344,57344,139392,141440,559232])))) (.bZ 2360 (.bZ 2320 (.leaf (908544,7,[3328,53248,69888,628992])) (.leaf (489328,7,[1792,28672,69904,139808,489216]))) (.bZ 2400 (.leaf (908544,6,[3328,53248,69888,349440])) (.leaf (978432,6,[57344,139776,559104,917504]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc706:treeOK qn0 371741 tc706=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z706:V qn0 371741 qa55 11:=ePX (Q:=371741) (M:=qn0) (A:=qa55) (K:=11) (Tz:=371741) (Uz:=676834) (mQ:=qn36) (Gz:=qn8) (Iz:=562710755) (Lz:=[(908557,8),(978656,8),(855504,7),(908752,9),(1048335,10)]) (speedPick (marker5 tc706) oc706) (by decide +kernel) (bc z693 (bc z696 (bc z697 (bc z698 (bc z705 Nz))))) (by decide +kernel)
lemma z707:V 50175937454 11351883946 (inpA 3551) 11:=trC 0x8532476cf54b0c381220668e50a0c27d11c564d4c90c18d42c87505cc8c4 z706 (by decide +kernel)
lemma sol3551:root 3551:=killP (Ms:=50175937454) (Ks:=11) (by decide +kernel) z707
abbrev us4095:List Nat:=[qn18, qn19, qn20, qn21, qn22, qn23, qn13, qn14, qn15, qn16, qn17, qn5]
lemma z708:V 1306408258348 138042933288 us4095 8:=trC 0x9472052482c69039012c2a0b6896cc74a z88 (by decide +kernel)
lemma z709:V 3464327333504 1110249047168 us4095 8:=trC 0xa076c5708646943241284702a4b84988c7ca z88 (by decide +kernel)
lemma z710:V 1924895260672 275492372480 us4095 8:=trC 0x9873853c84469c35015445c2a0b6896cc74a z88 (by decide +kernel)
lemma z711:V 1718174351371 1099513987082 us4095 8:=trC 0xa076056486c69030449cb4894cc54a z88 (by decide +kernel)
lemma z712:V 1787456129792 138053419008 us4095 8:=trC 0x9472052482c69c35015445c2a0b6896cc74a z88 (by decide +kernel)
lemma z713:V 1443847389228 275481886760 us4095 8:=trC 0x9873853c8446903901442a0b6896cc74a z88 (by decide +kernel)
lemma z714:V 1306106267290 1099511628938 us4095 8:=trC 0xa077056c864690370194b94924c6ca z88 (by decide +kernel)
lemma z715:V 2449205103209 147102629928 us4095 8:=trC 0x9479452c8246903244242a4b7898cc84a z88 (by decide +kernel)
lemma z716:V 3068765315072 285625810944 us4095 8:=trC 0x9873454483c69c34c15c4542a4b7c98cc84a z88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z717:V 4095 2922 qa6 6:=ePV (Q:=2922) (M:=4095) (A:=qa6) (K:=6) (Tz:=2922) (Uz:=1173) (mQ:=qn3) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z718:V 65295 46602 qa0 6:=trC 0x2462052872c834a30938b3cc z717 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z719:V 511 205 qa31 4:=ePV (Q:=205) (M:=511) (A:=qa31) (K:=4) (Tz:=205) (Uz:=306) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z720:V 3822 1578 qa6 4:=trC 0x1440412472450822882862832c9 z719 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z721:V 511 402 qa8 3:=ePV (Q:=402) (M:=511) (A:=qa8) (K:=3) (Tz:=402) (Uz:=109) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z722:V 1911 1570 qa6 3:=trC 0x145248144207206289 z721 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z723:V 4095 1578 qa6 6:=ePV (Q:=1578) (M:=4095) (A:=qa6) (K:=6) (Tz:=1578) (Uz:=2517) (mQ:=qn3) (Gz:=2080) (Iz:=2209) (Lz:=[(3822,5),(1911,4)]) (by decide +kernel) (bc z720 (bc z722 Nz)) (by decide +kernel)
lemma z724:V 4095 1578 qa0 6:=trC 0x0 z723 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z725:V 65535 46634 qa0 7:=ePV (Q:=46634) (M:=65535) (A:=qa0) (K:=7) (Tz:=46634) (Uz:=18901) (mQ:=qn31) (Gz:=2080) (Iz:=2080) (Lz:=[(65295,7),(4095,7)]) (by decide +kernel) (bc z718 (bc z724 Nz)) (by decide +kernel)
lemma z726:V 507375 366666 qa7 7:=trC 0x1862ca40e1852893cd1c73cb44f3c840c490 z725 (by decide +kernel)
lemma z727:V 777975 120914 qa7 7:=trC 0x18640a2ce1c50814493cb3cf4084044cc z725 (by decide +kernel)
lemma z728:V 3003 810 qa6 4:=trC 0x1440412472082062032c9 z719 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z729:V 4095 1838 qa6 6:=ePV (Q:=1838) (M:=4095) (A:=qa6) (K:=6) (Tz:=1838) (Uz:=2257) (mQ:=qn3) (Gz:=32) (Iz:=33) (Lz:=[(3003,5)]) (by decide +kernel) (bc z728 Nz) (by decide +kernel)
lemma z730:V 61695 28718 qa0 6:=trC 0x34a3093cc38b z729 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z731:V 511 246 qa8 4:=ePV (Q:=246) (M:=511) (A:=qa8) (K:=4) (Tz:=246) (Uz:=265) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z732:V 3003 938 qa6 4:=trC 0x1452481442071432462c9 z731 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z733:V 4095 1966 qa6 6:=ePV (Q:=1966) (M:=4095) (A:=qa6) (K:=6) (Tz:=1966) (Uz:=2129) (mQ:=qn9) (Gz:=32) (Iz:=33) (Lz:=[(3003,5)]) (by decide +kernel) (bc z732 Nz) (by decide +kernel)
lemma z734:V 65295 31246 qa0 6:=trC 0x2462052872c834a30938b3cc z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z735:V 65535 31278 qa0 7:=ePV (Q:=31278) (M:=65535) (A:=qa0) (K:=7) (Tz:=31278) (Uz:=34257) (mQ:=qn6) (Gz:=2080) (Iz:=2080) (Lz:=[(61695,7),(65295,7)]) (by decide +kernel) (bc z730 (bc z734 Nz)) (by decide +kernel)
lemma z736:V 913275 378970 qa7 7:=trC 0x1862ca40e1852893cd28740b0c348f2c848c4044d0 z735 (by decide +kernel)
lemma z737:V 1014750 350298 qa7 7:=trC 0x18640a2ce1c54490814074cb1c344848c490 z735 (by decide +kernel)
lemma z738:V 15855 6218 qa39 6:=trC 0x1861851c72082ca28930b34c z723 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z739:V 32767 22618 qa39 7:=ePV (Q:=22618) (M:=32767) (A:=qa39) (K:=7) (Tz:=22618) (Uz:=10149) (mQ:=72057594037927935) (Gz:=32) (Iz:=32) (Lz:=[(15855,7)]) (by decide +kernel) (bc z738 Nz) (by decide +kernel)
lemma z740:V 32767 22618 qa7 7:=trC 0x0 z739 (by decide +kernel)
lemma z741:V 1016831 360538 qa7 7:=trC 0x1c624908110440c44b3cd4ce48f z739 (by decide +kernel)
lemma z742:V 1911 866 qa6 4:=trC 0x44141247145142208086243289 z719 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z743:V 4095 2914 qa6 5:=ePV (Q:=2914) (M:=4095) (A:=qa6) (K:=5) (Tz:=2914) (Uz:=1181) (mQ:=qn24) (Gz:=32) (Iz:=32) (Lz:=[(1911,5)]) (by decide +kernel) (bc z742 Nz) (by decide +kernel)
lemma z744:V 507360 366656 qa7 5:=trC 0x1821412041c32c628534830740a3c948c44b z743 (by decide +kernel)
lemma z745:V 777952 120896 qa7 5:=trC 0x1821c12441434064454c83c72ca30938c z743 (by decide +kernel)
lemma z746:V 15855 11466 qa39 6:=trC 0x1861851c72082ca28930b34c z717 (by decide +kernel)
lemma z747:V 24311 3794 qa39 6:=trC 0x811042c630528738828a3892cb z717 (by decide +kernel)
lemma z748:V 28539 11866 qa39 6:=trC 0x1861852072480c32042ca28934b38c z733 (by decide +kernel)
lemma z749:V 31710 10970 qa39 6:=trC 0x2c630538734808130338a34938b34c z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z750:V 32767 11994 qa39 8:=ePV (Q:=11994) (M:=32767) (A:=qa39) (K:=8) (Tz:=11994) (Uz:=20773) (mQ:=18014398509481983) (Gz:=qn2) (Iz:=8788065) (Lz:=[(15855,7),(24311,7),(28539,7),(31710,7)]) (by decide +kernel) (bc z746 (bc z747 (bc z748 (bc z749 Nz)))) (by decide +kernel)
lemma z751:V 1047583 383002 qa7 8:=trC 0x2c728630834938a40c3cb44d48e4cf z750 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z752:V qn0 383066 qa7 9:=ePV (Q:=383066) (M:=qn0) (A:=qa7) (K:=9) (Tz:=383066) (Uz:=665509) (mQ:=qn36) (Gz:=9150170671482912) (Iz:=9163572060231777) (Lz:=[(507375,8),(777975,8),(913275,8),(1014750,8),(32767,8),(1016831,8),(507360,6),(777952,6),(1047583,9)]) (by decide +kernel) (bc z726 (bc z727 (bc z736 (bc z737 (bc z740 (bc z741 (bc z744 (bc z745 (bc z751 Nz))))))))) (by decide +kernel)
lemma z753:V 12516335 3039402 qa35 9:=trC 0x1c71c62082492ca2c534c30b38d3ce44f4d14905125535d4 z752 (by decide +kernel)
lemma z754:V 7079643 2884746 qa35 6:=trC 0x1031c61852872484ca48958b54c z717 (by decide +kernel)
lemma z755:V 224694 156834 qa35 6:=trC 0x811031441c62052872c834a38940b44c z717 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z756:V 4095 917 qa40 7:=ePV (Q:=917) (M:=4095) (A:=qa40) (K:=7) (Tz:=917) (Uz:=3178) (mQ:=qn24) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z757:V 124830 25738 qa35 7:=trC 0x410821041031c520628824734938a40c3cb z756 (by decide +kernel)
lemma z758:V 7989120 2647168 qa35 7:=trC 0x1c12422042833453c63884074c954a50c58b z756 (by decide +kernel)
lemma z759:V 13372659 787618 qa35 7:=trC 0x411041431c51862882c74c948a58c5cb z756 (by decide +kernel)
lemma z760:V 13581504 926848 qa35 7:=trC 0x1c11822c42833453064484074c948a5cc58b z756 (by decide +kernel)
lemma z761:V 12513327 3039274 qa35 8:=trC 0x1453473063883c944a4cc48b50d54e5cf z750 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z762:V 16777215 3040426 qa35 11:=ePV (Q:=3040426) (M:=16777215) (A:=qa35) (K:=11) (Tz:=3040426) (Uz:=13736789) (mQ:=qn43) (Gz:=qn39) (Iz:=151976940554529) (Lz:=[(12516335,10),(7079643,7),(224694,7),(124830,8),(7989120,8),(13372659,8),(13581504,8),(12513327,9)]) (by decide +kernel) (bc z753 (bc z754 (bc z755 (bc z757 (bc z758 (bc z759 (bc z760 (bc z761 Nz)))))))) (by decide +kernel)
lemma z763:V 3571214978941 3514960970792 us4095 11:=trC 0x948902a0e60d68f6d0752711a547938158568d8897 z762 (by decide +kernel)
lemma z764:V 3708654178365 3652399988776 us4095 11:=trC 0x9883073893ca44c40b902a0e60d68f6d0752711a547938158568d8897 z762 (by decide +kernel)
lemma z765:V 20560 4160 qa2 3:=trC 0x384182303101 z78 (by decide +kernel)
lemma z766:V 60 24 qa75 3:=trC 0x144142103101 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z767:V 63 27 qa75 4:=ePV (Q:=27) (M:=63) (A:=qa75) (K:=4) (Tz:=27) (Uz:=36) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(60,4)]) (by decide +kernel) (bc z766 Nz) (by decide +kernel)
lemma z768:V 1731 643 qa1 4:=trC 0x2861c4245183 z767 (by decide +kernel)
lemma z769:V 3126 2070 qa1 4:=trC 0x2861042c5283281 z767 (by decide +kernel)
lemma z770:V 3462 2182 qa1 4:=trC 0x2861c42c5203201 z767 (by decide +kernel)
lemma z771:V 390 258 qa8 3:=trC 0x1c4203201 z78 (by decide +kernel)
lemma z772:V 432 272 qa8 3:=trC 0x1c4102203141 z78 (by decide +kernel)
lemma z773:V 219 83 qa8 4:=trC 0x1c6104185183 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z774:V 511 339 qa8 6:=ePV (Q:=339) (M:=511) (A:=qa8) (K:=6) (Tz:=339) (Uz:=172) (mQ:=qn0) (Gz:=133152) (Iz:=137378) (Lz:=[(390,4),(432,4),(219,5)]) (by decide +kernel) (bc z771 (bc z772 (bc z773 Nz))) (by decide +kernel)
lemma z775:V 4088 2712 qa1 6:=trC 0x2882852822c92c62c3247244241 z774 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z776:V 4095 2719 qa1 7:=ePV (Q:=2719) (M:=4095) (A:=qa1) (K:=7) (Tz:=2719) (Uz:=1376) (mQ:=qn9) (Gz:=qn2) (Iz:=8530082) (Lz:=[(1731,5),(3126,5),(3462,5),(4088,7)]) (by decide +kernel) (bc z768 (bc z769 (bc z770 (bc z775 Nz)))) (by decide +kernel)
lemma z777:V 61166 42094 qa2 7:=trC 0x38b3881850823cc3c93860c334a347384381 z776 (by decide +kernel)
lemma z778:V 30471 13318 qa2 6:=trC 0x388285082309306003347244 z774 (by decide +kernel)
lemma z779:V 30576 13408 qa2 6:=trC 0x388285182309306283347244301 z774 (by decide +kernel)
lemma z780:V 53469 36940 qa2 6:=trC 0x3881850823091860033c7384381 z774 (by decide +kernel)
lemma z781:V 56589 37900 qa2 6:=trC 0x3882850823093060033c72c42c1 z774 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z782:V 65535 46190 qa2 9:=ePV (Q:=46190) (M:=65535) (A:=qa2) (K:=9) (Tz:=46190) (Uz:=19345) (mQ:=qn6) (Gz:=qn5) (Iz:=37086701669) (Lz:=[(20560,4),(61166,8),(30471,7),(30576,7),(53469,7),(56589,7)]) (by decide +kernel) (bc z765 (bc z777 (bc z778 (bc z779 (bc z780 (bc z781 Nz)))))) (by decide +kernel)
lemma z783:V 3516689023691 1317481218186 us4095 9:=trC 0xa4fa0b94790378d6099458506cc2487ce64a646 z782 (by decide +kernel)
lemma z784:V 2725156924074 2622077534378 us4095 9:=trC 0x90f98b947a4314d4492c58c10d00cc24884404e04a0467c2 z782 (by decide +kernel)
lemma z785:V 2691870798539 492847497354 us4095 9:=trC 0xa4f98b94790378d78994585084c2487ce7ca7c6 z782 (by decide +kernel)
lemma z786:V 15855 9482 qa26 6:=trC 0x2061c52072080c208134a309 z723 (by decide +kernel)
lemma z787:V 30653 9992 qa26 6:=trC 0xc60850070882020810c324434a30938c z723 (by decide +kernel)
lemma z788:V 49344 16512 qa76 3:=trC 0x3c41c2383181 z78 (by decide +kernel)
lemma z789:V 4095 2442 qa76 6:=trC 0x1c61850c20812ca289 z723 (by decide +kernel)
lemma z790:V 54 20 [7,56,9,18] 3:=trC 0x144082103101 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z791:V 63 20 [7,56,9,18] 4:=ePV (Q:=20) (M:=63) (A:=[7,56,9,18]) (K:=4) (Tz:=20) (Uz:=43) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(54,4)]) (by decide +kernel) (bc z790 Nz) (by decide +kernel)
lemma z792:V 3341 1032 qa68 4:=trC 0xc30c22c6204285 z791 (by decide +kernel)
lemma z793:V 455 132 qa29 4:=trC 0x2061841c5 z791 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z794:V 63 26 qa75 3:=ePV (Q:=26) (M:=63) (A:=qa75) (K:=3) (Tz:=26) (Uz:=37) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z795:V 438 164 qa29 3:=trC 0x2060822041c50811c3 z794 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z796:V 511 172 qa29 5:=ePV (Q:=172) (M:=511) (A:=qa29) (K:=5) (Tz:=172) (Uz:=339) (mQ:=qn0) (Gz:=2080) (Iz:=2144) (Lz:=[(455,5),(438,4)]) (by decide +kernel) (bc z793 (bc z795 Nz)) (by decide +kernel)
lemma z797:V 3549 1176 qa68 5:=trC 0x2c90c31c62c71042881022c5 z796 (by decide +kernel)
lemma z798:V 3808 1152 qa68 4:=trC 0x1c31411822c6244285 z791 (by decide +kernel)
lemma z799:V 3822 1162 qa68 5:=trC 0x2c91c30c62470c1044288242285 z796 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z800:V 4095 1178 qa68 7:=ePV (Q:=1178) (M:=4095) (A:=qa68) (K:=7) (Tz:=1178) (Uz:=2917) (mQ:=qn3) (Gz:=qn2) (Iz:=8792162) (Lz:=[(3341,5),(3549,6),(3808,5),(3822,6)]) (by decide +kernel) (bc z792 (bc z797 (bc z798 (bc z799 Nz)))) (by decide +kernel)
lemma z801:V 65295 18698 qa76 7:=trC 0x3cc30934a38b3c8305346387 z800 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z802:V 65535 18826 qa76 8:=ePV (Q:=18826) (M:=65535) (A:=qa76) (K:=8) (Tz:=18826) (Uz:=46709) (mQ:=qn10) (Gz:=133152) (Iz:=133220) (Lz:=[(49344,4),(4095,7),(65295,8)]) (by decide +kernel) (bc z788 (bc z789 (bc z801 Nz))) (by decide +kernel)
lemma z803:V 507375 140554 qa26 8:=trC 0x49020834c48d14528940e18640a44f28748b z802 (by decide +kernel)
lemma z804:V 980925 141064 qa26 8:=trC 0x4900c820434c48d0051412894ce24238a44f08728348b z802 (by decide +kernel)
lemma z805:V 1014750 140042 qa26 8:=trC 0x49034820420c40d2051810494ce38624244f4074c34cb z802 (by decide +kernel)
lemma z806:V 506895 140298 qa26 7:=trC 0x48c3c940a44b348445486307 z800 (by decide +kernel)
lemma z807:V 980896 141056 qa26 7:=trC 0x48c3c94ca44b3c41414c21c3348445386307 z800 (by decide +kernel)
lemma z808:V 984030 131850 qa26 7:=trC 0x48c4c940a44b1014c84051864c7 z800 (by decide +kernel)
lemma z809:V 28539 9994 qa26 7:=trC 0xc10c210410320524834928a38c38b z756 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z810:V 511 46 qa29 4:=ePV (Q:=46) (M:=511) (A:=qa29) (K:=4) (Tz:=46) (Uz:=465) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z811:V 30471 1286 qa2 4:=trC 0x389286307384348245 z810 (by decide +kernel)
lemma z812:V 56784 1472 qa2 4:=trC 0x3891832863071013843c83c22c5 z810 (by decide +kernel)
lemma z813:V 57582 198 qa2 4:=trC 0x3891831863473410443c83c23c5 z810 (by decide +kernel)
lemma z814:V 4095 1478 qa2 7:=trC 0x8108218518628928a z756 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z815:V 65535 1478 qa2 8:=ePV (Q:=1478) (M:=65535) (A:=qa2) (K:=8) (Tz:=1478) (Uz:=64057) (mQ:=qn10) (Gz:=qn2) (Iz:=8534243) (Lz:=[(30471,5),(56784,5),(57582,5),(4095,8)]) (by decide +kernel) (bc z811 (bc z812 (bc z813 (bc z814 Nz)))) (by decide +kernel)
lemma z816:V 913275 9994 qa26 8:=trC 0x48f2070c334b3cd14534940e4062ca4d02c840448c z815 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z817:V qn0 141066 qa26 10:=ePV (Q:=141066) (M:=qn0) (A:=qa26) (K:=10) (Tz:=141066) (Uz:=907509) (mQ:=qn33) (Gz:=qn35) (Iz:=604197207134312675) (Lz:=[(15855,7),(30653,7),(507375,9),(980925,9),(1014750,9),(506895,8),(980896,8),(984030,8),(28539,8),(913275,9)]) (by decide +kernel) (bc z786 (bc z787 (bc z803 (bc z804 (bc z805 (bc z806 (bc z807 (bc z808 (bc z809 (bc z816 Nz)))))))))) (by decide +kernel)
lemma z818:V 1993256824855 893420634114 us4095 10:=trC 0xa1361071465169290498930664a3473889cea0b58f70c50d z817 (by decide +kernel)
lemma z819:V 1993256824855 1718054354946 us4095 10:=trC 0x9933903143513529040810859c950698a307588a0e68b60f64c70d z817 (by decide +kernel)
lemma z820:V 13728 1280 qa23 4:=trC 0x2833013421c4205 z791 (by decide +kernel)
lemma z821:V 63 12 qa31 4:=trC 0xc3101142106104 z791 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z822:V 511 140 qa31 5:=ePV (Q:=140) (M:=511) (A:=qa31) (K:=5) (Tz:=140) (Uz:=371) (mQ:=262143) (Gz:=32) (Iz:=32) (Lz:=[(63,5)]) (by decide +kernel) (bc z821 Nz) (by decide +kernel)
lemma z823:V 439309 132104 qa23 5:=trC 0x3c7284082448305283489346 z822 (by decide +kernel)
lemma z824:V 13631904 1048832 qa23 4:=trC 0x5035815c21c4205 z791 (by decide +kernel)
lemma z825:V 219 202 qa31 4:=trC 0x61821851831c1 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z826:V 511 202 qa31 5:=ePV (Q:=202) (M:=511) (A:=qa31) (K:=5) (Tz:=202) (Uz:=309) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(219,5)]) (by decide +kernel) (bc z825 Nz) (by decide +kernel)
lemma z827:V 4039 1602 qa27 5:=trC 0x1842472062c91c5288 z826 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z828:V 4095 1602 qa27 6:=ePV (Q:=1602) (M:=4095) (A:=qa27) (K:=6) (Tz:=1602) (Uz:=2493) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(4039,6)]) (by decide +kernel) (bc z827 Nz) (by decide +kernel)
lemma z829:V 7347431 3146754 qa23 6:=trC 0x14428750a1c630958c28558854b z828 (by decide +kernel)
lemma z830:V 11627 1290 qa23 6:=trC 0x1430092861810472c42c8345 z85 (by decide +kernel)
lemma z831:V 27 10 qa31 3:=trC 0x4002003101 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z832:V 511 298 qa31 5:=ePV (Q:=298) (M:=511) (A:=qa31) (K:=5) (Tz:=298) (Uz:=213) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(27,4)]) (by decide +kernel) (bc z831 Nz) (by decide +kernel)
lemma z833:V 47883 35074 qa24 5:=trC 0x3072043482453c93c32c6 z832 (by decide +kernel)
lemma z834:V 56589 35076 qa24 5:=trC 0x3072043880822853c93c32c6 z832 (by decide +kernel)
lemma z835:V 56784 35136 qa24 5:=trC 0x3071012043883022853c93832c6 z832 (by decide +kernel)
lemma z836:V 1911 326 qa24 6:=trC 0x103009006047244108285 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z837:V 65535 35142 qa24 8:=ePV (Q:=35142) (M:=65535) (A:=qa24) (K:=8) (Tz:=35142) (Uz:=30393) (mQ:=qn10) (Gz:=qn2) (Iz:=8792226) (Lz:=[(47883,6),(56589,6),(56784,6),(1911,7)]) (by decide +kernel) (bc z833 (bc z834 (bc z835 (bc z836 Nz)))) (by decide +kernel)
lemma z838:V 913275 541962 qa23 8:=trC 0x1453cd28918640e2ca2c84d018438c28748f28340b z837 (by decide +kernel)
lemma z839:V 4088 936 qa27 6:=trC 0x1882450c21892862432c4281 z774 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z840:V 4095 936 qa27 7:=ePV (Q:=936) (M:=4095) (A:=qa27) (K:=7) (Tz:=936) (Uz:=3159) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(4088,7)]) (by decide +kernel) (bc z839 Nz) (by decide +kernel)
lemma z841:V 22729749 1721344 qa23 7:=trC 0x3c750a28408244858b3053034c960c386 z840 (by decide +kernel)
lemma z842:V 22730400 1721344 qa23 7:=trC 0x1413c750a2841c244858b3055034c960c386 z840 (by decide +kernel)
lemma z843:V 28340064 3163392 qa23 7:=trC 0x14c18918b1841413823435085456065c7 z800 (by decide +kernel)
lemma z844:V 11906059 3146762 qa23 7:=trC 0x3c13c728a50448250834b5c5403489546 z840 (by decide +kernel)
lemma z845:V 21760 5120 qa24 3:=trC 0x204302283381 z78 (by decide +kernel)
lemma z846:V 30471 13314 qa24 5:=trC 0x7201304088282385289243346 z832 (by decide +kernel)
lemma z847:V 36873 4104 qa24 3:=trC 0x43020033c1 z78 (by decide +kernel)
lemma z848:V 37008 4224 qa24 3:=trC 0x1043021c33c1 z78 (by decide +kernel)
lemma z849:V 3591 516 qa27 4:=trC 0x2432812c22862c4245 z791 (by decide +kernel)
lemma z850:V 3640 544 qa27 4:=trC 0x2432812c20c6104 z791 (by decide +kernel)
lemma z851:V 4032 640 qa27 4:=trC 0x2432c12821862041c5 z791 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z852:V 63 26 [3,12,48,42] 3:=ePV (Q:=26) (M:=63) (A:=[3,12,48,42]) (K:=3) (Tz:=26) (Uz:=37) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z853:V 2605 548 qa27 3:=trC 0xc32450c21442c6 z852 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z854:V 4095 676 qa27 6:=ePV (Q:=676) (M:=4095) (A:=qa27) (K:=6) (Tz:=676) (Uz:=3419) (mQ:=qn9) (Gz:=qn2) (Iz:=9050209) (Lz:=[(3591,5),(3640,5),(4032,5),(2605,4)]) (by decide +kernel) (bc z849 (bc z850 (bc z851 (bc z853 Nz)))) (by decide +kernel)
lemma z855:V 56797 5256 qa24 6:=trC 0x10420730a08220528838b2033862c93cc z854 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z856:V 65535 13450 qa24 8:=ePV (Q:=13450) (M:=65535) (A:=qa24) (K:=8) (Tz:=13450) (Uz:=52085) (mQ:=qn10) (Gz:=qn8) (Iz:=563234980) (Lz:=[(21760,4),(30471,6),(36873,4),(37008,4),(56797,7)]) (by decide +kernel) (bc z845 (bc z846 (bc z847 (bc z848 (bc z855 Nz))))) (by decide +kernel)
lemma z857:V 16220655 3277066 qa23 8:=trC 0x1453c950d1c744b58f1c640a54e3c848c5d0 z856 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z858:V qn1 3818762 qa23 11:=ePV (Q:=3818762) (M:=qn1) (A:=qa23) (K:=11) (Tz:=3818762) (Uz:=29735669) (mQ:=qn42) (Gz:=37479099070394009632) (Iz:=39839843102579911014) (Lz:=[(13728,5),(439309,6),(13631904,5),(7347431,7),(11627,7),(913275,9),(22729749,8),(22730400,8),(28340064,8),(11906059,8),(16220655,9)]) (by decide +kernel) (bc z820 (bc z823 (bc z824 (bc z829 (bc z830 (bc z838 (bc z841 (bc z842 (bc z843 (bc z844 (bc z857 Nz))))))))))) (by decide +kernel)
lemma z859:V 4319509966208 2751538988160 us4095 11:=trC 0x986941a10a559cb388203692817a4d68a2c57548d95cf3475c26517d674c6499c471389880e z858 (by decide +kernel)
lemma z860:V 195 129 qa1 3:=trC 0x441c2003181 z78 (by decide +kernel)
lemma z861:V 1728 640 qa1 3:=trC 0x2841c2243181 z78 (by decide +kernel)
lemma z862:V 432 160 qa1 3:=trC 0x1041c2143201 z78 (by decide +kernel)
lemma z863:V 511 165 qa1 6:=trC 0x1030491c60c10c71c2108 z85 (by decide +kernel)
lemma z864:V 4039 645 qa1 6:=trC 0x2830491c62c12870442422c8285 z85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z865:V 4095 677 qa1 8:=ePV (Q:=677) (M:=4095) (A:=qa1) (K:=8) (Tz:=677) (Uz:=3418) (mQ:=qn3) (Gz:=qn8) (Iz:=562448676) (Lz:=[(195,4),(1728,4),(432,4),(511,7),(4039,7)]) (by decide +kernel) (bc z860 (bc z861 (bc z862 (bc z863 (bc z864 Nz))))) (by decide +kernel)
lemma z866:V 3180428076160 551903364224 us4095 8:=trC 0x985a4b9429c83447ca9c14c740688ca43589 z865 (by decide +kernel)
lemma z867:V 23254 20562 qa7 6:=trC 0x2c81853092c6387244381 z774 (by decide +kernel)
lemma z868:V 743446 86034 qa7 6:=trC 0x2c84053094463874c4401 z774 (by decide +kernel)
lemma z869:V 754423 98386 qa7 6:=trC 0x1861c524808124440a4493cb4cc z723 (by decide +kernel)
lemma z870:V 984030 65874 qa7 6:=trC 0x4064454874c80810c344448a4c94cb48c z723 (by decide +kernel)
lemma z871:V 507375 102722 qa7 8:=trC 0x2d004818440c28d00514140918640248a28f08740344b z802 (by decide +kernel)
lemma z872:V 507360 102720 qa7 7:=trC 0x28934a30b1841413021c34083c5486447 z800 (by decide +kernel)
lemma z873:V 913248 115008 qa7 7:=trC 0x28934a38b1841413823434083c54864c7 z800 (by decide +kernel)
lemma z874:V 885627 98642 qa7 7:=trC 0x411031852082474093ca48c4cb z756 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z875:V qn0 119122 qa7 10:=ePV (Q:=119122) (M:=qn0) (A:=qa7) (K:=10) (Tz:=119122) (Uz:=929453) (mQ:=qn34) (Gz:=qn39) (Iz:=151907113777379) (Lz:=[(23254,7),(743446,7),(754423,7),(984030,7),(507375,9),(507360,8),(913248,8),(885627,8)]) (by decide +kernel) (bc z867 (bc z868 (bc z869 (bc z870 (bc z871 (bc z872 (bc z873 (bc z874 Nz)))))))) (by decide +kernel)
lemma z876:V 3562490826101 2406859408416 us4095 10:=trC 0x9021041459472089462892caa518127908938d4a0c68d60b70e74f z875 (by decide +kernel)
lemma z877:V 771 258 qa40 3:=trC 0x4202203241 z78 (by decide +kernel)
lemma z878:V 85 20 qa40 3:=trC 0x4102181 z78 (by decide +kernel)
lemma z879:V 153 24 qa40 3:=trC 0x41020031c1 z78 (by decide +kernel)
lemma z880:V 1911 310 qa40 6:=trC 0x8205202089286183244281 z774 (by decide +kernel)
lemma z881:V 3549 2332 qa40 6:=trC 0x82020891862830c70042c1 z774 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z882:V 4095 2366 qa40 8:=ePV (Q:=2366) (M:=4095) (A:=qa40) (K:=8) (Tz:=2366) (Uz:=1729) (mQ:=qn3) (Gz:=qn8) (Iz:=562448676) (Lz:=[(771,4),(85,4),(153,4),(1911,7),(3549,7)]) (by decide +kernel) (bc z877 (bc z878 (bc z879 (bc z880 (bc z881 Nz))))) (by decide +kernel)
lemma z883:V 1306374703786 1237487452330 us4095 8:=trC 0x9452472c82c6a096cb74c64a9010c3744 z882 (by decide +kernel)
lemma z884:V 6488070 6422530 qa3 4:=trC 0x86444582585403541 z767 (by decide +kernel)
lemma z885:V 28791 12308 qa0 5:=trC 0x147041344148082385389306 z832 (by decide +kernel)
lemma z886:V 41120 8320 qa0 3:=trC 0x1443421c33c1 z78 (by decide +kernel)
lemma z887:V 3822 2692 qa0 5:=trC 0x1470412441480822851492432c6 z832 (by decide +kernel)
lemma z888:V 65295 14852 qa0 7:=trC 0x4c0090ca08b3483053c6387 z800 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z889:V 65535 14996 qa0 8:=ePV (Q:=14996) (M:=65535) (A:=qa0) (K:=8) (Tz:=14996) (Uz:=50539) (mQ:=qn6) (Gz:=qn2) (Iz:=8530210) (Lz:=[(28791,6),(41120,4),(3822,6),(65295,8)]) (by decide +kernel) (bc z885 (bc z886 (bc z887 (bc z888 Nz)))) (by decide +kernel)
lemma z890:V 31388701 5915656 qa3 8:=trC 0x30608244a58e5870c348b5cf4853c950d5c84844cc610 z889 (by decide +kernel)
lemma z891:V 439725 132360 qa3 6:=trC 0x811c430744a0821452883cb3c320634948c z854 (by decide +kernel)
lemma z892:V 1014750 672010 qa3 8:=trC 0x1c50814491862ce40a4083904044cc4474cf40348b z837 (by decide +kernel)
lemma z893:V 1360 1040 qa2 3:=trC 0x184282103201 z78 (by decide +kernel)
lemma z894:V 3084 1032 qa2 3:=trC 0x842822c1 z78 (by decide +kernel)
lemma z895:V 49164 16392 qa2 3:=trC 0x843823c1 z78 (by decide +kernel)
lemma z896:V 53469 20504 qa2 5:=trC 0x813843823c53c9306 z832 (by decide +kernel)
lemma z897:V 21840 21520 qa2 4:=trC 0x186284382203301 z767 (by decide +kernel)
lemma z898:V 4039 1668 qa1 5:=trC 0x491c32860072442c5 z796 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z899:V 4095 1668 qa1 6:=ePV (Q:=1668) (M:=4095) (A:=qa1) (K:=6) (Tz:=1668) (Uz:=2427) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(4039,6)]) (by decide +kernel) (bc z898 Nz) (by decide +kernel)
lemma z900:V 61166 25608 qa2 6:=trC 0x18508228838b14408124734a3863832c93cc z899 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z901:V 65535 29720 qa2 8:=ePV (Q:=29720) (M:=65535) (A:=qa2) (K:=8) (Tz:=29720) (Uz:=35815) (mQ:=qn10) (Gz:=qn5) (Iz:=36029745444) (Lz:=[(1360,4),(3084,4),(49164,4),(53469,6),(21840,5),(61166,7)]) (by decide +kernel) (bc z893 (bc z894 (bc z895 (bc z896 (bc z897 (bc z900 Nz)))))) (by decide +kernel)
lemma z902:V 16236000 7472384 qa3 8:=trC 0x3071c344b58f2c630240a54e54820448c5d04454815c950d z901 (by decide +kernel)
lemma z903:V 15153166 6422538 qa3 7:=trC 0x30108744a58434258848b5c52c334940c546 z840 (by decide +kernel)
lemma z904:V 32441280 6947072 qa3 7:=trC 0x1cc18918b4444014c24835885456065c7 z800 (by decide +kernel)
lemma z905:V 1632 576 qa0 3:=trC 0x144242183281 z78 (by decide +kernel)
lemma z906:V 24582 8196 qa0 3:=trC 0x44342381 z78 (by decide +kernel)
lemma z907:V 4088 1696 qa1 5:=trC 0x1091c32860c70c12442881022c5 z796 (by decide +kernel)
lemma z908:V 438 164 qa1 3:=trC 0x411031c51c2144206 z852 (by decide +kernel)
lemma z909:V 3126 1060 qa1 3:=trC 0x411032852821442c6 z852 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z910:V 4095 1700 qa1 6:=ePV (Q:=1700) (M:=4095) (A:=qa1) (K:=6) (Tz:=1700) (Uz:=2395) (mQ:=qn3) (Gz:=qn2) (Iz:=9054240) (Lz:=[(4039,6),(4088,6),(438,4),(3126,4)]) (by decide +kernel) (bc z898 (bc z907 (bc z908 (bc z909 Nz)))) (by decide +kernel)
lemma z911:V 30583 12868 qa0 6:=trC 0x14524834b14420730a20634938c z910 (by decide +kernel)
lemma z912:V 61166 10820 qa0 6:=trC 0x14534824b0c13443c72ca3c6389 z910 (by decide +kernel)
lemma z913:V 65520 14912 qa0 7:=trC 0x14c1091ca18b1c41011421833483053c6387 z800 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z914:V 65535 14916 qa0 8:=ePV (Q:=14916) (M:=65535) (A:=qa0) (K:=8) (Tz:=14916) (Uz:=50619) (mQ:=qn10) (Gz:=qn5) (Iz:=34905397540) (Lz:=[(1632,4),(24582,4),(30583,7),(61166,7),(65295,8),(65520,8)]) (by decide +kernel) (bc z905 (bc z906 (bc z911 (bc z912 (bc z888 (bc z913 Nz)))))) (by decide +kernel)
lemma z915:V 31359933 5898504 qa3 8:=trC 0x821c644a58e1c53c950d1c44484cc61044360748b5cf z914 (by decide +kernel)
lemma z916:V 219 209 qa8 4:=trC 0x461041c2005003181 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z917:V 511 241 qa8 5:=ePV (Q:=241) (M:=511) (A:=qa8) (K:=5) (Tz:=241) (Uz:=270) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(219,5)]) (by decide +kernel) (bc z916 Nz) (by decide +kernel)
lemma z918:V 4039 1921 qa1 5:=trC 0x2882852c92c6247244 z917 (by decide +kernel)
lemma z919:V 4088 1920 qa1 4:=trC 0x1091c32860c70c12442881022c5 z810 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z920:V 4095 1921 qa1 6:=ePV (Q:=1921) (M:=4095) (A:=qa1) (K:=6) (Tz:=1921) (Uz:=2174) (mQ:=qn3) (Gz:=2080) (Iz:=2144) (Lz:=[(4039,6),(4088,5)]) (by decide +kernel) (bc z918 (bc z919 Nz)) (by decide +kernel)
lemma z921:V 32319 15361 qa77 6:=trC 0x34b34838c38930a307 z920 (by decide +kernel)
lemma z922:V 32760 15616 qa77 6:=trC 0x1c23480c618324c309301387 z920 (by decide +kernel)
lemma z923:V 511 417 qa1 5:=trC 0x1070411c4149 z832 (by decide +kernel)
lemma z924:V 3647 1569 qa1 5:=trC 0x471012840881422c52c9283246 z832 (by decide +kernel)
lemma z925:V 1731 1665 qa1 4:=trC 0x461c4282005183241 z767 (by decide +kernel)
lemma z926:V 3504 1440 qa1 4:=trC 0x1062841c22c3201 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z927:V 4095 1953 qa1 7:=ePV (Q:=1953) (M:=4095) (A:=qa1) (K:=7) (Tz:=1953) (Uz:=2142) (mQ:=qn24) (Gz:=qn2) (Iz:=9054305) (Lz:=[(511,6),(3647,6),(1731,5),(3504,5)]) (by decide +kernel) (bc z923 (bc z924 (bc z925 (bc z926 Nz)))) (by decide +kernel)
lemma z928:V 32711 15617 qa77 7:=trC 0x1c528834b18424730a2062c938c z927 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z929:V 32767 15617 qa77 8:=ePV (Q:=15617) (M:=32767) (A:=qa77) (K:=8) (Tz:=15617) (Uz:=17150) (mQ:=18014398509481983) (Gz:=133152) (Iz:=133217) (Lz:=[(32319,7),(32760,7),(32711,8)]) (by decide +kernel) (bc z921 (bc z922 (bc z928 Nz))) (by decide +kernel)
lemma z930:V 23812822 6963202 qa3 8:=trC 0x1c530808244b58e1842c708140a54d4063895434cc60f z929 (by decide +kernel)
lemma z931:V 54 20 [7,56,9,36] 3:=trC 0x44102141 z78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z932:V 63 29 [7,56,9,36] 4:=ePV (Q:=29) (M:=63) (A:=[7,56,9,36]) (K:=4) (Tz:=29) (Uz:=34) (mQ:=255) (Gz:=32) (Iz:=32) (Lz:=[(54,4)]) (by decide +kernel) (bc z931 Nz) (by decide +kernel)
lemma z933:V 455 197 qa8 4:=trC 0x1c5206184 z932 (by decide +kernel)
lemma z934:V 438 164 qa8 3:=trC 0x411031c51c2144206 z852 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z935:V 511 229 qa8 5:=ePV (Q:=229) (M:=511) (A:=qa8) (K:=5) (Tz:=229) (Uz:=282) (mQ:=qn0) (Gz:=2080) (Iz:=2144) (Lz:=[(455,5),(438,4)]) (by decide +kernel) (bc z933 (bc z934 Nz)) (by decide +kernel)
lemma z936:V 57582 24714 qa2 5:=trC 0x1850823881440813473863833c9 z935 (by decide +kernel)
lemma z937:V 3549 1304 qa12 5:=trC 0x812842822c52c92c6 z832 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z938:V 4095 1818 qa12 6:=ePV (Q:=1818) (M:=4095) (A:=qa12) (K:=6) (Tz:=1818) (Uz:=2277) (mQ:=qn24) (Gz:=32) (Iz:=32) (Lz:=[(3549,6)]) (by decide +kernel) (bc z937 Nz) (by decide +kernel)
lemma z939:V 65295 28938 qa2 6:=trC 0x2872c824620538b3cc34a309 z938 (by decide +kernel)
lemma z940:V 56784 20864 qa2 5:=trC 0x2872813842c82c23c53c3306 z832 (by decide +kernel)
lemma z941:V 3120 1056 qa1 3:=trC 0x1042821432c1 z78 (by decide +kernel)
lemma z942:V 4039 1604 qa1 5:=trC 0x1c70412842080822c5246 z832 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z943:V 4095 1636 qa1 6:=ePV (Q:=1636) (M:=4095) (A:=qa1) (K:=6) (Tz:=1636) (Uz:=2459) (mQ:=qn3) (Gz:=2080) (Iz:=2082) (Lz:=[(3120,4),(4039,6)]) (by decide +kernel) (bc z941 (bc z942 Nz)) (by decide +kernel)
lemma z944:V 56797 20872 qa2 6:=trC 0x8218528838b18420730a2033862c93cc z943 (by decide +kernel)
lemma z945:V 3647 1573 qa1 5:=trC 0x2882472c9 z935 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z946:V 4095 1573 qa1 6:=ePV (Q:=1573) (M:=4095) (A:=qa1) (K:=6) (Tz:=1573) (Uz:=2522) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(3647,6)]) (by decide +kernel) (bc z945 Nz) (by decide +kernel)
lemma z947:V 61166 24714 qa2 6:=trC 0x28818508238b24714408134a2c93863833cc z946 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z948:V 65535 29066 qa2 8:=ePV (Q:=29066) (M:=65535) (A:=qa2) (K:=8) (Tz:=29066) (Uz:=36469) (mQ:=qn6) (Gz:=qn8) (Iz:=562440290) (Lz:=[(57582,6),(65295,7),(56784,6),(56797,7),(61166,7)]) (by decide +kernel) (bc z936 (bc z939 (bc z940 (bc z944 (bc z947 Nz))))) (by decide +kernel)
lemma z949:V 15744495 7341322 qa3 8:=trC 0x1c730b58f1c62ca54e1c530950d50854c5d0 z948 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z950:V qn1 8013066 qa3 11:=ePV (Q:=8013066) (M:=qn1) (A:=qa3) (K:=11) (Tz:=8013066) (Uz:=25541365) (mQ:=qn40) (Gz:=qn35) (Iz:=622211675454064806) (Lz:=[(6488070,5),(31388701,9),(439725,7),(1014750,9),(16236000,9),(15153166,8),(32441280,8),(31359933,9),(23812822,9),(15744495,9)]) (by decide +kernel) (bc z884 (bc z890 (bc z891 (bc z892 (bc z902 (bc z903 (bc z904 (bc z915 (bc z930 (bc z949 Nz)))))))))) (by decide +kernel)
lemma z951:V 4316237610176 3302301697152 us4095 11:=trC 0x9889439cda12a579c618148b610795a0a2c55cf7548d934798274c6517d6649484a4e713898 z950 (by decide +kernel)
lemma z952:V 22020117 1048580 qa3 4:=trC 0x101102586604505 z791 (by decide +kernel)
lemma z953:V 5406725 1212420 qa3 4:=trC 0x5860844425050033c1 z767 (by decide +kernel)
lemma z954:V 21140 17028 qa3 4:=trC 0x3060841c2385383241 z767 (by decide +kernel)
lemma z955:V 24894487 3325958 qa3 8:=trC 0x58630208a44e60738310b4cf5055015093cd5482c43cc410 z889 (by decide +kernel)
lemma z956:V 14057901 9863308 qa3 7:=trC 0x58b08544250c1490063c35ca007481 z776 (by decide +kernel)
lemma z957:V 30471 20486 qa2 4:=trC 0x289386287304248345 z810 (by decide +kernel)
lemma z958:V 61152 49248 qa2 4:=trC 0x2893831862473412442c83c22c5 z810 (by decide +kernel)
lemma z959:V 61695 53358 qa2 6:=trC 0x1861c70820c338a3093cb34c z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z960:V 65535 53358 qa2 7:=ePV (Q:=53358) (M:=65535) (A:=qa2) (K:=7) (Tz:=53358) (Uz:=12177) (mQ:=qn31) (Gz:=133152) (Iz:=133282) (Lz:=[(30471,5),(61152,5),(61695,7)]) (by decide +kernel) (bc z957 (bc z958 (bc z959 Nz))) (by decide +kernel)
lemma z961:V 507375 426190 qa3 7:=trC 0x30b1c744f3091453cd34c3c849034a48640e z960 (by decide +kernel)
lemma z962:V 22730400 1229440 qa3 7:=trC 0x30558244b4445011473ca3866033c94cc z927 (by decide +kernel)
lemma z963:V 29389724 8405644 qa3 7:=trC 0x30558208b3445c120734a38660334930c z927 (by decide +kernel)
lemma z964:V 3549 2244 qa2 5:=trC 0x2810842032861092c2 z826 (by decide +kernel)
lemma z965:V 438 166 qa8 4:=trC 0x1061c4203201 z767 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z966:V 511 167 qa8 5:=ePV (Q:=167) (M:=511) (A:=qa8) (K:=5) (Tz:=167) (Uz:=344) (mQ:=qn0) (Gz:=32) (Iz:=32) (Lz:=[(438,5)]) (by decide +kernel) (bc z965 Nz) (by decide +kernel)
lemma z967:V 61152 18656 qa2 5:=trC 0x2853881822443471412c63c9383 z966 (by decide +kernel)
lemma z968:V 61695 20710 qa2 6:=trC 0x820c10c33863c530734830a3493cb38c z717 (by decide +kernel)
lemma z969:V 65295 22534 qa2 7:=trC 0x28c0843883053463c7 z800 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z970:V 65535 22758 qa2 8:=ePV (Q:=22758) (M:=65535) (A:=qa2) (K:=8) (Tz:=22758) (Uz:=42777) (mQ:=qn31) (Gz:=qn2) (Iz:=8525986) (Lz:=[(3549,6),(61152,6),(61695,7),(65295,8)]) (by decide +kernel) (bc z964 (bc z967 (bc z968 (bc z969 Nz)))) (by decide +kernel)
lemma z971:V 777975 180934 qa3 8:=trC 0x30b1c744f3091453cd2ca1c640e44c1c44484d0 z970 (by decide +kernel)
lemma z972:V 20485 4100 qa2 3:=trC 0x384082303 z78 (by decide +kernel)
lemma z973:V 21765 5380 qa2 4:=trC 0x386084282305003201 z767 (by decide +kernel)
lemma z974:V 26118 9222 qa2 4:=trC 0x386284082345243241 z767 (by decide +kernel)
lemma z975:V 26208 9312 qa2 4:=trC 0x386284182345243381 z767 (by decide +kernel)
lemma z976:V 4095 1510 qa2 6:=trC 0x820c10c32862c520724820a2cb z717 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z977:V 65535 13798 qa2 8:=ePV (Q:=13798) (M:=65535) (A:=qa2) (K:=8) (Tz:=13798) (Uz:=51737) (mQ:=qn6) (Gz:=qn5) (Iz:=36030003492) (Lz:=[(20485,4),(20560,4),(21765,5),(26118,5),(26208,5),(4095,7)]) (by decide +kernel) (bc z972 (bc z765 (bc z973 (bc z974 (bc z975 (bc z976 Nz)))))) (by decide +kernel)
lemma z978:V 24871671 3310278 qa3 8:=trC 0x58f44b1c76101044cc24850d60914554e40a406 z977 (by decide +kernel)
lemma z979:V 13645229 9437324 qa3 7:=trC 0x3015871ca08428250814b3053435c95cc346 z840 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z980:V 511 375 qa8 5:=ePV (Q:=375) (M:=511) (A:=qa8) (K:=5) (Tz:=375) (Uz:=136) (mQ:=16383) (Gz:=32) (Iz:=32) (Lz:=[(219,5)]) (by decide +kernel) (bc z773 Nz) (by decide +kernel)
lemma z981:V 30471 22023 qa0 5:=trC 0x348245307204389286 z980 (by decide +kernel)
lemma z982:V 48048 4784 qa0 5:=trC 0x3452481423c42c7241306343 z966 (by decide +kernel)
lemma z983:V 4039 643 qa1 5:=trC 0x2811c40472c32062c9242245288 z826 (by decide +kernel)
lemma z984:V 4088 696 qa1 5:=trC 0x2852822c42071412462c3 z966 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z985:V 4095 699 qa1 6:=ePV (Q:=699) (M:=4095) (A:=qa1) (K:=6) (Tz:=699) (Uz:=3396) (mQ:=qn3) (Gz:=2080) (Iz:=2080) (Lz:=[(4039,6),(4088,6)]) (by decide +kernel) (bc z983 (bc z984 Nz)) (by decide +kernel)
lemma z986:V 48059 4787 qa0 6:=trC 0x34b2481453cc3c90c324630a3c7304 z985 (by decide +kernel)
lemma z987:V 57582 16550 qa0 5:=trC 0x3423481453c30c93463813c73c4 z917 (by decide +kernel)
lemma z988:V 61152 18080 qa0 5:=trC 0x3422481453c32c9246381287284 z917 (by decide +kernel)
lemma z989:V 4095 1719 qa0 6:=trC 0x2462c52072880c10c32892cb z733 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z990:V 65535 22199 qa0 8:=ePV (Q:=22199) (M:=65535) (A:=qa0) (K:=8) (Tz:=22199) (Uz:=43336) (mQ:=qn10) (Gz:=qn5) (Iz:=36012955810) (Lz:=[(30471,6),(48048,6),(48059,7),(57582,6),(61152,6),(4095,7)]) (by decide +kernel) (bc z981 (bc z982 (bc z986 (bc z987 (bc z988 (bc z989 Nz)))))) (by decide +kernel)
lemma z991:V 32441310 10879694 qa3 8:=trC 0x58e44a0821c66104cc10444854d4090811855cf48b183407 z990 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z992:V qn1 11977422 qa3 11:=ePV (Q:=11977422) (M:=qn1) (A:=qa3) (K:=11) (Tz:=11977422) (Uz:=21577009) (mQ:=qn41) (Gz:=2398662340505216616480) (Iz:=2549731662759256025510) (Lz:=[(22020117,5),(5406725,5),(21140,5),(24894487,9),(14057901,8),(507375,8),(22730400,8),(29389724,8),(777975,9),(24871671,9),(13645229,8),(32441310,9)]) (by decide +kernel) (bc z952 (bc z953 (bc z954 (bc z955 (bc z956 (bc z961 (bc z962 (bc z963 (bc z971 (bc z978 (bc z979 (bc z991 Nz)))))))))))) (by decide +kernel)
lemma z993:V 3258813626075 767727830154 us4095 11:=trC 0x98da579039489d298b79518649040f89998aa5448e85898955354c7d6947a51 z992 (by decide +kernel)
lemma z994:V 43530 10250 qa0 4:=trC 0x2463442c53c3341 z767 (by decide +kernel)
lemma z995:V 61695 12362 qa0 7:=trC 0x14c1091ca18b0443483053c6387 z800 (by decide +kernel)
def tc996:TreeB:=(.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (43520,3,[2560,34816])) (.bZ 80 (.leaf (771,3,[257,768])) (.leaf (771,3,[3,257])))) (.bZ 160 (.leaf (20560,3,[16448,20480])) (.bZ 200 (.leaf (204,3,[68,192])) (.leaf (43520,3,[34816,40960]))))) (.bZ 360 (.bZ 280 (.leaf (204,3,[12,68])) (.bZ 320 (.leaf (61152,6,[224,3808,17472,34944,57344])) (.leaf (24672,3,[96,16448])))) (.bZ 400 (.leaf (61152,6,[3584,17472,34944,57344])) (.bZ 440 (.leaf (47883,6,[2816,4353,34824,45056,45067])) (.leaf (238,5,[14,136,204,224])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (28784,5,[112,4112,20560,28672])) (.bZ 560 (.leaf (47883,6,[11,2816,4353,34824])) (.leaf (1911,7,[7,112,273,1092])))) (.bZ 640 (.leaf (24678,5,[6,102,16452])) (.bZ 680 (.leaf (102,3,[68,96])) (.leaf (102,3,[6,68]))))) (.bZ 840 (.bZ 760 (.leaf (20560,3,[80,16448])) (.bZ 800 (.leaf (36873,3,[4097,36864])) (.leaf (36873,3,[9,32776])))) (.bZ 920 (.bZ 880 (.leaf (1911,6,[7,273,1092,1140,1792])) (.leaf (47883,6,[2816,2827,4353,34824]))) (.bZ 960 (.leaf (24672,3,[16448,24576])) (.leaf (24678,5,[16452,24576,24672])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc996:treeOK 65535 14666 tc996=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z996:V 65535 14666 qa0 9:=ePX (Q:=14666) (M:=65535) (A:=qa0) (K:=9) (Tz:=14666) (Uz:=50869) (mQ:=qn6) (Gz:=2080) (Iz:=2148) (Lz:=[(43530,5),(61695,8)]) (speedPick (marker5 tc996) oc996) (by decide +kernel) (bc z994 (bc z995 Nz)) (by decide +kernel)
lemma z997:V 3007563697265 2268825125920 us4095 9:=trC 0x9ca946902a4e58b58710388f48958578d5cc5c89448d0 z996 (by decide +kernel)
lemma z998:V 28784 12368 qa0 4:=trC 0x345386304382183341 z932 (by decide +kernel)
lemma z999:V 45067 12297 qa0 4:=trC 0x3453c6304303 z932 (by decide +kernel)
lemma z1000:V 3591 1541 qa1 4:=trC 0x2852c6244 z932 (by decide +kernel)
lemma z1001:V 4088 1800 qa1 5:=trC 0x1071c12841482022c52892c3246 z832 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1002:V 4095 1805 qa1 6:=ePV (Q:=1805) (M:=4095) (A:=qa1) (K:=6) (Tz:=1805) (Uz:=2290) (mQ:=qn24) (Gz:=2080) (Iz:=2081) (Lz:=[(3591,5),(4088,6)]) (by decide +kernel) (bc z1000 (bc z1001 Nz)) (by decide +kernel)
lemma z1003:V 48059 14361 qa0 6:=trC 0x14524834b2462c90c33cc2443c730a z1002 (by decide +kernel)
lemma z1004:V 57582 8264 qa0 5:=trC 0x411473440821483853431493c6 z822 (by decide +kernel)
lemma z1005:V 60928 10240 qa0 4:=trC 0x3433813c22462842c5 z791 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1006:V 511 41 qa8 3:=ePV (Q:=41) (M:=511) (A:=qa8) (K:=3) (Tz:=41) (Uz:=470) (mQ:=262143) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1007:V 1911 81 qa6 3:=trC 0x248145289186287284 z1006 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1008:V 511 269 qa8 4:=ePV (Q:=269) (M:=511) (A:=qa8) (K:=4) (Tz:=269) (Uz:=242) (mQ:=qn0) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1009:V 3003 2073 qa6 4:=trC 0x2481452071442c9246243 z1008 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1010:V 4095 2137 qa6 6:=ePV (Q:=2137) (M:=4095) (A:=qa6) (K:=6) (Tz:=2137) (Uz:=1958) (mQ:=qn3) (Gz:=2080) (Iz:=2146) (Lz:=[(1911,4),(3003,5)]) (by decide +kernel) (bc z1007 (bc z1009 Nz)) (by decide +kernel)
lemma z1011:V 4095 2137 qa0 6:=trC 0x0 z1010 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1012:V 65535 14425 qa0 8:=ePV (Q:=14425) (M:=65535) (A:=qa0) (K:=8) (Tz:=14425) (Uz:=51110) (mQ:=qn6) (Gz:=qn5) (Iz:=36029733091) (Lz:=[(28784,5),(45067,5),(48059,7),(57582,6),(60928,5),(4095,7)]) (by decide +kernel) (bc z998 (bc z999 (bc z1003 (bc z1004 (bc z1005 (bc z1011 Nz)))))) (by decide +kernel)
lemma z1013:V 913275 114993 qa7 8:=trC 0x2ca18640e40b0c320748f48c1044884d04094054cd z1012 (by decide +kernel)
lemma z1014:V 1014750 213268 qa7 8:=trC 0x2c504118940d3470c334b48f4060c21ca44e4882c448c4d0 z856 (by decide +kernel)
lemma z1015:V 40970 8200 qa0 3:=trC 0x443423433c1 z78 (by decide +kernel)
lemma z1016:V 48048 14352 qa0 5:=trC 0x1472413442c23c53c93c3306 z832 (by decide +kernel)
lemma z1017:V 61166 26636 qa0 6:=trC 0x14824534b34408138a1492c63433cc z946 (by decide +kernel)
lemma z1018:V 1911 21 qa6 3:=trC 0x248142145289183186287281284 z1006 (by decide +kernel)
lemma z1019:V 3822 2060 qa6 3:=trC 0x1482422451892832862872c1 z1006 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1020:V 4095 2077 qa6 6:=ePV (Q:=2077) (M:=4095) (A:=qa6) (K:=6) (Tz:=2077) (Uz:=2018) (mQ:=qn3) (Gz:=133152) (Iz:=137378) (Lz:=[(1911,4),(3822,4),(3003,5)]) (by decide +kernel) (bc z1018 (bc z1019 (bc z1009 Nz))) (by decide +kernel)
lemma z1021:V 4095 2077 qa0 6:=trC 0x0 z1020 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1022:V 65535 30749 qa0 8:=ePV (Q:=30749) (M:=65535) (A:=qa0) (K:=8) (Tz:=30749) (Uz:=34786) (mQ:=qn31) (Gz:=qn2) (Iz:=8788132) (Lz:=[(40970,4),(48048,6),(61166,7),(4095,7)]) (by decide +kernel) (bc z1015 (bc z1016 (bc z1017 (bc z1021 Nz)))) (by decide +kernel)
lemma z1023:V 777975 245813 qa7 8:=trC 0x1862ca40e1c730b44f2c844c1044d04453094cd z1022 (by decide +kernel)
def tc1024:TreeB:=(.bZ 720 (.bZ 360 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (328000,3,[262400,327680])) (.leaf (328000,3,[320,262400]))) (.bZ 120 (.leaf (589842,3,[524304,589824])) (.leaf (25344,3,[768,16896])))) (.bZ 240 (.bZ 200 (.leaf (589842,3,[18,524304])) (.leaf (459214,6,[14,131204,262408,458752]))) (.bZ 280 (.leaf (574464,3,[540672,557056])) (.bZ 320 (.leaf (675840,3,[20480,540672])) (.leaf (675840,3,[540672,655360])))))) (.bZ 520 (.bZ 440 (.bZ 400 (.leaf (852826,6,[832,858,262408,524816,851968])) (.leaf (852824,6,[832,524816,787224,851968]))) (.bZ 480 (.leaf (608256,3,[18432,540672])) (.leaf (608256,3,[540672,589824])))) (.bZ 600 (.bZ 560 (.leaf (15855,6,[480,1057,4228,15624])) (.leaf (879424,6,[832,27456,270592,541184,851968]))) (.bZ 640 (.leaf (589842,3,[65538,589824])) (.bZ 680 (.leaf (852826,7,[832,262408,524816,851968])) (.leaf (879424,6,[26624,27456,270592,541184,851968]))))))) (.bZ 1080 (.bZ 880 (.bZ 800 (.bZ 760 (.leaf (879424,7,[832,270592,541184,851968])) (.leaf (607235,5,[1025,17408,540672,589824]))) (.bZ 840 (.leaf (574464,3,[17408,540672])) (.leaf (642067,6,[19456,19475,33793,540688])))) (.bZ 960 (.bZ 920 (.leaf (852826,6,[262408,524816,851968,851994])) (.leaf (983958,6,[22,131972,262400,524816,983040]))) (.bZ 1000 (.leaf (641043,6,[19,18432,51201,540688])) (.bZ 1040 (.leaf (642675,6,[19,19475,33825,541296])) (.leaf (743446,6,[22,22528,135172,540688])))))) (.bZ 1240 (.bZ 1160 (.bZ 1120 (.leaf (852826,6,[26,858,262408,524816,851968])) (.leaf (852826,6,[832,262408,524816,524826,851968]))) (.bZ 1200 (.leaf (17971,4,[3,19,1057,16944,17408])) (.leaf (863040,4,[270592,525120,851968])))) (.bZ 1320 (.bZ 1280 (.leaf (743446,6,[22,22528,540688,675860])) (.leaf (332166,4,[384,4228,65670,266502,327680]))) (.bZ 1360 (.leaf (608274,5,[18432,540688,608256])) (.bZ 1400 (.leaf (912411,4,[27,98307,322569,540688,884736])) (.leaf (879424,6,[832,26624,541184,811776,851968]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc1024:treeOK qn0 246069 tc1024=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1024:V qn0 246069 qa7 10:=ePX (Q:=246069) (M:=qn0) (A:=qa7) (K:=10) (Tz:=246069) (Uz:=802506) (mQ:=qn32) (Gz:=133152) (Iz:=137313) (Lz:=[(913275,9),(1014750,9),(777975,9)]) (speedPick (marker5 tc1024) oc1024) (by decide +kernel) (bc z1013 (bc z1014 (bc z1023 Nz))) (by decide +kernel)
lemma z1025:V 3567943421626 2210297545898 us4095 10:=trC 0xa0c6cd70e64b74f947248649246a0aa518528937d08d49020c3104901a05 z1024 (by decide +kernel)
lemma z1026:V 1799 774 qa12 4:=trC 0x85006044282203241 z932 (by decide +kernel)
lemma z1027:V 1911 790 qa12 5:=trC 0x185282088144241287286203249 z935 (by decide +kernel)
lemma z1028:V 221 156 qa12 4:=trC 0x850061821c1 z932 (by decide +kernel)
lemma z1029:V 3549 412 qa12 5:=trC 0x2851820882c40812c7206283289 z935 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1030:V 4095 926 qa12 7:=ePV (Q:=926) (M:=4095) (A:=qa12) (K:=7) (Tz:=926) (Uz:=3169) (mQ:=qn3) (Gz:=qn2) (Iz:=8792162) (Lz:=[(1799,5),(1911,6),(221,5),(3549,6)]) (by decide +kernel) (bc z1026 (bc z1027 (bc z1028 (bc z1029 Nz)))) (by decide +kernel)
lemma z1031:V 777239 115734 qa15 7:=trC 0x3072c638828544b40a4cc3c9444 z1030 (by decide +kernel)
lemma z1032:V 507375 99590 qa15 8:=trC 0x3054411c908d3474831cb0cf2c640234a40e3c4450 z856 (by decide +kernel)
lemma z1033:V 980925 50452 qa15 8:=trC 0x4453011c908d4873431cb0cf4c60c244e3c83c44cc450 z856 (by decide +kernel)
def tc1034:TreeB:=(.bZ 960 (.bZ 480 (.bZ 240 (.bZ 120 (.bZ 40 (.leaf (5125,3,[5,1025])) (.bZ 80 (.leaf (396,3,[12,264])) (.leaf (163845,3,[5,32769])))) (.bZ 160 (.leaf (9504,3,[288,1056])) (.bZ 200 (.leaf (5125,3,[1025,5120])) (.leaf (29596,6,[28,8456,16912,28672]))))) (.bZ 360 (.bZ 280 (.leaf (3075,3,[1025,3072])) (.bZ 320 (.leaf (3075,3,[3,1025])) (.leaf (163845,3,[32769,163840])))) (.bZ 400 (.leaf (1014720,6,[960,30720,67648,270592,541184])) (.bZ 440 (.leaf (13741,6,[13,1057,8456,13325])) (.leaf (295200,3,[262400,294912])))))) (.bZ 720 (.bZ 600 (.bZ 520 (.leaf (557073,3,[32769,557056])) (.bZ 560 (.leaf (426413,6,[13,32801,262408,425984])) (.leaf (1014720,6,[960,67648,270592,541184,983040])))) (.bZ 640 (.leaf (426413,6,[13,416,32801,262408,426017])) (.bZ 680 (.leaf (168965,5,[5120,5125,33793])) (.leaf (13741,6,[13,416,1057,8456,13345]))))) (.bZ 840 (.bZ 760 (.leaf (426413,6,[13,416,32801,295209])) (.bZ 800 (.leaf (459214,6,[14,462,65602,262408])) (.leaf (29596,6,[28,924,8456,16912])))) (.bZ 880 (.leaf (13741,6,[13,1057,8456,13312,13728])) (.bZ 920 (.leaf (13741,6,[13,416,1057,9513])) (.leaf (236551,6,[7168,33793,101379,229376]))))))) (.bZ 1440 (.bZ 1200 (.bZ 1080 (.bZ 1000 (.leaf (608256,3,[67584,589824])) (.bZ 1040 (.leaf (426413,7,[13,416,32801,262408])) (.leaf (13741,7,[13,416,1057,8456])))) (.bZ 1120 (.leaf (328000,3,[262400,327680])) (.bZ 1160 (.leaf (13741,6,[13,1057,5285,13312])) (.leaf (426413,6,[13,32801,262408,425997]))))) (.bZ 1320 (.bZ 1240 (.leaf (13741,6,[13,8456,9513,13312])) (.bZ 1280 (.leaf (396,3,[264,384])) (.leaf (168965,5,[33793,163840,163845])))) (.bZ 1360 (.leaf (25344,3,[8448,24576])) (.bZ 1400 (.leaf (709653,6,[21504,33793,574481,688128])) (.leaf (491919,6,[15,32769,65922,262408,491520])))))) (.bZ 1680 (.bZ 1560 (.bZ 1480 (.leaf (13741,7,[13,1057,8456,13312])) (.bZ 1520 (.leaf (426413,6,[13,32801,262408,425984,426400])) (.leaf (709653,6,[21504,540688,675860,688128])))) (.bZ 1600 (.leaf (459214,5,[448,65614,458752,459016])) (.bZ 1640 (.leaf (363648,3,[3072,33920,67584,360448])) (.leaf (29596,5,[896,16924,28672,28936]))))) (.bZ 1800 (.bZ 1720 (.leaf (229408,3,[32800,65568])) (.bZ 1760 (.leaf (836609,3,[33793,279552,540672,819200])) (.leaf (777975,7,[23552,34529,67671,541200,753664])))) (.bZ 1880 (.bZ 1840 (.leaf (13741,6,[13,416,1057,9513,13312])) (.leaf (30493,6,[29,1025,8456,17168,29696]))) (.bZ 1920 (.leaf (234503,6,[5120,33793,70658,229376])) (.leaf (777975,7,[23552,34529,67650,541207,753664]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc1034:treeOK qn0 115990 tc1034=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1034:V qn0 115990 qa15 10:=ePX (Q:=115990) (M:=qn0) (A:=qa15) (K:=10) (Tz:=115990) (Uz:=932585) (mQ:=qn34) (Gz:=133152) (Iz:=137314) (Lz:=[(777239,8),(507375,9),(980925,9)]) (speedPick (marker5 tc1034) oc1034) (by decide +kernel) (bc z1031 (bc z1032 (bc z1033 Nz))) (by decide +kernel)
lemma z1035:V 3147150864435 71949418530 us4095 10:=trC 0x98834744a3064099cd4cc5cf48b58ea527d18d47908939039c59c4 z1034 (by decide +kernel)
lemma z1036:V 24141536 3163200 qa3 6:=trC 0x1ca1cb14918c5826035015443063871c5388 z1010 (by decide +kernel)
lemma z1037:V 31488960 10510400 qa3 6:=trC 0x1ca1cb18c5826035c1544306387345388 z1010 (by decide +kernel)
lemma z1038:V 15855 9290 qa3 6:=trC 0x1ca14b18c0820030c1306307345308 z1010 (by decide +kernel)
lemma z1039:V 24894464 3687424 qa3 6:=trC 0x44a40b3c94cc3024c3401384586547505608 z1010 (by decide +kernel)
lemma z1040:V 31359005 9961496 qa3 6:=trC 0x44a3cb4894cc0820030c11045865075c5608 z1010 (by decide +kernel)
lemma z1041:V 3003 393 qa6 4:=trC 0x1482452472041492c62c3 z1008 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1042:V 4095 1485 qa6 5:=ePV (Q:=1485) (M:=4095) (A:=qa6) (K:=5) (Tz:=1485) (Uz:=2610) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(3003,5)]) (by decide +kernel) (bc z1041 Nz) (by decide +kernel)
lemma z1043:V 1013790 352282 qa15 5:=trC 0x3062c538834744a4094cc48b0820814c44c3 z1042 (by decide +kernel)
lemma z1044:V 65295 23820 qa0 5:=trC 0x460050c808734a3093cc38b3423013c4383 z1042 (by decide +kernel)
lemma z1045:V 511 324 qa1 3:=trC 0x1080c9003186 z1006 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1046:V 4095 836 qa1 4:=ePV (Q:=836) (M:=4095) (A:=qa1) (K:=4) (Tz:=836) (Uz:=3259) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc z1045 Nz) (by decide +kernel)
lemma z1047:V 48059 6408 qa0 4:=trC 0x14534b24814430a2073063033cc3c9 z1046 (by decide +kernel)
lemma z1048:V 1911 1284 qa6 3:=trC 0x148245249003246284 z1006 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1049:V 4095 3340 qa6 4:=ePV (Q:=3340) (M:=4095) (A:=qa6) (K:=4) (Tz:=3340) (Uz:=755) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(1911,4)]) (by decide +kernel) (bc z1048 Nz) (by decide +kernel)
lemma z1050:V 4095 3340 qa0 4:=trC 0x0 z1049 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1051:V 4095 1292 qa6 4:=ePV (Q:=1292) (M:=4095) (A:=qa6) (K:=4) (Tz:=1292) (Uz:=2803) (mQ:=qn9) (Gz:=32) (Iz:=32) (Lz:=[(1911,4)]) (by decide +kernel) (bc z1048 Nz) (by decide +kernel)
lemma z1052:V 61695 20492 qa0 4:=trC 0x34a3093cc38b z1051 (by decide +kernel)
lemma z1053:V 65520 23808 qa0 4:=trC 0x1c51c73423c13033842c92cb z1049 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1054:V 4095 2884 qa1 4:=ePV (Q:=2884) (M:=4095) (A:=qa1) (K:=4) (Tz:=2884) (Uz:=1211) (mQ:=qn3) (Gz:=32) (Iz:=32) (Lz:=[(511,4)]) (by decide +kernel) (bc z1045 Nz) (by decide +kernel)
lemma z1055:V 30583 21764 qa0 4:=trC 0x14524834b14420730a20634938c z1054 (by decide +kernel)
lemma z1056:V 61166 19468 qa0 4:=trC 0x14534234824b3443c13472ca346383389 z1054 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1057:V 65535 23820 qa0 6:=ePV (Q:=23820) (M:=65535) (A:=qa0) (K:=6) (Tz:=23820) (Uz:=41715) (mQ:=qn6) (Gz:=qn7) (Iz:=2303738648672) (Lz:=[(65295,6),(48059,5),(4095,5),(61695,5),(65520,5),(30583,5),(61166,5)]) (by decide +kernel) (bc z1044 (bc z1047 (bc z1050 (bc z1052 (bc z1053 (bc z1055 (bc z1056 Nz))))))) (by decide +kernel)
lemma z1058:V 980925 320536 qa15 6:=trC 0x1c608244e30a1c53cd2893c83c44d038c2874c348f44b z1057 (by decide +kernel)
lemma z1059:V 236551 99330 qa15 4:=trC 0x883054420072843c14492c6403 z1008 (by decide +kernel)
lemma z1060:V 1911 786 qa12 4:=trC 0x88185282007004201289243 z1008 (by decide +kernel)
lemma z1061:V 3549 408 qa12 4:=trC 0x882851820072042812c6 z1008 (by decide +kernel)
lemma z1062:V 3822 650 qa12 4:=trC 0x1882850821472440811492c6243 z1008 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1063:V 4095 922 qa12 6:=ePV (Q:=922) (M:=4095) (A:=qa12) (K:=6) (Tz:=922) (Uz:=3173) (mQ:=qn24) (Gz:=133152) (Iz:=137313) (Lz:=[(1911,5),(3549,5),(3822,5)]) (by decide +kernel) (bc z1060 (bc z1061 (bc z1062 Nz))) (by decide +kernel)
lemma z1064:V 777239 115730 qa15 6:=trC 0x1043072852c638844b3c940a4cc z1063 (by decide +kernel)
lemma z1065:V 777952 115776 qa15 6:=trC 0x1ca1cb14918c4424c33c14043063871c5388 z1010 (by decide +kernel)
lemma z1066:V 1014720 352320 qa15 6:=trC 0x1ca1cb18c4424c3481404306387345388 z1010 (by decide +kernel)
lemma z1067:V 15855 9290 qa15 6:=trC 0x1ca14b18c0820030c1306307345308 z1010 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1068:V qn0 386138 qa15 9:=ePV (Q:=386138) (M:=qn0) (A:=qa15) (K:=9) (Tz:=386138) (Uz:=662437) (mQ:=qn36) (Gz:=qn7) (Iz:=2373548918947) (Lz:=[(1013790,6),(980925,7),(236551,5),(777239,7),(777952,7),(1014720,7),(15855,7)]) (by decide +kernel) (bc z1043 (bc z1058 (bc z1059 (bc z1064 (bc z1065 (bc z1066 (bc z1067 Nz))))))) (by decide +kernel)
lemma z1069:V 32538623 11560026 qa3 9:=trC 0x5925106145d3551 z1068 (by decide +kernel)
lemma z1070:V 33553439 12084250 qa3 9:=trC 0x4483c640a4894c70453122902d435339158d50b54f5ce60c z1068 (by decide +kernel)
lemma z1071:V 61695 20673 qa0 6:=trC 0x4a0cb08900c3423c33813041c71c5 z1010 (by decide +kernel)
lemma z1072:V 65520 22720 qa0 6:=trC 0x20b1421031811c43463073853c8 z1010 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1073:V 65535 22721 qa0 7:=ePV (Q:=22721) (M:=65535) (A:=qa0) (K:=7) (Tz:=22721) (Uz:=42814) (mQ:=qn10) (Gz:=2080) (Iz:=2080) (Lz:=[(61695,7),(65520,7)]) (by decide +kernel) (bc z1071 (bc z1072 Nz)) (by decide +kernel)
lemma z1074:V 1048560 363536 qa36 7:=trC 0x34a14234644e38b18338748f30910130540d3cc1c43c84d0 z1073 (by decide +kernel)
lemma z1075:V 1911 1045 qa36 4:=trC 0x248145207144289286 z1008 (by decide +kernel)
lemma z1076:V 3003 2073 qa36 4:=trC 0x2481452071442c9246243 z1008 (by decide +kernel)
lemma z1077:V 974862 294924 qa36 4:=trC 0x3484453874840813c94c6483 z1008 (by decide +kernel)
lemma z1078:V 61695 32797 qa0 6:=trC 0x34a38b3cc309 z1020 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1079:V 65535 35869 qa0 7:=ePV (Q:=35869) (M:=65535) (A:=qa0) (K:=7) (Tz:=35869) (Uz:=29666) (mQ:=qn6) (Gz:=32) (Iz:=32) (Lz:=[(61695,7)]) (by decide +kernel) (bc z1078 Nz) (by decide +kernel)
lemma z1080:V 65535 35869 qa36 7:=trC 0x0 z1079 (by decide +kernel)
lemma z1081:V 1044735 360477 qa36 7:=trC 0x14e44a18f48b1cd3c54c90c140c z1079 (by decide +kernel)
lemma z1082:V 1911 1045 qa0 4:=trC 0x248145207144289286 z1008 (by decide +kernel)
lemma z1083:V 47883 6153 qa0 4:=trC 0x2483452073042c93c6303 z1008 (by decide +kernel)
lemma z1084:V 65520 23568 qa0 6:=trC 0x14a1cb18910c3423c33813041071c5 z1010 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1085:V 65535 23581 qa0 7:=ePV (Q:=23581) (M:=65535) (A:=qa0) (K:=7) (Tz:=23581) (Uz:=41954) (mQ:=qn31) (Gz:=qn2) (Iz:=8530082) (Lz:=[(61166,5),(1911,5),(47883,5),(65520,7)]) (by decide +kernel) (bc z1056 (bc z1082 (bc z1083 (bc z1084 Nz)))) (by decide +kernel)
lemma z1086:V 987135 330781 qa36 7:=trC 0x44e4d048f40d z1085 (by decide +kernel)
lemma z1087:V 1048335 363533 qa36 7:=trC 0x34624e44a30821040c00438728f48b20540d4c9 z1085 (by decide +kernel)
def tc1088:TreeB:=(.bZ 320 (.bZ 160 (.bZ 80 (.bZ 40 (.leaf (593931,3,[11,69633,524296,589824])) (.leaf (592139,4,[11,65793,67841,526344,589824]))) (.bZ 120 (.leaf (786510,3,[14,262212,786440,786504])) (.leaf (37008,3,[144,32896])))) (.bZ 240 (.bZ 200 (.leaf (2448,3,[272,2304])) (.leaf (592139,4,[11,2304,65793,526344,591880]))) (.bZ 280 (.leaf (1367,4,[7,80,273,1092,1297])) (.leaf (30583,6,[112,1792,4369,17476,28672]))))) (.bZ 480 (.bZ 400 (.bZ 360 (.leaf (975086,6,[224,57344,278596,557192,917504])) (.leaf (2459,4,[11,273,2184,2200,2304]))) (.bZ 440 (.leaf (65520,6,[3840,4368,17472,34944,62528])) (.leaf (839168,4,[3584,279552,312320,559104,786432])))) (.bZ 560 (.bZ 520 (.leaf (1044624,6,[69648,278528,278672,557184,983040])) (.leaf (1048320,7,[3840,61440,69888,279552,559104]))) (.bZ 600 (.leaf (630795,4,[11,106497,524298,557064,589824])) (.bZ 640 (.leaf (987120,7,[240,65808,263232,526464,983040])) (.leaf (1360,3,[272,1280])))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc1088:treeOK qn0 363549 tc1088=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1088:V qn0 363549 qa36 9:=ePX (Q:=363549) (M:=qn0) (A:=qa36) (K:=9) (Tz:=363549) (Uz:=685026) (mQ:=qn32) (Gz:=qn39) (Iz:=147439274314017) (Lz:=[(1048560,8),(1911,5),(3003,5),(974862,5),(65535,8),(1044735,8),(987135,8),(1048335,8)]) (speedPick (marker5 tc1088) oc1088) (by decide +kernel) (bc z1074 (bc z1075 (bc z1076 (bc z1077 (bc z1080 (bc z1081 (bc z1086 (bc z1087 Nz)))))))) (by decide +kernel)
lemma z1089:V 32472030 11034714 qa3 9:=trC 0x44e1c630a59208248f20758b5d30c340d2052c95510c14d05485cc6145c4 z1088 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1090:V 63 41 [3,12,48,21,42] 3:=ePV (Q:=41) (M:=63) (A:=[3,12,48,21,42]) (K:=3) (Tz:=41) (Uz:=22) (mQ:=511) (Gz:=0) (Iz:=0) (Lz:=[]) (by decide +kernel) Nz (by decide +kernel)
lemma z1091:V 365 289 qa85 3:=trC 0xc3185144206202 z1090 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1092:V 511 305 qa85 5:=ePV (Q:=305) (M:=511) (A:=qa85) (K:=5) (Tz:=305) (Uz:=206) (mQ:=qn0) (Gz:=32) (Iz:=33) (Lz:=[(365,4)]) (by decide +kernel) (bc z1091 Nz) (by decide +kernel)
lemma z1093:V 879424 548928 qa15 5:=trC 0x4884074c94c24012433452c4386 z1092 (by decide +kernel)
lemma z1094:V 24311 17490 qa15 6:=trC 0x1ca14b1c918c082003101104306307385308 z1010 (by decide +kernel)
lemma z1095:V 984030 524378 qa15 6:=trC 0x1c620724820544a48b4cc4090820c3404401 z1020 (by decide +kernel)
def tc1096:TreeB:=(.bZ 920 (.bZ 440 (.bZ 200 (.bZ 80 (.bZ 40 (.leaf (274446,3,[14,12290,262144,270344])) (.leaf (272398,3,[14,2050,10240,270344]))) (.bZ 120 (.leaf (275468,3,[1036,13312,262144,270344])) (.bZ 160 (.leaf (815616,3,[28672,270336,541184,786432])) (.leaf (579072,3,[21504,34304,541184,557056]))))) (.bZ 320 (.bZ 240 (.leaf (12558,3,[14,270,8456,12290])) (.bZ 280 (.leaf (272398,3,[14,10240,264194,270344])) (.leaf (590400,3,[576,524800])))) (.bZ 360 (.leaf (721622,4,[22,704,65602,525008])) (.bZ 400 (.leaf (815616,3,[28672,270848,541184,786432])) (.leaf (852956,6,[28,988,65600,262408,524816])))))) (.bZ 680 (.bZ 560 (.bZ 480 (.leaf (275465,3,[9,1025,13312,270344])) (.bZ 520 (.leaf (984030,6,[30,65602,262408,263112,524816])) (.leaf (272654,5,[256,270,2050,10240,270600])))) (.bZ 600 (.leaf (1014720,6,[960,67648,270592,541184,983040])) (.bZ 640 (.leaf (13580,3,[12,1292,8456,13312])) (.leaf (335886,3,[14,73730,270344,327694]))))) (.bZ 800 (.bZ 720 (.leaf (590422,4,[22,576,65602,524816,589824])) (.bZ 760 (.leaf (3168,3,[2112,3072])) (.leaf (308488,5,[256,13312,34056,270600])))) (.bZ 840 (.leaf (275468,3,[12,1036,13312,270344])) (.bZ 880 (.leaf (721622,5,[704,65602,524816,721600])) (.leaf (277519,6,[15,1025,2050,262144,270344]))))))) (.bZ 1360 (.bZ 1120 (.bZ 1000 (.bZ 960 (.leaf (335886,3,[14,73730,270344,335874])) (.leaf (335886,3,[14,65542,73730,270344]))) (.bZ 1040 (.leaf (22064,3,[1072,1584,16912,21504])) (.bZ 1080 (.leaf (13596,4,[28,272,1308,8456,13312])) (.leaf (655894,3,[22,534,524816,655362]))))) (.bZ 1240 (.bZ 1160 (.leaf (983070,4,[30,65538,262152,786456])) (.bZ 1200 (.leaf (980925,6,[29,29696,34721,270600,541200])) (.leaf (786972,3,[28,262664,524816,786432])))) (.bZ 1280 (.leaf (13593,4,[25,272,1297,8456,13312])) (.bZ 1320 (.leaf (1014720,6,[30720,67648,270592,541184,983040])) (.leaf (19008,3,[2112,18432])))))) (.bZ 1600 (.bZ 1480 (.bZ 1400 (.leaf (777952,5,[736,23552,67648,541184,754720])) (.bZ 1440 (.leaf (984030,6,[30,960,65602,263112,524816])) (.leaf (275465,3,[9,13312,263169,270344])))) (.bZ 1520 (.leaf (275468,3,[1036,13312,262156,270344])) (.bZ 1560 (.leaf (980925,6,[29696,34721,34749,270600,541200])) (.leaf (947100,4,[924,28672,270600,541200,917532]))))) (.bZ 1720 (.bZ 1640 (.leaf (832512,3,[13312,558080,794624,819200])) (.bZ 1680 (.leaf (12622,4,[14,320,8456,12354,12610])) (.leaf (22041,4,[25,520,1545,16912,21504])))) (.bZ 1760 (.leaf (3168,3,[96,2112])) (.bZ 1800 (.leaf (506895,6,[15360,33793,67586,270344,491520])) (.leaf (590406,4,[576,65602,524806,524864]))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc1096:treeOK qn0 549978 tc1096=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1096:V qn0 549978 qa15 9:=ePX (Q:=549978) (M:=qn0) (A:=qa15) (K:=9) (Tz:=549978) (Uz:=498597) (mQ:=qn34) (Gz:=qn2) (Iz:=9054371) (Lz:=[(879424,6),(15855,7),(24311,7),(984030,7)]) (speedPick (marker5 tc1096) oc1096) (by decide +kernel) (bc z1093 (bc z1067 (bc z1094 (bc z1095 Nz)))) (by decide +kernel)
lemma z1097:V qn0 549978 qa3 9:=trC 0x0 z1096 (by decide +kernel)
lemma z1098:V 33522687 12058714 qa3 9:=trC 0x1d215021325119410258d50b5ce60c54f z1096 (by decide +kernel)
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
namespace Layer1099
def packC (f: Entry → Nat) (l:List Entry):Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun x _ prev=>Nat.lor (f x) (Nat.shiftLeft prev 26)) l
def gword (rep mask p q r s t hi w:Nat):Nat:=
 stT (Nat.land mask (Nat.mul w rep)) fun v=>
 stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat=>
 stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                 (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun a=>
 Nat.add (Nat.xor rep (Nat.shiftRight (Nat.land hi flat) 25))
      (Nat.shiftRight (Nat.xor hi (Nat.land hi (Nat.lor (Nat.sub hi (Nat.xor v t)) (Nat.lor flat a)))) 20)
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
def packed5 (rep mask p q r s t lb:Nat) (k:Nat) (ws:List W):Nat:=
 Nat.land (Nat.shiftLeft rep 10) (Nat.sub
 (Nat.add lb (Nat.mul rep (Nat.sub (Nat.add 1024 (lenW ws)) k)))
 (sumgrade (gword rep mask p q r s t (Nat.shiftLeft rep 25)) ws))
def marker5 (t:TreeB):Nat → List W → Nat:=
 let a:=listB t
 let col:=fun (i:Nat)=>packC (fun b=>b.2.2.getD i 0) a
 stT (packC (fun _=>1) a) fun rep=>
 stT (packC Prod.fst a) fun m=>
 stT (col 0) fun p=>stT (col 1) fun q=>stT (col 2) fun r=>stT (col 3) fun s=>stT (col 4) fun t=>
 stT (packC (fun b=>b.2.1) a) fun k=>packed5 rep m p q r s t k
lemma joinTree {t u:TreeB} {a:Nat} (x:treeOK qn1 qn4 t=true) (y:treeOK qn1 qn4 u=true):
 treeOK qn1 qn4 (.bZ a t u)=true:=by rw [treeOK,x,y];rfl
def stg0:TreeB:=(.bZ 78 (.bZ 26 (.leaf (274446,3,[14,12290,262144,270344])) (.bZ 52 (.leaf (17847313,4,[17,21504,1049601,16793616,17825792])) (.leaf (13631756,3,[256,1048588,8388872,13631488])))) (.bZ 130 (.bZ 104 (.leaf (17847328,3,[21504,1049632,17842176,17842208])) (.leaf (7343200,4,[96,1049632,2099264,2100288,7340032]))) (.bZ 156 (.leaf (3168,3,[2112,3072])) (.leaf (19464192,3,[17301504,18874368])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg0:treeOK qn1 qn4 stg0=true:=by decide +kernel
def stg7:TreeB:=(.bZ 286 (.bZ 234 (.bZ 208 (.leaf (19008,3,[2112,18432])) (.leaf (18382848,3,[17301504,17825792]))) (.bZ 260 (.leaf (7343107,4,[3,3072,1049601,2099202,7340032])) (.leaf (18404352,4,[21504,37888,557056,1082368,18366464])))) (.bZ 338 (.bZ 312 (.leaf (3168,3,[96,2112])) (.leaf (10560,3,[2112,10240]))) (.bZ 364 (.leaf (17847316,4,[21504,1049620,16793616,17825792])) (.leaf (18382848,3,[557056,17301504])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg7:treeOK qn1 qn4 stg7=true:=by decide +kernel
def stg15:TreeB:=(.bZ 494 (.bZ 442 (.bZ 416 (.leaf (18404352,4,[21504,1606656,17317888,17825792])) (.leaf (308232,3,[13312,33800,270344,295944]))) (.bZ 468 (.leaf (25952256,3,[17301504,25165824])) (.leaf (7345184,3,[1049632,1049632,2102272,7340032])))) (.bZ 546 (.bZ 520 (.leaf (18892822,4,[22,18432,2099202,16793616,18874368])) (.leaf (19008,3,[16896,18432]))) (.bZ 572 (.leaf (3075,3,[2050,3072])) (.leaf (19464192,3,[2162688,18874368])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg15:treeOK qn1 qn4 stg15=true:=by decide +kernel
def stg23:TreeB:=(.bZ 702 (.bZ 650 (.bZ 624 (.leaf (10560,3,[320,8448])) (.leaf (7343200,4,[3072,1049632,1049696,2099264,7340032]))) (.bZ 676 (.leaf (17825809,3,[16777232,17825792])) (.leaf (10560,3,[8448,10240])))) (.bZ 754 (.bZ 728 (.leaf (19464192,3,[589824,2162688])) (.leaf (25166108,3,[28,8388872,16777500,25165840]))) (.bZ 780 (.leaf (18892822,4,[22,2099202,2115586,16793616,18874368])) (.leaf (18892800,3,[16793600,18874368])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg23:treeOK qn1 qn4 stg23=true:=by decide +kernel
def stg31:TreeB:=(.bZ 910 (.bZ 858 (.bZ 832 (.leaf (24871648,6,[1082080,2162752,17302016,24117248])) (.leaf (17847313,4,[17,21504,1049601,16793616,17842192]))) (.bZ 884 (.leaf (10560,3,[320,2112])) (.leaf (10570,4,[320,2114,10240])))) (.bZ 962 (.bZ 936 (.leaf (777952,6,[23552,67648,541184,754720])) (.leaf (25952256,3,[786432,8650752]))) (.bZ 988 (.leaf (25952256,3,[786432,17301504])) (.leaf (13631784,3,[1048616,1048872,8388872,13631488])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg31:treeOK qn1 qn4 stg31=true:=by decide +kernel
def stg39:TreeB:=(.bZ 1118 (.bZ 1066 (.bZ 1040 (.leaf (7343110,4,[3072,1049606,2099202,7340032])) (.leaf (10570,4,[320,8456,10240]))) (.bZ 1092 (.leaf (3148896,4,[96,3072,2099264])) (.leaf (25952256,3,[8650752,25165824])))) (.bZ 1170 (.bZ 1144 (.leaf (7343107,4,[3,1049601,2099202,2100226,7340032])) (.leaf (7576800,5,[224,1082400,2328640,2333760,7340032]))) (.bZ 1196 (.leaf (17847328,4,[32,5152,21504,1049632])) (.leaf (25980928,4,[28672,786432,8658944,17317888,25706496])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg39:treeOK qn1 qn4 stg39=true:=by decide +kernel
def stg47:TreeB:=(.bZ 1326 (.bZ 1274 (.bZ 1248 (.leaf (24140823,7,[23552,1049601,2099202,16793616,24117248])) (.leaf (7405571,3,[3,1048579,2162690,7340032]))) (.bZ 1300 (.leaf (25980928,4,[28672,9183232,17317888,25165824])) (.leaf (24894464,7,[23552,753664,1082368,2164736,17317888])))) (.bZ 1378 (.bZ 1352 (.leaf (25952280,4,[786432,17301520,25165824])) (.leaf (3168,3,[1056,3072]))) (.bZ 1404 (.leaf (24141536,7,[736,1049632,2099264,16794112,24117248])) (.leaf (14690624,4,[10240,2099264,8397120,14680064])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg47:treeOK qn1 qn4 stg47=true:=by decide +kernel
def stg55:TreeB:=(.bZ 1534 (.bZ 1482 (.bZ 1456 (.leaf (7377920,4,[32768,1082368,5275648,7340032])) (.leaf (25980928,4,[28672,786432,8658944,17317888,25165824]))) (.bZ 1508 (.leaf (22741600,6,[608,65600,1114208,17302016,22020096])) (.leaf (22016,3,[1536,16896])))) (.bZ 1586 (.bZ 1560 (.leaf (18892822,4,[22,18432,2099202,16793616,18890768])) (.leaf (14690624,4,[320,10240,2099264,8397056,14680064]))) (.bZ 1612 (.leaf (630464,6,[7168,67648,524800,558592,622592])) (.leaf (7405568,3,[1114112,2162688])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg55:treeOK qn1 qn4 stg55=true:=by decide +kernel
def stg63:TreeB:=(.bZ 1742 (.bZ 1690 (.bZ 1664 (.leaf (14690624,4,[320,2099264,2107456,8397056,14680064])) (.leaf (335886,3,[14,73730,270344,335874]))) (.bZ 1716 (.leaf (24894464,5,[1082368,2186240,2852864,17317888,24117248])) (.leaf (65550,3,[65538,65544])))) (.bZ 1794 (.bZ 1768 (.leaf (540,3,[520,528])) (.leaf (506895,6,[15360,67586,67599,270344,492545]))) (.bZ 1820 (.leaf (18382848,3,[1081344,17825792])) (.leaf (18876438,3,[4,22,2099202,18874384])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg63:treeOK qn1 qn4 stg63=true:=by decide +kernel
def stg71:TreeB:=(.bZ 1950 (.bZ 1898 (.bZ 1872 (.leaf (24871648,7,[736,2162752,17302016,18383392,24117248])) (.leaf (28141568,4,[26624,2951168,8658944,17317888,27262976]))) (.bZ 1924 (.leaf (19464214,4,[22,2162690,2686978,17301520,18874368])) (.leaf (275465,3,[9,1025,13312,270344])))) (.bZ 2002 (.bZ 1976 (.leaf (15855,7,[15,480,1057,2114,8456])) (.leaf (777952,7,[23552,67648,101472,541184,753664]))) (.bZ 2028 (.leaf (31359005,7,[29,950272,1081345,8650760,17301520])) (.leaf (17847300,4,[5124,21504,1049604])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg71:treeOK qn1 qn4 stg71=true:=by decide +kernel
def stg79:TreeB:=(.bZ 2158 (.bZ 2106 (.bZ 2080 (.leaf (777952,6,[23552,33824,541184,710304,753664])) (.leaf (30409661,6,[1049505,8388872,16777744,30408704]))) (.bZ 2132 (.leaf (22042240,6,[1050240,16794112,16799232,22020096])) (.leaf (14745600,3,[2162688,8454144])))) (.bZ 2210 (.bZ 2184 (.leaf (7569632,4,[224,1081376,5243040,7340032])) (.leaf (13631753,3,[9,1048577,8388872,13631488]))) (.bZ 2236 (.leaf (32441280,6,[2162752,8651712,17302016,31457280])) (.leaf (710304,4,[21504,33824,168960,688128])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg79:treeOK qn1 qn4 stg79=true:=by decide +kernel
def stg87:TreeB:=(.bZ 2366 (.bZ 2314 (.bZ 2288 (.leaf (7399,5,[7,1057,2114,7175])) (.leaf (15360,3,[3072,10240]))) (.bZ 2340 (.leaf (275721,4,[265,1025,13312,262153,270600])) (.leaf (24871648,6,[736,1081376,2162752,7569632,24117248])))) (.bZ 2418 (.bZ 2392 (.leaf (13926408,3,[294920,1081352,8650760,13631488])) (.leaf (3075,3,[1025,3072]))) (.bZ 2444 (.leaf (31359005,5,[29,9338888,9732105,17301520,30408704])) (.leaf (24141536,5,[23552,1049632,2099264,16794336,24134144])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg87:treeOK qn1 qn4 stg87=true:=by decide +kernel
def stg95:TreeB:=(.bZ 2574 (.bZ 2522 (.bZ 2496 (.leaf (13608,3,[296,1064,8456,13312])) (.leaf (30408704,3,[17825792,25165824]))) (.bZ 2548 (.leaf (30081856,6,[832,65600,8454464,17302016,29360128])) (.leaf (25166108,3,[28,8388872,25165840,25166096])))) (.bZ 2626 (.bZ 2600 (.leaf (22036,4,[512,16912,20992,21504])) (.leaf (1014720,6,[30720,67648,541184,991488]))) (.bZ 2652 (.leaf (24681472,6,[1082368,2099200,17301504,17308672,24117248])) (.leaf (677376,4,[512,20992,21504,541184])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg95:treeOK qn1 qn4 stg95=true:=by decide +kernel
def stg103:TreeB:=(.bZ 2782 (.bZ 2730 (.bZ 2704 (.leaf (1014720,7,[30720,67648,338240,541184,983040])) (.leaf (19030,5,[22,2114,2118,18432]))) (.bZ 2756 (.leaf (24140832,6,[23552,1049632,2099200,16793600,24119296])) (.leaf (867008,6,[14336,67648,524800,795136,851968])))) (.bZ 2834 (.bZ 2808 (.leaf (18892818,4,[18432,16793616,18874368])) (.leaf (30307200,6,[8659840,17318400,17330688,29360128]))) (.bZ 2860 (.leaf (17978368,4,[21504,1180672,1184768,17825792])) (.leaf (24894464,6,[1082368,2164736,2186240,17317888,24117248])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg103:treeOK qn1 qn4 stg103=true:=by decide +kernel
def stg111:TreeB:=(.bZ 2990 (.bZ 2938 (.bZ 2912 (.leaf (24871648,6,[736,1081376,17302016,22708896,24117248])) (.leaf (30306304,5,[28672,405504,917504,8658944]))) (.bZ 2964 (.leaf (18892800,3,[18432,16793600])) (.leaf (18892800,3,[2099200,18874368])))) (.bZ 3042 (.bZ 3016 (.leaf (13926664,4,[1081608,1343496,8651016,13631488])) (.leaf (19030,4,[22,2114,16912,16976,18432]))) (.bZ 3068 (.leaf (7343232,4,[3072,1049728,5244032,7340032])) (.leaf (31359005,6,[1998849,8650760,17301520,30408704])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg111:treeOK qn1 qn4 stg111=true:=by decide +kernel
def stg119:TreeB:=(.bZ 3198 (.bZ 3146 (.bZ 3120 (.leaf (275465,3,[9,13312,263169,270344])) (.leaf (9437992,3,[1048616,8388872,9437696]))) (.bZ 3172 (.leaf (15855,5,[15,2114,8680,9513,15360])) (.leaf (32309248,5,[19464192,25952256,31457280])))) (.bZ 3250 (.bZ 3224 (.leaf (22042272,4,[21504,16794112,20992000,22020096])) (.leaf (262158,3,[262146,262152]))) (.bZ 3276 (.leaf (31359933,7,[29,1082273,8651016,17302032,30408704])) (.leaf (24149,6,[1025,2112,2133,16912,23552])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ostg119:treeOK qn1 qn4 stg119=true:=by decide +kernel
def tc1099:TreeB:=(.bZ 1638 (.bZ 806 (.bZ 390 (.bZ 182 stg0 stg7) (.bZ 598 stg15 stg23)) (.bZ 1222 (.bZ 1014 stg31 stg39) (.bZ 1430 stg47 stg55))) (.bZ 2470 (.bZ 2054 (.bZ 1846 stg63 stg71) (.bZ 2262 stg79 stg87)) (.bZ 2886 (.bZ 2678 stg95 stg103) (.bZ 3094 stg111 stg119))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oc1099:treeOK qn1 qn4 tc1099=true:=(joinTree (a:=1638) (joinTree (a:=806) (joinTree (a:=390) (joinTree (a:=182) ostg0 ostg7) (joinTree (a:=598) ostg15 ostg23)) (joinTree (a:=1222) (joinTree (a:=1014) ostg31 ostg39) (joinTree (a:=1430) ostg47 ostg55))) (joinTree (a:=2470) (joinTree (a:=2054) (joinTree (a:=1846) ostg63 ostg71) (joinTree (a:=2262) ostg79 ostg87)) (joinTree (a:=2886) (joinTree (a:=2678) ostg95 ostg103) (joinTree (a:=3094) ostg111 ostg119))))
abbrev coreR:List St:=(((mkInpwA qn1 qn4 [(24141536,7),(31488960,7),(15855,7),(24894464,7),(31359005,7),(32538623,10),(33553439,10),(32472030,10),(qn0,10),(33522687,10)] qa3).sublists.filter (okRoot qn38 qn35 603911264369002788 11)).map (fun l=>⟨0,Nat.sub 603911264369002788 (sumC l),l⟩))
abbrev kidsR:=coreR.flatMap (kidsL qn1 qn38 qn35 10)
abbrev funR (i:Nat) (z:St):Bool:= !vetoF (speedB tc1099 (marker5 tc1099)) qn1 qn4 21470117 qn38 qn35 i z.ls z.pz z.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece0:((kidsR.drop 0).take 23).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece23:((kidsR.drop 23).take 1).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece24:((kidsR.drop 24).take 23).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece47:((kidsR.drop 47).take 14).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece61:((kidsR.drop 61).take 9).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece70:((kidsR.drop 70).take 12).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece82:((kidsR.drop 82).take 51).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma piece133:(kidsR.drop 133).all (funR 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wholer:coreR.all (funR 11)=true:=expandV (speedB tc1099 (marker5 tc1099)) qn1 qn4 21470117 qn38 qn35 8 coreR (by decide +kernel) (glueSlice (xs:=kidsR) (p:=funR 10) (d:=0) piece0 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=23) piece23 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=24) piece24 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=47) piece47 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=61) piece61 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=70) piece70 (glueSlice (xs:=kidsR) (p:=funR 10) (d:=82) piece82 piece133)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1099:V qn1 qn4 qa3 11:=ePX (Q:=qn4) (M:=qn1) (A:=qa3) (K:=11) (Tz:=qn4) (Uz:=21470117) (mQ:=qn38) (Gz:=qn35) (Iz:=603911264369002788) (Lz:=[(24141536,7),(31488960,7),(15855,7),(24894464,7),(31359005,7),(32538623,10),(33553439,10),(32472030,10),(qn0,10),(33522687,10)]) (speedPick (marker5 tc1099) oc1099) (by decide +kernel) (bc z1036 (bc z1037 (bc z1038 (bc z1039 (bc z1040 (bc z1069 (bc z1070 (bc z1089 (bc z1097 (bc z1098 Nz)))))))))) wholer
end Layer1099
open Layer1099 (z1099)
lemma z1100:V 4101352721131 12358779050 us4095 11:=trC 0xa129489039cda5761018648b7956d324954e8586519474cc7d675474a94584f8d9 z1099 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095:root 4095:=extension 4095 6 us4095 (fun w:Nat=>if w=63 then qn18 else if w=4032 then qn19 else if w=258048 then qn20 else if w=16515072 then qn21 else if w=qn11 then qn22 else if w=qn12 then qn23 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (coverC (L:=[(1306408258348,138042933288,8),(3464327333504,1110249047168,8),(1924895260672,275492372480,8),(1718174351371,1099513987082,8),(1787456129792,138053419008,8),(1443847389228,275481886760,8),(1306106267290,1099511628938,8),(2449205103209,147102629928,8),(3068765315072,285625810944,8),(3571214978941,3514960970792,11),(3708654178365,3652399988776,11),(3516689023691,1317481218186,9),(2725156924074,2622077534378,9),(2691870798539,492847497354,9),(1993256824855,893420634114,10),(1993256824855,1718054354946,10),(4319509966208,2751538988160,11),(3180428076160,551903364224,8),(3562490826101,2406859408416,10),(1306374703786,1237487452330,8),(4316237610176,3302301697152,11),(3258813626075,767727830154,11),(3007563697265,2268825125920,9),(3567943421626,2210297545898,10),(3147150864435,71949418530,10),(4101352721131,12358779050,11)]) (by decide +kernel) (bc z708 (bc z709 (bc z710 (bc z711 (bc z712 (bc z713 (bc z714 (bc z715 (bc z716 (bc z763 (bc z764 (bc z783 (bc z784 (bc z785 (bc z818 (bc z819 (bc z859 (bc z866 (bc z876 (bc z883 (bc z951 (bc z993 (bc z997 (bc z1025 (bc z1035 (bc z1100 Nz)))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all13:SubRefute gMF 14:=finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 Nz)))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_125411__k15_aux
namespace PEqualNP.Outside.V_meta_125411__k15_aux
namespace Wit
open PEqualNP.CircuitLowerBounds
def wit:Circuit:=⟨[⟨.or,[3,1]⟩,⟨.or,[2,1]⟩,⟨.or,[13,8]⟩,⟨.or,[11,14]⟩,⟨.or,[5,6]⟩,⟨.or,[0,15]⟩,⟨.or,[14,16]⟩,⟨.and,[18,17]⟩,⟨.or,[4,10]⟩,⟨.and,[12,7]⟩,⟨.or,[20,21]⟩,⟨.or,[19,22]⟩,⟨.and,[22,15]⟩,⟨.not,[23]⟩,⟨.or,[24,25]⟩],26⟩
lemma legal:PEqualNP.MetaComplexity.FanInTwo wit:=by
 simp[PEqualNP.MetaComplexity.FanInTwo,wit]
lemma earlier:PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit:=by decide
end Wit
section
open Wit in
lemma upper14:(∃ C:PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.FanInTwo C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size≤15 ∧
 PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 12425954474 (6 * i.val+j.val)) C):=by
 exact ⟨wit,legal,earlier,by decide,by decide +kernel⟩
end
end PEqualNP.Outside.V_meta_125411__k15_aux
theorem PEqualNP.Outside.V_meta_125411__k15:((∃ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C) ∧
(∀ C:PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j:Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C →
  15 ≤ C.size)):=by
  refine ⟨PEqualNP.Outside.V_meta_125411__k15_aux.upper14, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125411__k15_aux.lower PEqualNP.Outside.V_meta_125411__k15_aux.all13 C hf rb hr
