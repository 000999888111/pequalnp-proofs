import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
-- Projection checker adapted from DavidMacro,V_meta_125249__k14 (Apache-2.0).
namespace PEqualNP.Outside.V_meta_124005__k12_aux
theorem engine_credit_DavidMacro_V_meta_124617__k14_Apache2: True:= trivial

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α: Type} [DecidableEq α] (bop: α → α → Finset α) (uop: α → Finset α) (goal: α)

def build: ℕ → Finset α → Prop
  | 0,av=> goal ∈ av
  | k + 1,av=> build k av ∨
      (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ ∃ z ∈ bop a b,build k (insert z av)) ∨
      (∃ a ∈ av,∃ z ∈ uop a,build k (insert z av))

def Qq24: ℕ → Finset α → Finset α → Prop
  | 0,av0,av=> av ⊆ av0
  | u + 1,av0,av=> Qq24 u av0 av ∨
      (∃ a ∈ av0,∃ b ∈ av0,a ≠ b ∧ ∃ z ∈ bop a b,Qq24 u (insert z av0) av) ∨
      (∃ a ∈ av0,∃ z ∈ uop a,Qq24 u (insert z av0) av)

def stepOk (A: Finset α) (z: α): Prop:=
  (∃ a b,a ≠ b ∧ A = {a,b} ∧ z ∈ bop a b) ∨ (∃ a,A = {a} ∧ z ∈ uop a)

def Qq31 (s: Finset α) (z: α) (s': Finset α): Prop:=
  ∃ A rest: Finset α,stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def Qq12: List α → Finset α → Prop
  | [],s=> s = {goal}
  | z :: zs,s=> ∃ s',Qq31 bop uop s z s' ∧ Qq12 zs s'

variable {bop uop goal}

theorem build_mono {k n: ℕ} {av: Finset α} (h: build bop uop goal k av) (hle: k ≤ n) :
    build bop uop goal n av:= by
  induction hle with
  | refl=> exact h
  | step _ ih=> exact Or.inl ih

theorem Qq26 {k: ℕ} {av1 av2: Finset α} (h: build bop uop goal k av1) (hsub: av1 ⊆ av2) :
    build bop uop goal k av2:= by
  induction k generalizing av1 av2 with
  | zero=> exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u: ℕ} {av0 av1 av2: Finset α}
    (h: Qq24 bop uop u av0 av1) (hsub: av2 ⊆ av1): Qq24 bop uop u av0 av2:= by
  induction u generalizing av0 with
  | zero=> exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)

theorem reachAv_build {u m: ℕ} {av0 av: Finset α}
    (hr: Qq24 bop uop u av0 av) (hb: build bop uop goal m av) :
    build bop uop goal (u + m) av0:= by
  induction u generalizing av0 with
  | zero=> simpa using Qq26 hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)

theorem reachAv_snoc_noop {u: ℕ} {av0 av: Finset α} (h: Qq24 bop uop u av0 av) :
    Qq24 bop uop (u + 1) av0 av:= Or.inl h

theorem reachAv_snoc_bop {u: ℕ} {av0 av: Finset α} (h: Qq24 bop uop u av0 av)
    {a b z: α} (ha: a ∈ av) (hb: b ∈ av) (hab: a ≠ b) (hz: z ∈ bop a b) :
    Qq24 bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)

theorem reachAv_snoc_uop {u: ℕ} {av0 av: Finset α} (h: Qq24 bop uop u av0 av)
    {a z: α} (ha: a ∈ av) (hz: z ∈ uop a) :
    Qq24 bop uop (u + 1) av0 (insert z av):= by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)

theorem liveStep_reachAv {u: ℕ} {av0 s s': Finset α} {z: α}
    (hr: Qq24 bop uop u av0 s) (hs: Qq31 bop uop s z s') :
    Qq24 bop uop (u + 1) av0 s':= by
  rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
  have hsub: rest ⊆ s:= hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    have hb: b ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha: a ∈ s:= hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k: ℕ} {av: Finset α} (h: build bop uop goal k av) :
    ∃ zs: List α,zs.length ≤ k ∧ ∃ s ⊆ av,Qq12 bop uop goal zs s:= by
  induction k generalizing av with
  | zero=> exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · obtain ⟨zs,hlen,s,hs,htr⟩:= ih skip
      exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
    · obtain ⟨zs,hlen,t,ht,htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
      · have hzmem: z ∈ t:= by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout: z ∉ av:= fun hh=> sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:= t.erase z
        have hrest: rest ⊆ av:= by
          intro u hu; have hu':= Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s: Finset α:= ({a,b}: Finset α) ∪ rest
        have hs: s ⊆ av:= Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm=> hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
    · obtain ⟨zs,hlen,t,ht,htr⟩:= ih tail
      by_cases sub: t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
      · have hzmem: z ∈ t:= by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout: z ∉ av:= fun hh=> sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest:= t.erase z
        have hrest: rest ⊆ av:= by
          intro u hu; have hu':= Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s: Finset α:= {a} ∪ rest
        have hs: s ⊆ av:= Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm=> hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs: List α} {s: Finset α} (h: Qq12 bop uop goal zs s) :
    build bop uop goal zs.length s:= by
  induction zs generalizing s with
  | nil=> change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
    have hb:= ih htl
    have hsub: insert z rest ⊆ insert z s:= Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
        b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,Qq26 hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,Qq26 hb hsub⟩)

theorem liveTrace_card {zs: List α} {s: Finset α} (h: Qq12 bop uop goal zs s) :
    s.card ≤ zs.length + 1:= by
  induction zs generalizing s with
  | nil=> change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm=> hout (Finset.mem_union_right _ hm)
    have ht:= ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton,List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    (huop: ∀ a,∀ z ∈ uop a,D z → D a)
    {zs: List α} {s: Finset α} (h: Qq12 bop uop goal zs s): ∃ w ∈ s,D w:= by
  induction zs generalizing s with
  | nil=> change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
    obtain ⟨w,hw,hD⟩:= ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
    · exact ⟨w,Finset.mem_union_right _ hw,hD⟩

theorem liveTrace_tight (D: α → Prop) (hd: D goal)
    (hbop: ∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    {zs: List α} {s: Finset α} (h: Qq12 bop uop goal zs s) (hc: s.card = zs.length + 1) :
    ∃ w ∈ s,D w:= by
  induction zs generalizing s with
  | nil=> change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm=> hout (Finset.mem_union_right _ hm)
    have ht:= liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu:= Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
    · have h1:= Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard': (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w,hw,hD⟩:= ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
    · simp only [Finset.card_singleton,List.length_cons] at hu hc; omega

end Live

section Por

variable (bop: ℕ → ℕ → Finset ℕ) (uop: ℕ → Finset ℕ) (goal: ℕ)

def liveStepPor (ls: ℕ) (s: Finset ℕ) (z: ℕ) (s': Finset ℕ): Prop:=
  ∃ A rest: Finset ℕ,stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor: ℕ → List ℕ → Finset ℕ → Prop
  | _,[],s=> s = {goal}
  | ls,z :: zs,s=> ∃ s',liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem Qq22 {ls: ℕ} {zs: List ℕ} {s: Finset ℕ} (h: livePor bop uop goal ls zs s) :
    Qq12 bop uop goal zs s:= by
  induction zs generalizing ls s with
  | nil=> exact h
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
    exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩

lemma swap_or_shorten {s0 s1 s2: Finset ℕ} {z1 z2: ℕ}
    (h1: Qq31 bop uop s0 z1 s1) (h2: Qq31 bop uop s1 z2 s2)
    (hnot: ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0,Qq31 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm,Qq31 bop uop s0 z2 sm ∧ Qq31 bop uop sm z1 s2):= by
  rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
  rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
  have hne: z1 ≠ z2:= fun he=> hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond: ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2):= fun hc =>
    hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
  have hz1_nA2: z1 ∉ A2:= fun hm=> hcond (Or.inr (Or.inl hm))
  have hlt: z2 < z1:= by
    have hle: z2 ≤ z1:= Nat.le_of_not_lt (fun h=> hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2: z1 ∈ r2:= by
    have hm: z1 ∈ A2 ∪ r2:= hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q:= r2.erase z1
  have hz1_nQ: z1 ∉ Q:= Finset.notMem_erase z1 r2
  have hr2_eq: r2 = insert z1 Q:= (Finset.insert_erase hz1_r2).symm
  have hz1_nr1: z1 ∉ r1:= fun hm=> hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq: r1 = A2 ∪ Q:= by
    ext x
    have hmem: x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q):= by
      have: insert z1 r1 = A2 ∪ insert z1 Q:= by rw [← hs1,hs1',← hr2_eq]
      rw [this,Finset.union_insert]
    by_cases hx: x = z1
    · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
    · simpa [Finset.mem_insert,hx] using hmem
  by_cases hz2_0: z2 ∈ s0
  · left
    have hz2_nr1: z2 ∉ r1:= fun hm=> hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1: z2 ∈ A1:= (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
    · rw [hs0,hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union,Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2,hr2_eq,Finset.insert_comm]
  · right
    refine ⟨hlt,insert z2 (A1 ∪ Q),
      ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
      ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
    · rw [hs0,hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2,hr2_eq,Finset.insert_comm]

def listLex: List ℕ → List ℕ → Prop
  | [],[]=> False
  | a :: xs,b :: ys=> a < b ∨ (a = b ∧ listLex xs ys)
  | _,_=> False

lemma listLex_irrefl: ∀ xs,¬ listLex xs xs
  | []=> id
  | _ :: xs=> fun h=> by rcases h with hlt | ⟨_,htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx: List ℕ) {xs ys: List ℕ} (h: listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys):= by
  induction pfx with
  | nil=> exact h
  | cons a pfx ih=> exact Or.inr ⟨rfl,ih⟩

lemma exists_lex_min: ∀ (t: ℕ) (P: List ℕ → Prop),
    (∃ xs,xs.length = t ∧ P xs) →
    ∃ xs,xs.length = t ∧ P xs ∧ ∀ ys,ys.length = t → P ys → ¬ listLex ys xs:= by
  intro t; induction t with
  | zero =>
    intro P ⟨xs,hlen,hP⟩
    have hx: xs = []:= List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[],rfl,hP,fun ys hly _=> by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd: ∃ a: ℕ,∃ tl: List ℕ,tl.length = t ∧ P (a :: tl):= by
      rcases hex with ⟨xs,hlen,hP⟩
      cases xs with
      | nil=> simp at hlen
      | cons a tl=> exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
    let a0:= Nat.find hex_hd
    have ha0: ∃ tl: List ℕ,tl.length = t ∧ P (a0 :: tl):= Nat.find_spec hex_hd
    obtain ⟨tl0,htl_len,htl_P,htl_min⟩:= ih (fun tl=> P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=> ?_⟩
    cases ys with
    | nil=> simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl,hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def Qq19 (bop: ℕ → ℕ → Finset ℕ) (uop: ℕ → Finset ℕ): List ℕ → Finset ℕ → Finset ℕ → Prop
  | [],s0,s=> s = s0
  | z :: zs,s0,s=> ∃ sm,Qq31 bop uop s0 z sm ∧ Qq19 bop uop zs sm s

lemma traceReach_append {p q: List ℕ} {s0 s1 s2: Finset ℕ}
    (h1: Qq19 bop uop p s0 s1) (h2: Qq19 bop uop q s1 s2) :
    Qq19 bop uop (p ++ q) s0 s2:= by
  induction p generalizing s0 with
  | nil=> subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩

lemma traceReach_snoc {p: List ℕ} {s0 s1 s2: Finset ℕ} {z: ℕ}
    (h1: Qq19 bop uop p s0 s1) (h2: Qq31 bop uop s1 z s2) :
    Qq19 bop uop (p ++ [z]) s0 s2:=
  traceReach_append h1 ⟨s2,h2,rfl⟩

lemma traceReach_to_liveTrace {p q: List ℕ} {s0 s1: Finset ℕ}
    (h1: Qq19 bop uop p s0 s1) (h2: Qq12 bop uop goal q s1) :
    Qq12 bop uop goal (p ++ q) s0:= by
  induction p generalizing s0 with
  | nil=> subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩

lemma traceReach_reachAv {p: List ℕ} {av0 s0 s: Finset ℕ}
    (hsub: s0 ⊆ av0) (h: Qq19 bop uop p s0 s) :
    Qq24 bop uop p.length av0 s:= by
  have h0: Qq24 bop uop 0 av0 s0:= hsub
  have go: ∀ (p: List ℕ) (u: ℕ) (s1 s2: Finset ℕ),
      Qq24 bop uop u av0 s1 → Qq19 bop uop p s1 s2 → Qq24 bop uop (u + p.length) av0 s2:= by
    intro p; induction p with
    | nil=> intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm,hst,htr⟩
      have hr':= liveStep_reachAv hr hst
      have res:= ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t: ℕ} {av0 s0: Finset ℕ} {full_zs: List ℕ} (hs0: s0 ⊆ av0)
    (hmin_len: ∀ zs,zs.length < t → ∀ s ⊆ av0,¬ Qq12 bop uop goal zs s)
    (hmin_lex: ∀ ys,ys.length = t → (∃ s' ⊆ av0,Qq12 bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx: List ℕ) (pfx: List ℕ) (s: Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      Qq19 bop uop pfx s0 s →
      Qq12 bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:= by
  intro sfx; induction sfx with
  | nil=> intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next,hst2,htr_tl⟩
    have hpor2: liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:= by
      cases hpeq: pfx.reverse with
      | nil =>
        have hp: pfx = []:= List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
        exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
      | cons z1 prev_rev =>
        have hp: pfx = prev_rev.reverse ++ [z1]:= by
          have:= congrArg List.reverse hpeq; simpa using this
        have hlast: pfx.getLastD 0 = z1:= by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit: ∃ s_prev,Qq19 bop uop prev_rev.reverse s0 s_prev ∧ Qq31 bop uop s_prev z1 s:= by
          rw [hp] at hreach
          have go: ∀ L s_cur,Qq19 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev,Qq19 bop uop L s_cur s_prev ∧ Qq31 bop uop s_prev z1 s:= by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold Qq19 at hr
              rcases hr with ⟨sm,hs1,hsm⟩
              unfold Qq19 at hsm; subst hsm
              exact ⟨s_cur,rfl,hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm,Qq31 bop uop s_cur u sm ∧ Qq19 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm,hsu,htr_u⟩
              obtain ⟨s_prev,htr_p,hst1⟩:= ihp sm htr_u
              exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev,hr_prev,hst1⟩:= hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
        · have hr_av: Qq24 bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short: Qq12 bop uop goal (z1 :: sfx) s':= ⟨s_next,hst_short,htr_tl⟩
          have hb_tl: build bop uop goal (1 + sfx.length) s':= by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all: build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:= compress_trace hb_all
          have hlt_t: zs'.length < t:= by
            rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:= prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys: Qq12 bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
          have hlen_ys: ys.length = t:= by
            rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
          have hlex: listLex ys full_zs:= by
            have heq: full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):= by rw [← heq_full,hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
    have hreach': Qq19 bop uop (pfx ++ [z2]) s0 s_next:= traceReach_snoc hreach hst2
    have heq': (pfx ++ [z2]) ++ sfx = full_zs:= by simpa [List.append_assoc] using heq_full
    have hlast': (pfx ++ [z2]).getLastD 0 = z2:= by simp
    have htl_por:= ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next,hpor2,htl_por⟩

theorem exists_min_por {k: ℕ} {av0: Finset ℕ} (h: build bop uop goal k av0) :
    ∃ zs: List ℕ,zs.length ≤ k ∧ ∃ s ⊆ av0,livePor bop uop goal 0 zs s:= by
  classical
  obtain ⟨zs0,hle0,s0,hs0,htr0⟩:= compress_trace h
  have hex: ∃ t: ℕ,∃ zs: List ℕ,zs.length = t ∧ ∃ s ⊆ av0,Qq12 bop uop goal zs s:=
    ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
  let t:= Nat.find hex
  have ht_le: t ≤ k:= le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
  have ht_spec: ∃ zs: List ℕ,zs.length = t ∧ ∃ s ⊆ av0,Qq12 bop uop goal zs s:= Nat.find_spec hex
  have hmin_len: ∀ zs,zs.length < t → ∀ s ⊆ av0,¬ Qq12 bop uop goal zs s:= by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
  obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩:=
    exists_lex_min t (fun xs=> ∃ s ⊆ av0,Qq12 bop uop goal xs s) ht_spec
  refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
  have hpor:= suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem Qq7 {β: Type} (L: List β) (f: β → Bool) (c: ℕ)
    (h1: (L.take c).all f = true) (h2: (L.drop c).all f = true): L.all f = true:= by
  rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl

theorem Qq1 {β: Type} (L: List β) (f: β → Bool) (s c: ℕ)
    (h1: ((L.drop s).take c).all f = true) (h2: (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true:= by
  have h2': ((L.drop s).drop c).all f = true:= by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl

theorem all_map_eq {α β: Type} (L: List α) (g: α → β) (f: β → Bool)
    (h: (L.map g).all f = true): L.all (fun x=> f (g x)) = true:= by
  simpa [List.all_map] using h

theorem Qq6 {α: Type} {P: α → Prop}: ∀ x ∈ ([]: List α),P x:= fun _ h=> nomatch h

theorem Qq2 {α: Type} {P: α → Prop} {a: α} {l: List α} (ha: P a) (hl: ∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x:= fun _ h=> (List.mem_cons.mp h).elim (fun e=> e ▸ ha) (hl _)

theorem singleton_list_map {α: Type} {f: α → ℕ} {goal: ℕ} {ws: List α}
    (hn: (ws.map f).Nodup) (hs: (ws.map f).toFinset = {goal}) :
    ∃ a,ws = [a] ∧ f a = goal:= by
  have hc:= List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil=> simp at hc
  | cons w ws =>
    cases ws with
    | nil=> exact ⟨w,rfl,by simpa using hs⟩
    | cons=> simp at hc

lemma split_two {α: Type} {a b: α} {ws: List α} (ha: a ∈ ws) (hb: b ∈ ws) (hab: a ≠ b) :
    ∃ l0 l1 post,ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))):= by
  induction ws with
  | nil=> simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1,post,rfl⟩:= List.append_of_mem hb'
        exact ⟨[],l1,post,Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1,post,rfl⟩:= List.append_of_mem ha'
        exact ⟨[],l1,post,Or.inr rfl⟩
      · obtain ⟨l0,l1,post,h | h⟩:= ih ha' hb'
        · exact ⟨x :: l0,l1,post,Or.inl (by simp [h])⟩
        · exact ⟨x :: l0,l1,post,Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b: ℕ): Nat.land a b = a &&& b:= rfl
lemma lor_eq (a b: ℕ): Nat.lor a b = a ||| b:= rfl
lemma xor_eq (a b: ℕ): Nat.xor a b = a ^^^ b:= rfl

theorem brec {α: Type} (f t: α) (c: Bool) :
    (Bool.rec (motive:= fun _=> α) f t c) = if c = true then t else f:= by
  cases c <;> rfl

def Qq8 (x l: ℕ): ℕ:= (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l: ℕ): Qq8 x l = (x / 64 ^ l) % 64:= by
  unfold Qq8
  have h63: (63: ℕ) = 2 ^ 6 - 1:= by decide
  have h64: (64: ℕ) ^ l = 2 ^ (6 * l):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this,← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]

lemma Qq29 (x: ℕ): Qq8 x 0 = x % 64:= by rw [laneVal_eq]; simp

lemma Qq28 (x l: ℕ): Qq8 x (l + 1) = Qq8 (x / 64) l:= by
  rw [laneVal_eq,laneVal_eq,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]

lemma laneVal_lt64 (x l: ℕ): Qq8 x l < 64:= by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l: ℕ} (hx: x < 64 ^ L) (hl: L ≤ l): Qq8 x l = 0:= by
  rw [laneVal_eq]
  have hle: 64 ^ L ≤ 64 ^ l:= Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l: ℕ): Qq8 (x &&& y) l = Qq8 x l &&& Qq8 y l:= by
  unfold Qq8
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l: ℕ): Qq8 (x ||| y) l = Qq8 x l ||| Qq8 y l:= by
  unfold Qq8
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63: ℕ).testBit r <;> rfl

lemma laneVal_add_packed: ∀ (L x y: ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,Qq8 x l + Qq8 y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L,Qq8 (x + y) l = Qq8 x l + Qq8 y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl=> by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0: x % 64 + y % 64 < 64:= by simpa [Qq29] using hsum 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L,Qq8 (x / 64) l + Qq8 (y / 64) l < 64:= fun l hl=> by
      simpa [Qq28] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hdiv: (x + y) / 64 = x / 64 + y / 64:= by omega
    have hmod: (x + y) % 64 = x % 64 + y % 64:= by omega
    refine ⟨?_,fun l hl=> ?_⟩
    · have: 64 ^ (L + 1) = 64 * 64 ^ L:= by rw [Nat.pow_succ,Nat.mul_comm]
      omega
    · cases l with
      | zero=> rw [Qq29,Qq29,Qq29,hmod]
      | succ l=> rw [Qq28,Qq28,Qq28,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma Qq20: ∀ (L x y: ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,Qq8 y l ≤ Qq8 x l) →
    x - y < 64 ^ L ∧ ∀ l < L,Qq8 (x - y) l = Qq8 x l - Qq8 y l:= by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0: x = 0:= by simp at hx; omega
    have hy0: y = 0:= by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl=> by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy': y / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0: y % 64 ≤ x % 64:= by simpa [Qq29] using hle 0 (Nat.zero_lt_succ L)
    have htail: ∀ l < L,Qq8 (y / 64) l ≤ Qq8 (x / 64) l:= fun l hl=> by
      simpa [Qq28] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩:= ih (x / 64) (y / 64) hx' hy' htail
    have hge_div: y / 64 ≤ x / 64:= by
      by_contra hlt
      have hgt: x / 64 < y / 64:= Nat.lt_of_not_le hlt
      have: ∀ (k a b: ℕ),a < 64 ^ k → b < 64 ^ k → (∀ l < k,Qq8 b l ≤ Qq8 a l) → b ≤ a:= by
        intro k; induction k with
        | zero=> intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha': a / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
          have hb': b / 64 < 64 ^ k:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
          have hhd: b % 64 ≤ a % 64:= by simpa [Qq29] using h 0 (Nat.zero_lt_succ k)
          have htl:= ihk (a / 64) (b / 64) ha' hb' (fun l hl=> by simpa [Qq28] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv: (x - y) / 64 = x / 64 - y / 64:= by omega
    have hmod: (x - y) % 64 = x % 64 - y % 64:= by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=> ?_⟩
    cases l with
    | zero=> rw [Qq29,Qq29,Qq29,hmod]
    | succ l=> rw [Qq28,Qq28,Qq28,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def Qq10: ℕ → ℕ
  | 0=> 0
  | L + 1=> 32 + 64 * Qq10 L

def Qq13 (K: ℕ): List (ℕ × ℕ) → ℕ
  | []=> 0
  | (_,lb) :: rest=> (32 + K - lb) + 64 * Qq13 K rest

lemma packedGuard_lt (L: ℕ): Qq10 L < 64 ^ L:= by
  induction L with
  | zero=> decide
  | succ L ih =>
    unfold Qq10; rw [Nat.pow_succ,Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l: ℕ) (hl: l < L): Qq8 (Qq10 L) l = 32:= by
  induction L generalizing l with
  | zero=> omega
  | succ L ih =>
    unfold Qq10
    cases l with
    | zero=> rw [Qq29]; omega
    | succ l =>
      rw [Qq28]
      have hdiv: (32 + 64 * Qq10 L) / 64 = Qq10 L:= by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff: ∀ (L x: ℕ),x < 64 ^ L →
    (x &&& Qq10 L = Qq10 L ↔ ∀ l < L,32 ≤ Qq8 x l):= by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0: x = 0:= by simp at hx; omega
    subst hx0; simp [Qq10]
  | succ L ih =>
    intro x hx
    have hx': x / 64 < 64 ^ L:= Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hsplit: ∀ a b: ℕ,(a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64):= by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
          by_cases hr: r < 6
          · simp only [hr,decide_true,Bool.true_and]; rw [← Nat.testBit_land,h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64: (64: ℕ) = 2 ^ 6:= by decide
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
      · rintro ⟨hlo,hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr: r < 6
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have h1:= congrArg (fun n=> n.testBit r) hlo
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
          simp only [hr,decide_true,Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64: (64: ℕ) = 2 ^ 6:= by decide
          have hr': r = (r - 6) + 6:= by omega
          have h1:= congrArg (fun n=> n.testBit (r - 6)) hhi
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
          rw [hr',Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold Qq10
    have hm: (32 + 64 * Qq10 L) % 64 = 32:= by omega
    have hd: (32 + 64 * Qq10 L) / 64 = Qq10 L:= by omega
    rw [hm,hd,ih (x / 64) hx']
    have hbit32: ∀ v < 64,(v &&& 32 = 32 ↔ 32 ≤ v):= by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0,htl⟩ l hl
      cases l with
      | zero=> rw [Qq29]; exact h0
      | succ l=> rw [Qq28]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [Qq29] using h 0 (Nat.zero_lt_succ L),
        fun l hl=> by simpa [Qq28] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K: ℕ) (lanes: List (ℕ × ℕ))
    (hK: K ≤ 30) (hLb: ∀ p ∈ lanes,1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    Qq13 K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length,Qq8 (Qq13 K lanes) l = 32 + K - (lanes.getD l (0,0)).2:= by
  induction lanes with
  | nil=> exact ⟨by simp [Qq13],fun l hl=> by simp at hl⟩
  | cons p rest ih =>
    have hp:= hLb p (by simp)
    obtain ⟨hlt,hl_eq⟩:= ih (fun q hq=> hLb q (List.mem_cons_of_mem _ hq))
    have hval: 32 + K - p.2 < 64:= by omega
    unfold Qq13
    refine ⟨?_,fun l hl=> ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; omega
    · cases l with
      | zero=> rw [Qq29]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [Qq28]
        have hdiv: ((32 + K - p.2) + 64 * Qq13 K rest) / 64 = Qq13 K rest:= by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L: ℕ} (hx: x < 64 ^ L): x &&& y < 64 ^ L:=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v: ℕ} (hu: u ≤ 1) (hv: v ≤ 1): (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1):= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y: ℕ} (hx: x ≤ 1) (hy: y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1):= by
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb: ℕ} (h1: aa ≤ 1) (h2: ab ≤ 1) (h3: ba ≤ 1) (h4: bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)):= by
  rcases (by omega: aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega: ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega: ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega: bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y: ℕ} (h1: u ≤ 1) (h2: v ≤ 1) (h3: x ≤ 1) (h4: y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1:= by
  rcases (by omega: u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega: v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega: x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega: y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L: ℕ} (hx: x < 64 ^ L) (hy: y < 64 ^ L): x ||| y < 64 ^ L:= by
  have h64: (64: ℕ) ^ L = 2 ^ (6 * L):= by
    have: (64: ℕ) = 2 ^ 6:= by decide
    rw [this,← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b: ℕ): Finset ℕ:= ({a &&& b,a ||| b}: Finset ℕ).filter (fun z=> z ≠ 0 ∧ z ≠ M)
def uopM (M a: ℕ): Finset ℕ:= ({M ^^^ a}: Finset ℕ).filter (fun z=> z ≠ 0 ∧ z ≠ M)
def Qq27 (M: ℕ) (av: Finset ℕ) (x: ℕ): Prop:= x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b: ℕ): bopM M a b = bopM M b a:= by
  simp [bopM,Nat.and_comm,Nat.or_comm,Finset.pair_comm]

lemma Qq30 (M a b: ℕ): (a &&& b) &&& M = (a &&& M) &&& (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma Qq33 (M a b: ℕ): (a ||| b) &&& M = (a &&& M) ||| (b &&& M):= by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M': ℕ} (hsub: M' &&& M = M') (a: ℕ): (M ^^^ a) &&& M' = M' ^^^ (a &&& M'):= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n=> n.testBit r) hsub
  simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x: ℕ} (h: x &&& M = x): x &&& M = x:= h
lemma lor_M_of_sub {M x: ℕ} (h: x &&& M = x): x ||| M = M:= by
  apply Nat.eq_of_testBit_eq; intro r
  have hm:= congrArg (fun n=> n.testBit r) h
  simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M': ℕ} (av: Finset ℕ) {a b z: ℕ}
    (ha: Qq27 M' av (a &&& M')) (hb: Qq27 M' av (b &&& M'))
    (hz: z ∈ bopM M a b) :
    Qq27 M' av (z &&& M') ∨
    (∃ a' ∈ av,∃ b' ∈ av,a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b'):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  by_cases h0: z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1: z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [Qq30] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1,Nat.and_comm,Qq30]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1,Nat.and_assoc,Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he,Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
      · rw [Qq33] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0,Nat.zero_or]; exact hb
        · rw [ha1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0,Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he: a &&& M' = b &&& M'
            · left; rw [he,Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩

lemma restrict_step_uop {M M': ℕ} (hsub: M' &&& M = M') (av: Finset ℕ) {a z: ℕ}
    (ha: Qq27 M' av (a &&& M')) (hz: z ∈ uopM M a) :
    Qq27 M' av (z &&& M') ∨ (∃ a' ∈ av,(z &&& M') ∈ uopM M' a'):= by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0: M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1: M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩

def Qq17 (M' w: ℕ): Bool:= decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma Qq37 (M' w: ℕ): Qq17 M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M'):= by
  unfold Qq17; simp

theorem liveTrace_proj_submat {M M' target: ℕ} (hsub: M' &&& M = M')
    (ht0: target &&& M' ≠ 0) (ht1: target &&& M' ≠ M') :
    ∀ (zs: List ℕ) (s: Finset ℕ) (av: Finset ℕ),
      Qq12 (bopM M) (uopM M) target zs s →
      (∀ w ∈ s,Qq27 M' av (w &&& M')) →
      ∃ m,m + (s.filter (fun w=> Qq17 M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av:= by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf: Qq17 M' target = false:= by
      cases h: Qq17 M' target
      · rfl
      · rcases (Qq37 M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc: ({target}: Finset ℕ).filter (fun w=> Qq17 M' w = true) = ∅:= by
      ext x; simp only [Finset.mem_filter,Finset.mem_singleton,Finset.notMem_empty,iff_false,not_and]
      rintro rfl; simp [hnf]
    refine ⟨0,by simp [hfc],?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm=> hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest: ∀ w ∈ rest,Qq27 M' av (w &&& M'):= fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem: b ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hb_inv:= hinv b hb_mem
      have hcard_s: (s.filter (fun w=> Qq17 M' w = true)).card ≤
          (rest.filter (fun w=> Qq17 M' w = true)).card +
          (if Qq17 M' a = true then 1 else 0) + (if Qq17 M' b = true then 1 else 0):= by
        rw [hs,Finset.filter_union]
        have hu:= Finset.card_union_le (({a,b}: Finset ℕ).filter (fun w=> Qq17 M' w = true))
          (rest.filter (fun w=> Qq17 M' w = true))
        have hpair: (({a,b}: Finset ℕ).filter (fun w=> Qq17 M' w = true)).card ≤
            (if Qq17 M' a = true then 1 else 0) + (if Qq17 M' b = true then 1 else 0):= by
          rw [Finset.filter_insert,Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s': ((insert z rest).filter (fun w=> Qq17 M' w = true)).card =
          (rest.filter (fun w=> Qq17 M' w = true)).card + (if Qq17 M' z = true then 1 else 0):= by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm=> hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat: Qq17 M' a = true → Qq17 M' b = true → Qq17 M' z = true:= by
        intro hfa hfb
        rw [Qq37] at hfa hfb ⊢
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [Qq30]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
        · rw [Qq33]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
      by_cases htriv: Qq17 M' a = true ∨ Qq17 M' b = true ∨ Qq17 M' z = true
      · have hz_in: Qq27 M' av (z &&& M'):= by
          rcases htriv with hfa | hfb | hfz
          · rcases (Qq37 M' a).mp hfa with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [Qq30,h0]; left; simp
              · rw [Qq33,h0,Nat.zero_or]; exact hb_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [Qq30,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hb_inv
              · rw [Qq33,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (Qq37 M' b).mp hfb with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [Qq30,h0]; left; simp
              · rw [Qq33,h0,Nat.or_zero]; exact ha_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [Qq30,h1,Nat.and_assoc,Nat.and_self]; exact ha_inv
              · rw [Qq33,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (Qq37 M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest,Qq27 M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he=> he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
        refine ⟨m',?_,hb'⟩
        simp only [List.length_cons]
        cases hfa: Qq17 M' a <;> cases hfb: Qq17 M' b
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz:= hboth_flat hfa hfb
          simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa,hfb,hfz⟩:= htriv
        have hfa': Qq17 M' a = false:= Bool.eq_false_iff.mpr hfa
        have hfb': Qq17 M' b = false:= Bool.eq_false_iff.mpr hfb
        have hfz': Qq17 M' z = false:= Bool.eq_false_iff.mpr hfz
        simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
        · have hinv': ∀ w ∈ insert z rest,Qq27 M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he=> he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hbm'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hbm'⟩
        · have hinv': ∀ w ∈ insert z rest,Qq27 M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hbm'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a',ha',b',hb',hab',z &&& M',hz',hbm'⟩)⟩
    · have ha_mem: a ∈ s:= hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv:= hinv a ha_mem
      have hzeq: z = M ^^^ a:= (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq: Qq17 M' z = Qq17 M' a:= by
        rw [hzeq,Bool.eq_iff_iff,Qq37,Qq37,restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have:= congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have:= congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s: (s.filter (fun w=> Qq17 M' w = true)).card ≤
          (rest.filter (fun w=> Qq17 M' w = true)).card + (if Qq17 M' a = true then 1 else 0):= by
        rw [hs,Finset.filter_union,Finset.filter_singleton]
        have hu:= Finset.card_union_le (if Qq17 M' a = true then {a} else ∅)
          (rest.filter (fun w=> Qq17 M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
      have hcard_s': ((insert z rest).filter (fun w=> Qq17 M' w = true)).card =
          (rest.filter (fun w=> Qq17 M' w = true)).card + (if Qq17 M' a = true then 1 else 0):= by
        rw [Finset.filter_insert,hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm=> hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa: Qq17 M' a = true
      · have hz_in: Qq27 M' av (z &&& M'):= by
          rcases (Qq37 M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv': ∀ w ∈ insert z rest,Qq27 M' av (w &&& M'):= fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he=> he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
        · have hinv': ∀ w ∈ insert z rest,Qq27 M' av (w &&& M'):= fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he=> he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hb'⟩:= ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
        · have hinv': ∀ w ∈ insert z rest,Qq27 M' (insert (z &&& M') av) (w &&& M'):= by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hb'⟩:= ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a',ha',z &&& M',hz',hb'⟩)⟩

end MaskOps

section Encoding

def enc: List Bool → ℕ
  | []=> 0
  | b :: l=> b.toNat + 2 * enc l

theorem testBit_enc (l: List Bool) (i: ℕ): (enc l).testBit i = l.getD i false:= by
  induction l generalizing i with
  | nil=> simp [enc]
  | cons b l ih =>
    cases i with
    | zero=> simp only [enc,Nat.testBit_zero,List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs: List (ℕ × ℕ)) (w: ℕ): ℕ:= enc (pairs.map fun pq=> w.testBit pq.1)
def hiOf (pairs: List (ℕ × ℕ)) (w: ℕ): ℕ:= enc (pairs.map fun pq=> w.testBit pq.2)

lemma getD_map_bool {α: Type} (l: List α) (f: α → Bool) (r: ℕ) :
    (l.map f).getD r false = if h: r < l.length then f l[r] else false:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h: r < l.length
  · simp [h]
  · simp [h]

lemma Qq34 (pairs: List (ℕ × ℕ)) (w r: ℕ) :
    (loOf pairs w).testBit r = if h: r < pairs.length then w.testBit pairs[r].1 else false:= by
  rw [loOf,testBit_enc,getD_map_bool]

lemma Qq36 (pairs: List (ℕ × ℕ)) (w r: ℕ) :
    (hiOf pairs w).testBit r = if h: r < pairs.length then w.testBit pairs[r].2 else false:= by
  rw [hiOf,testBit_enc,getD_map_bool]

lemma loOf_and (pairs: List (ℕ × ℕ)) (a b: ℕ): loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,Qq34,Qq34,Qq34]
  split_ifs <;> simp

lemma loOf_or (pairs: List (ℕ × ℕ)) (a b: ℕ): loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,Qq34,Qq34,Qq34]
  split_ifs <;> simp

lemma hiOf_and (pairs: List (ℕ × ℕ)) (a b: ℕ): hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,Qq36,Qq36,Qq36]
  split_ifs <;> simp

lemma hiOf_or (pairs: List (ℕ × ℕ)) (a b: ℕ): hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b:= by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,Qq36,Qq36,Qq36]
  split_ifs <;> simp

lemma loOf_xor {M: ℕ} {pairs: List (ℕ × ℕ)} (hM: ∀ pq ∈ pairs,M.testBit pq.1 = true) (a: ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Qq34,Qq34]
  by_cases hr: r < pairs.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M: ℕ} {pairs: List (ℕ × ℕ)} (hM: ∀ pq ∈ pairs,M.testBit pq.2 = true) (a: ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Qq36,Qq36]
  by_cases hr: r < pairs.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target: ℕ) (cells: List ℕ): List (ℕ × ℕ):=
  (cells.filter fun b=> M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b=> M.testBit b && !target.testBit b).map fun q=> (p,q)

lemma valid_mkPairs (M target: ℕ) (cells: List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:= by
  intro pq hpq
  simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
  exact ⟨hMp,htp,hMq,htq⟩

end Encoding

abbrev W:= ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w: W): ℕ:= w.1
abbrev W.lo (w: W): ℕ:= w.2.1
abbrev W.hi (w: W): ℕ:= w.2.2.1
abbrev W.s0 (w: W): ℕ:= w.2.2.2.1
abbrev W.s1 (w: W): ℕ:= w.2.2.2.2.1
abbrev W.a (w: W): ℕ:= w.2.2.2.2.2.1
abbrev W.b (w: W): ℕ:= w.2.2.2.2.2.2.1
abbrev W.c (w: W): ℕ:= w.2.2.2.2.2.2.2

abbrev St:= ℕ × ℕ × List W
abbrev St.ls (w: St): ℕ:= w.1
abbrev St.pz (w: St): ℕ:= w.2.1
abbrev St.ws (w: St): List W:= w.2.2

section FastEval

def st (n: ℕ) (f: ℕ → Bool): Bool:=
  Nat.rec (motive:= fun _=> Bool) (f 0) (fun m _=> f (Nat.succ m)) n

def stT {α: Type} (n: ℕ) (f: ℕ → α): α:=
  Nat.rec (motive:= fun _=> α) (f 0) (fun m _=> f (Nat.succ m)) n

theorem st_eq (n: ℕ) (f: ℕ → Bool): st n f = f n:= by cases n <;> rfl
theorem stT_eq {α: Type} (n: ℕ) (f: ℕ → α): stT n f = f n:= by cases n <;> rfl

def orB (x y: Bool): Bool:= Bool.rec (motive:= fun _=> Bool) y true x
theorem orB_eq (x y: Bool): orB x y = (x || y):= by cases x <;> rfl

def porOk (ls a b s: ℕ): Bool:=
  Bool.rec (motive:= fun _=> Bool)
    (Bool.rec (motive:= fun _=> Bool)
      (Bool.rec (motive:= fun _=> Bool)
        (Bool.rec (motive:= fun _=> Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s: ℕ): Bool:=
  Bool.rec (motive:= fun _=> Bool)
    (Bool.rec (motive:= fun _=> Bool)
      (Bool.rec (motive:= fun _=> Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s): porOk ls a b s = true:= by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble: Nat.ble s ls = false:= by
      cases hb: Nat.ble s ls
      · rfl
      · have:= Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s: ℕ) (h: ls = 0 ∨ ls = a ∨ ls < s): porOk1 ls a s = true:= by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble: Nat.ble s ls = false:= by
      cases hb: Nat.ble s ls
      · rfl
      · have:= Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d: Bool) (w: W): ℕ:= Bool.rec (motive:= fun _=> ℕ) w.s0 w.s1 d

def ncuts (d: Bool) (ws: List W): ℕ:=
  List.rec (motive:= fun _=> ℕ) 0 (fun w _ ih=> Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d: Bool): ncuts d [] = 0:= rfl
theorem ncuts_cons (d: Bool) (w: W) (ws: List W): ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws:= rfl

theorem ncuts_append (d: Bool) (l1 l2: List W): ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2:= by
  induction l1 with
  | nil=> simp [ncuts_nil]
  | cons x xs ih=> simp [ncuts_cons,ih,Nat.or_assoc]

theorem testBit_ncuts (d: Bool) (ws: List W) (r: ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w=> (wsep d w).testBit r):= by
  induction ws with
  | nil=> simp [ncuts_nil]
  | cons w ws ih=> simp [ncuts_cons,ih]

def disjPairGo (m60: ℕ) (ws: List W): ℕ → ℕ → Bool:=
  List.rec (motive:= fun _=> ℕ → ℕ → Bool)
    (fun r0 sA=> Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive:= fun _=> Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive:= fun _=> Bool)
               (Bool.rec (motive:= fun _=> Bool)
                 (orB
                   (Bool.rec (motive:= fun _=> Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive:= fun _=> Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive:= fun _=> Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive:= fun _=> Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60: ℕ) (ws: List W): Bool:=
  Bool.rec (motive:= fun _=> Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z: ℕ) (ws: List W): Bool:=
  List.rec (motive:= fun _=> Bool) false
    (fun x _ ih=> Bool.rec (motive:= fun _=> Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z: ℕ) (ws: List W): memW z ws = (ws.map W.tt).contains z:= by
  induction ws with
  | nil=> rfl
  | cons x xs ih =>
    change Bool.rec (motive:= fun _=> Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec,ih,List.map_cons,List.contains_cons]
    have hq: Nat.beq z x.tt = (z == x.tt):= rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z: ℕ) (ws: List W): Bool:=
  Bool.rec (motive:= fun _=> Bool)
    (Bool.rec (motive:= fun _=> Bool)
      (Bool.rec (motive:= fun _=> Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z: ℕ} {ws: List W} (h0: z ≠ 0) (h1: z ≠ cell) (hm: z ∉ ws.map W.tt) :
    isFreshW cell z ws = true:= by
  unfold isFreshW; simp only [brec,memW_eq]
  have b0: Nat.beq z 0 = false:= by
    cases h: Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1: Nat.beq z cell = false:= by
    cases h: Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm: (ws.map W.tt).contains z = false:= by
    cases h: (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]

def revK (xs acc: List W) (k: List W → Bool): Bool:=
  List.rec (motive:= fun _=> List W → Bool) (fun acc=> k acc)
    (fun x _ ih acc=> ih (x :: acc)) xs acc

theorem revK_eq (xs: List W): ∀ acc k,revK xs acc k = k (xs.reverse ++ acc):= by
  induction xs with
  | nil=> intro _ _; rfl
  | cons x xs ih=> intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target: ℕ) (ws: List W): Bool:=
  List.rec (motive:= fun _=> Bool) false
    (fun a t _=> List.rec (motive:= fun _=> Bool) (Nat.beq a.tt target) (fun _ _ _=> false) t) ws

theorem isGoalW_eq (target: ℕ) (ws: List W): isGoalW target ws = (ws.map W.tt == [target]):= by
  cases ws with
  | nil=> rfl
  | cons a t =>
    cases t with
    | nil=> simp [isGoalW]; rfl
    | cons _ _=> simp [isGoalW]

def reach1W (target ngoal: ℕ) (ws: List W): Bool:=
  List.rec (motive:= fun _=> Bool) false
    (fun a t _=> List.rec (motive:= fun _=> Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _=> List.rec (motive:= fun _=> Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _=> false) t2)
      t)
    ws

def reach2W (cell target ngoal: ℕ) (ws: List W): Bool:=
  List.rec (motive:= fun _=> Bool) false
    (fun a t _=> List.rec (motive:= fun _=> Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _=> List.rec (motive:= fun _=> Bool)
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
        (fun c t3 _=> List.rec (motive:= fun _=> Bool)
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
          (fun _ _ _=> false) t3)
        t2)
      t)
    ws

def lenW (ws: List W): ℕ:=
  List.rec (motive:= fun _=> ℕ) 0 (fun _ _ ih=> Nat.succ ih) ws

theorem lenW_eq (ws: List W): lenW ws = ws.length:= by
  induction ws with
  | nil=> rfl
  | cons _ _ ih=> change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → List W → Bool) (ls z: ℕ) (c: List W): Bool:=
  Bool.rec (motive:= fun _=> Bool)
    (Bool.rec (motive:= fun _=> Bool) (next ls z c) (Bool.rec (motive:= fun _=> Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive:= fun _=> Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard: ℕ) (d: Bool) (maxNext sz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (a b: W) (sa sb pmCut: ℕ) (pre mid post: List W) (isOr: Bool) (tt x y zc pz0: ℕ): Bool:=
  (st (Bool.rec (motive:= fun _=> ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive:= fun _=> ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive:= fun _=> ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m=> revK pre m fun r =>
      orB
        (Bool.rec (motive:= fun _=> Bool) false
          (Bool.rec (motive:= fun _=> Bool) false
            (callChk m60 false (Bool.rec (motive:= fun _=> Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive:= fun _=> Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:= fun _=> Bool) false
              (Bool.rec (motive:= fun _=> Bool) false
                (callChk m60 (Bool.rec (motive:= fun _=> Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive:= fun _=> Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive:= fun _=> Bool) false
              (Bool.rec (motive:= fun _=> Bool) false
                (callChk m60 (Bool.rec (motive:= fun _=> Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:= fun _=> Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive:= fun _=> Bool) false
              (callChk m60 (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard: ℕ) (d: Bool) (maxNext sz pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (a b: W) (sa sb pmCut: ℕ) (pre mid post: List W) (isOr: Bool) (tt: ℕ): Bool:=
  st (Bool.rec (motive:= fun _=> ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive:= fun _=> ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive:= fun _=> Bool) false
      (Bool.rec (motive:= fun _=> Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (a b: W) (sa sb pmCut: ℕ) (pre mid post: List W) (isOr: Bool): Bool:=
  st (Bool.rec (motive:= fun _=> ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive:= fun _=> Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (a: W) (sa: ℕ) (pre: List W) (rem mid: List W) (pmCut: ℕ): Bool:=
  List.rec (motive:= fun _=> List W → ℕ → Bool) (fun _ _=> false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive:= fun _=> Bool)
          (Bool.rec (motive:= fun _=> Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (rem pre: List W) (preCut: ℕ): Bool:=
  List.rec (motive:= fun _=> List W → ℕ → Bool) (fun _ _=> false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive:= fun _=> Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard: ℕ) (d: Bool) (maxNext sz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (a: W) (preCut: ℕ) (pre post: List W) (tt pz0: ℕ): Bool:=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive:= fun _=> ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive:= fun _=> Bool) false
          (Bool.rec (motive:= fun _=> Bool) false
            (callChk m60 (Bool.rec (motive:= fun _=> Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive:= fun _=> Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive:= fun _=> Bool) false
              (callChk m60 (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive:= fun _=> Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard: ℕ) (d: Bool) (maxNext sz pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (a: W) (preCut: ℕ) (pre post: List W) (tt: ℕ): Bool:=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive:= fun _=> Bool) false
      (Bool.rec (motive:= fun _=> Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (a: W) (preCut: ℕ) (pre post: List W): Bool:=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive:= fun _=> Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool) (ws: List W)
    (rem pre: List W) (preCut: ℕ): Bool:=
  List.rec (motive:= fun _=> List W → ℕ → Bool) (fun _ _=> false)
    (fun a post ih pre preCut =>
      Bool.rec (motive:= fun _=> Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard: ℕ) (nk: ℕ) (next: ℕ → ℕ → List W → Bool) (ls pz: ℕ) (ws: List W): Bool:=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive:= fun _=> Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive:= fun _=> Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard: ℕ): ℕ → ℕ → ℕ → List W → Bool:=
  Nat.rec (motive:= fun _=> ℕ → ℕ → List W → Bool)
    (fun _ _ ws=> isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive:= fun _=> ℕ → ℕ → List W → Bool)
        (fun _ _ ws=> reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive:= fun _=> ℕ → ℕ → List W → Bool)
            (fun _ _ ws=> reach2W cell target ngoal ws)
            (fun k2 _=> stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post: List W): List W:= pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60: ℕ) (chkT chkS: Bool) (ls pz: ℕ) (c: List W): List St:=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls,pz,c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls,pz,c⟩] else [])
  else [⟨ls,pz,c⟩]

theorem callChk_eq (m60: ℕ) (chkT chkS: Bool) (next: ℕ → ℕ → List W → Bool) (ls pz: ℕ) (c: List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s=> next s.ls s.pz s.ws):= by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: List W)
    (a b: W) (sa sb pmCut: ℕ) (r post: List W) (isOr: Bool): List St:=
  let tt:= if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x:= if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y:= if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc:= Nat.lor x y
  let pz0:= Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:= if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi:= if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1:= Nat.xor zlo zhi
  let zs0:= Nat.land zlo zs1
  let nw: W:= ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
  let baseZ:= Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb:= Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab:= Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: List W) (a: W) (sa: ℕ) (pre: List W) :
    List W → List W → ℕ → List St
  | [],_,_=> []
  | b :: post,mid,pmCut =>
    let sb:= wsep d b
    let r:= rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: List W): List W → List W → ℕ → List St
  | [],_,_=> []
  | a :: rest,pre,preCut =>
    let sa:= wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: List W) (a: W) (preCut: ℕ) (r post: List W): List St:=
  let tt:= Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0:= Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo:= Nat.xor m60 a.lo
  let zhi:= Nat.xor m60 a.hi
  let zs0:= Nat.land a.hi a.s1
  let nw: W:= ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
  let baseZ:= Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza:= Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (ws: List W): List W → List W → ℕ → List St
  | [],_,_=> []
  | a :: post,pre,preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard: ℕ) (nk: ℕ) (st0: St): List St:=
  let sz:= lenW st0.ws
  let maxNext:= Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α: Type} (c: Bool) (l: List α) (f: α → Bool) :
    (if c = true then l else []).any f = (c && l.any f):= by
  cases c <;> simp

theorem bOne_eq (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (ws: List W) (a b: W) (sa sb pmCut: ℕ) (pre mid post: List W) (isOr: Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s=> next s.ls s.pz s.ws):= by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd: ∀ (b1: Bool) (c: Bool),(if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,Bool.or_assoc,
            if_bool_any,hd,Bool.and_assoc]

theorem bInner_eq (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (ws: List W) (a: W) (sa: ℕ) (pre: List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s=> next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil=> intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive:= fun _=> Bool)
        (Bool.rec (motive:= fun _=> Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
    simp only [kidsBInner,List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s=> next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s=> next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (ws: List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=> next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil=> intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive:= fun _=> Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq,brec,ih,bInner_eq]
    simp only [kidsBOuter,List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s=> next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (ws: List W) (a: W) (preCut: ℕ) (pre post: List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s=> next s.ls s.pz s.ws):= by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd: ∀ (b1: Bool) (c: Bool),(if b1 = true then c else false) = (b1 && c):= by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte,Bool.not_true,Bool.false_eq_true,List.any_append,if_bool_any,hd,Bool.and_assoc]

theorem uAux_eq (cell m60 guard: ℕ) (d: Bool) (maxNext sz ls pz: ℕ) (next: ℕ → ℕ → List W → Bool)
    (ws: List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s=> next s.ls s.pz s.ws):= by
  intro rem; induction rem with
  | nil=> intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive:= fun _=> Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec,ih,uOne_eq]
    simp only [kidsU,List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s=> next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard: ℕ) (nk: ℕ) (next: ℕ → ℕ → List W → Bool) (st0: St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s=> next s.ls s.pz s.ws)):= by
  unfold stepF kidsL
  simp only [st_eq,orB_eq,brec,bOuter_eq,uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem Qq23 (cell target ngoal m60 guard k: ℕ) (L: List St)
    (h1: L.all (fun s=> !isGoalW target s.ws) = true)
    (h2: (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s: St)=> !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s: St)=> !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true:= by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng: isGoalW target s.ws = false:= by simpa using List.all_eq_true.mp h1 s hs
  rw [hng,Bool.false_or,Bool.not_eq_true']
  cases h: (kidsL cell m60 guard (k + 2) s).any (fun c=> noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c,hc,hnc⟩:= List.any_eq_true.mp h
    have hm: c ∈ L.flatMap (kidsL cell m60 guard (k + 2)):= List.mem_flatMap.mpr ⟨s,hs,hc⟩
    have:= List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws: List W): ℕ:=
  List.rec (motive:= fun _=> ℕ) 0 (fun x _ ih=> Nat.add x.c ih) ws

def okRoot (m60 guard binit k: ℕ) (l: List W): Bool:=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L: ℕ) (P: ℕ → Prop): Prop:=
  x < 64 ^ L ∧ ∀ l < L,Qq8 x l ≤ 1 ∧ (Qq8 x l = 1 → P l)

def WWF (M: ℕ) (pairs: List (ℕ × ℕ)) (lanes: List (ℕ × ℕ)) (w: W): Prop:=
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l=> w.tt &&& (lanes.getD l (0,0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l=> w.tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.tt &&& M = w.tt:= h.1
lemma WWF.hlo {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.lo = loOf pairs w.tt:= h.2.1
lemma WWF.hhi {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.hi = hiOf pairs w.tt:= h.2.2.1
lemma WWF.hs1 {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.s1 = w.lo ^^^ w.hi:= h.2.2.2.1
lemma WWF.hs0 {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.s0 = w.lo &&& w.s1:= h.2.2.2.2.1
lemma WWF.ha {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): bitLane w.a lanes.length (fun l=> w.tt &&& (lanes.getD l (0,0)).1 = 0):= h.2.2.2.2.2.1
lemma WWF.hb {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): bitLane w.b lanes.length (fun l=> w.tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1):= h.2.2.2.2.2.2.1
lemma WWF.hc {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {w: W} (h: WWF M pairs lanes w): w.c = w.a ||| w.b:= h.2.2.2.2.2.2.2

lemma WWF_c_bitLane {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {w: W}
    (hw: WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l=> Qq17 (lanes.getD l (0,0)).1 w.tt = true):= by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1,fun l hl=> ?_⟩
  rw [hw.hc,laneVal_lor]
  have ⟨ha1,haP⟩:= hw.ha.2 l hl
  have ⟨hb1,hbP⟩:= hw.hb.2 l hl
  obtain ⟨h1,h2⟩:= bit01_or ha1 hb1
  refine ⟨h1,fun he=> (Qq37 _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {w: W}
    (hw: WWF M pairs lanes w) (r: ℕ) :
    w.s0.testBit r = if h: r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false:= by
  rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,Qq34,Qq36]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {w: W}
    (hw: WWF M pairs lanes w) (r: ℕ) :
    (w.hi &&& w.s1).testBit r = if h: r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false:= by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,Qq34,Qq36]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {w: W}
    (hw: WWF M pairs lanes w) (r: ℕ) :
    w.s1.testBit r = if h: r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:= by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,Qq34,Qq36]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {a b: W}
    (ha: WWF M pairs lanes a) (hb: WWF M pairs lanes b) :
    let tt:= a.tt &&& b.tt
    let lo:= a.lo &&& b.lo
    let hi:= a.hi &&& b.hi
    let s1:= lo ^^^ hi
    let s0:= lo &&& s1
    let xa:= a.a ||| b.a
    let xb:= a.b &&& b.b
    WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:= by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [Qq30,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_and]
  · rw [ha.hhi,hb.hhi,hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1,fun l hl=> ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩:= ha.ha.2 l hl; have ⟨v1,vP⟩:= hb.ha.2 l hl
    obtain ⟨h1,h2⟩:= bit01_or u1 v1
    refine ⟨h1,fun he=> ?_⟩
    dsimp only; rw [Qq30]
    rcases h2 he with h | h
    · rw [uP h,Nat.zero_and]
    · rw [vP h,Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1,fun l hl=> ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩:= ha.hb.2 l hl; have ⟨v1,vP⟩:= hb.hb.2 l hl
    obtain ⟨h1,h2⟩:= bit01_and u1 v1
    refine ⟨h1,fun he=> ?_⟩
    dsimp only; rw [Qq30,uP (h2 he).1,vP (h2 he).2,Nat.and_self]

lemma WWF_or {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {a b: W}
    (ha: WWF M pairs lanes a) (hb: WWF M pairs lanes b) :
    let tt:= a.tt ||| b.tt
    let lo:= a.lo ||| b.lo
    let hi:= a.hi ||| b.hi
    let s1:= lo ^^^ hi
    let s0:= lo &&& s1
    let xa:= a.a &&& b.a
    let xb:= a.b ||| b.b
    WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩:= by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [Qq33,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_or]
  · rw [ha.hhi,hb.hhi,hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1,fun l hl=> ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩:= ha.ha.2 l hl; have ⟨v1,vP⟩:= hb.ha.2 l hl
    obtain ⟨h1,h2⟩:= bit01_and u1 v1
    refine ⟨h1,fun he=> ?_⟩
    dsimp only; rw [Qq33,uP (h2 he).1,vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1,fun l hl=> ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩:= ha.hb.2 l hl; have ⟨v1,vP⟩:= hb.hb.2 l hl
    obtain ⟨h1,h2⟩:= bit01_or u1 v1
    refine ⟨h1,fun he=> ?_⟩
    dsimp only; rw [Qq33]
    rcases h2 he with h | h
    · rw [uP h,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
    · rw [vP h,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]

lemma WWF_not {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {a: W}
    (hM_p: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub: ∀ p ∈ lanes,p.1 &&& M = p.1)
    (ha: WWF M pairs lanes a) :
    let m60:= 2 ^ pairs.length - 1
    let lo:= m60 ^^^ a.lo
    let hi:= m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt,lo,hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩:= by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub:= congrArg (fun n=> n.testBit r) ha.sub
    simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo,loOf_xor (fun pq h=> (hM_p pq h).1)]
  · rw [ha.hhi,hiOf_xor (fun pq h=> (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1,ha.hlo,ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Qq34,Qq36]
    by_cases hr: r < pairs.length
    · simp only [hr,↓reduceDIte,decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1,fun l hl=> ?_⟩
    obtain ⟨h1,hP⟩:= ha.hb.2 l hl
    refine ⟨h1,fun he=> ?_⟩
    have hmem: lanes.getD l (0,0) ∈ lanes:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_self]
  · refine ⟨ha.ha.1,fun l hl=> ?_⟩
    obtain ⟨h1,hP⟩:= ha.ha.2 l hl
    refine ⟨h1,fun he=> ?_⟩
    have hmem: lanes.getD l (0,0) ∈ lanes:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_zero]
  · rw [ha.hc,Nat.or_comm]

lemma flat_binary_closed {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {a b: W}
    (ha: WWF M pairs lanes a) (hb: WWF M pairs lanes b) (isOr: Bool) :
    ∀ l < lanes.length,
      let za:= if isOr then a.a &&& b.a else a.a ||| b.a
      let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
      let zc:= za ||| zb
      Qq8 (a.c &&& b.c) l ≤ Qq8 zc l:= by
  intro l hl
  have h1:= (ha.ha.2 l hl).1; have h2:= (ha.hb.2 l hl).1
  have h3:= (hb.ha.2 l hl).1; have h4:= (hb.hb.2 l hl).1
  rw [ha.hc,hb.hc]
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q:= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q: ℕ) (hp: M.testBit p = true) (hq: M.testBit q = true)
    (a z: ℕ) (hz: z ∈ uopM M a) (hd: z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q:= by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  revert hd; simp only [Nat.testBit_xor,hp,hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z: ℕ) (hz: z ∈ bopM M a b)
    (hd: z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true):= by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs: List ℕ} {ws: List W} (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    (h: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < pairs.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: target.testBit pairs[r].1 ≠ target.testBit pairs[r].2:= by simp [hpr.2.1,hpr.2.2.2]
    obtain ⟨t,ht,hd⟩:= liveTrace_separates (fun w=> w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hd]
  · simp only [hr,decide_false]
    cases h1: ws.any (fun w=> (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k: ℕ} {zs: List ℕ} {ws: List W} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    (h: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1:= by
  have hcard_le:= liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
  have hzeq: zs.length = k:= by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < pairs.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr:= hp _ (List.getElem_mem hr)
    have hgd: target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false:= ⟨hpr.2.1,hpr.2.2.2⟩
    obtain ⟨t,ht,hd⟩:= liveTrace_tight (fun w=> w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr,hd.1,hd.2]
  · simp only [hr,decide_false]
    cases h1: ws.any (fun w=> (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target: ℕ} {pairs: List (ℕ × ℕ)}
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs: List ℕ) (s: Finset ℕ),Qq12 (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S: Finset ℕ,R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr: r < pairs.length),
        (∃ w ∈ R,w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S,w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true):= by
  intro zs; induction zs with
  | nil=> intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr: z ∉ rest:= fun hm=> hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard:= liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs': s = insert a (insert b rest):= by rw [hs]; ext x; simp
      by_cases hreuse: a ∈ rest ∨ b ∈ rest
      · have hrc: rest.card ≥ zs.length:= by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
            have:= Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have:= Finset.card_insert_le a rest; omega
        have ht_eq: (insert z rest).card = zs.length + 1:= by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=> ?_⟩
        have hpr:= hp _ (List.getElem_mem hr)
        obtain ⟨w,hw,hd⟩:= liveTrace_tight (fun w=> w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
          · exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
        · exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
      · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:= hreuse
        have hsc: s.card = rest.card + 2:= by
          rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
        have ht_eq: (insert z rest).card = zs.length:= by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R',S',hR',hS',hdisj,hcov⟩:= ih (insert z rest) htl ht_eq
        have hsubR: R'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS: S'.erase z ⊆ rest:= fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR: z ∈ R'
        · have hzS: z ∉ S':= Finset.disjoint_left.mp hdisj hzR
          have hSrest: S' ⊆ rest:= fun u hu=> (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=> hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)),S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu=> hs' ▸ by simp [hu]),?_,fun r hr=> ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            · by_cases hwz: w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a,by simp,h1⟩
                · exact Or.inl ⟨b,by simp,h2⟩
              · exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
            · exact Or.inr ⟨w,hw,hwA⟩
        · by_cases hzS: z ∈ S'
          · have hRrest: R' ⊆ rest:= fun u hu=> (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=> hzR (he ▸ hu))
            refine ⟨R',insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu=> hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr=> ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
              · exact Or.inl ⟨w,hw,hw0⟩
              · by_cases hwz: w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a,by simp,h1⟩
                  · exact Or.inr ⟨b,by simp,h2⟩
                · exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
          · have hRrest: R' ⊆ rest:= fun u hu=> (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=> hzR (he ▸ hu))
            have hSrest: S' ⊆ rest:= fun u hu=> (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=> hzS (he ▸ hu))
            exact ⟨R',S',hRrest.trans (fun u hu=> hs' ▸ by simp [hu]),hSrest.trans (fun u hu=> hs' ▸ by simp [hu]),hdisj,hcov⟩
    · have hs': s = insert a rest:= by rw [hs]; ext x; simp
      have ha_nr: a ∉ rest:= by
        intro hm; rw [hs',Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc: s.card = rest.card + 1:= by rw [hs',Finset.card_insert_of_notMem ha_nr]
      have ht_eq: (insert z rest).card = zs.length + 1:= by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq: z = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest,{a},fun u hu=> hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=> ?_⟩
      have hpr:= hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩:= liveTrace_tight (fun w=> w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a,Finset.mem_singleton_self _,?_⟩
        rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
        cases ha1: a.testBit pairs[r].1 <;> cases ha2: a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w,hw',hd⟩

lemma suf_eq_m60 {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (rest: List W) (hwf: ∀ w ∈ rest,WWF M pairs lanes w)
    (R S: Finset ℕ) (r0 sA: ℕ)
    (hR: R ⊆ (rest.map W.tt).toFinset) (hS: S ⊆ (rest.map W.tt).toFinset)
    (hcov: ∀ r (hr: r < pairs.length),r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi: ∀ r,pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true:= by
  rw [Nat.beq_eq,lor_eq,lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,Nat.testBit_lor,testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr: r < pairs.length
  · simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
  · simp only [hr,decide_false]
    have ⟨h1,h2⟩:= hhi r (Nat.le_of_not_lt hr)
    have h3: rest.any (fun w=> (wsep true w).testBit r) = false:= by
      cases hq: rest.any (fun w=> (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w,hw,hwr⟩:= List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1,h2,h3]

lemma disjPairGo_of_split {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} :
    ∀ (ws: List W),(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M pairs lanes w) →
    ∀ (R S: Finset ℕ) (r0 sA: ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr: r < pairs.length),r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r,pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true:= by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0: R = ∅:= Finset.subset_empty.mp (by simpa using hR)
    have hS0: S = ∅:= Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq,lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
    by_cases hr: r < pairs.length
    · simp only [hr,decide_true,Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr,decide_false]
      have ⟨h1,h2⟩:= hhi r (Nat.le_of_not_lt hr); simp [h1,h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd': w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup:= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M pairs lanes x:= fun x hx=> hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA=> stT (ncuts true rest) (fun suf =>
      fun r0 sA=> Bool.rec (st (Nat.lor r0 w.s0) (fun r1=> st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq,st_eq,brec]
    by_cases hdone: Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone,↓reduceIte]
    · simp only [hdone,Bool.false_eq_true,↓reduceIte]
      have hsub_er: ∀ (A: Finset ℕ),A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset:= by
        intro A hA u hu
        have hu':= Finset.mem_erase.mp hu
        have hm:= List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1: ∀ r,pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false:= by
        intro r hr; have ⟨h1,h2⟩:= hhi r hr
        have hlt: ¬ r < pairs.length:= by omega
        rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [h1,h2,hlt]
      have hhi_s1: ∀ r,pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false:= by
        intro r hr; have ⟨h1,h2⟩:= hhi r hr
        have hlt: ¬ r < pairs.length:= by omega
        rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [h1,h2,hlt]
      have hcov_R: w.tt ∉ S → ∀ r (hr: r < pairs.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):= by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
        · right; left; exact h2
        · by_cases huw: u = w.tt
          · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
          · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        · right; right; right; exact ⟨u,hu,hu1,hu2⟩
      have hcov_S: w.tt ∉ R → ∀ r (hr: r < pairs.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):= by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
        · right; right; left; exact ⟨u,hu,hu1,hu2⟩
        · by_cases huw: u = w.tt
          · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
          · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      by_cases hr1: Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1,↓reduceIte]
        have heq_r: Nat.lor r0 w.s0 = r0:= Nat.beq_eq.mp hr1
        have hcov': ∀ r (hr: r < pairs.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):= by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
          · by_cases huw: u = w.tt
            · subst huw; left; rw [← heq_r,lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
            · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          · by_cases huw: u = w.tt
            · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
            · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf:= suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1,Bool.false_eq_true,↓reduceIte]
        by_cases hs1: Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1,↓reduceIte]
          have heq_s: Nat.lor sA (Nat.land w.hi w.s1) = sA:= Nat.beq_eq.mp hs1
          have hcov': ∀ r (hr: r < pairs.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true):= by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
            · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
            · right; left; exact h2
            · by_cases huw: u = w.tt
              · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
              · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
            · by_cases huw: u = w.tt
              · subst huw; right; left; rw [← heq_s,lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
              · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          have hsuf:= suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1,Bool.false_eq_true,↓reduceIte,orB_eq,Bool.or_eq_true]
          by_cases hwS: w.tt ∈ S
          · right
            have hwR: w.tt ∉ R:= Finset.disjoint_right.mp hdisj hwS
            have hRrest: R ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he=> hwR (he ▸ hu)))
            have hsuf:= suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest: S ⊆ (rest.map W.tt).toFinset:= fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he=> hwS (he ▸ hu)))
            have hsuf:= suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k: ℕ} {zs: List ℕ} {ws: List W} (hnd: (ws.map W.tt).Nodup)
    (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    (h: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k) (hc: ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true:= by
  unfold disjPair; rw [brec]
  by_cases h0: Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0,↓reduceIte]
  · simp only [h0,Bool.false_eq_true,↓reduceIte]
    have hcard_le:= liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
    by_cases htight: zs.length + 1 = k
    · exfalso
      have hcut0:= ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq: zs.length = k:= by omega
      obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr=> Or.inr (Or.inr (hcov r hr))) (fun _ _=> ⟨by simp,by simp⟩)

lemma reach1W_complete {M target: ℕ} {zs: List ℕ} {ws: List W}
    (hnd: (ws.map W.tt).Nodup)
    (h: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true:= by
  cases zs with
  | nil =>
    obtain ⟨a,rfl,ha⟩:= singleton_list_map hnd h
    simp [reach1W,orB_eq,ha]
  | cons z zs =>
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    change insert z rest = {target} at htl
    have hzr: z ∉ rest:= fun hm=> hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0: rest = ∅:= by
      have hc:= congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg: z = target:= Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs': (ws.map W.tt).toFinset = {a,b}:= by simpa using hs
      have hlen: ws.length = 2:= by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
      match ws,hlen,hs' with
      | [x,y],_,hs' =>
        have hxy_fs: ({x.tt,y.tt}: Finset ℕ) = {a,b}:= by simpa using hs'
        have hxy: (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a):= by
          have hx: x.tt ∈ ({a,b}: Finset ℕ):= hxy_fs ▸ by simp
          have hy: y.tt ∈ ({a,b}: Finset ℕ):= hxy_fs ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
          have hne: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2,← he]
        · rcases hz.1 with he | he
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq]; left; rw [h1,h2,Nat.and_comm,← he]
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,lor_eq]; right; rw [h1,h2,Nat.or_comm,← he]
    · have hs': (ws.map W.tt).toFinset = {a}:= by simpa using hs
      obtain ⟨x,rfl,hx⟩:= singleton_list_map hnd hs'
      simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
      have hae: a = M ^^^ z:= by
        have:= congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W,orB_eq,hx,hae]

lemma reach2W_complete {M target: ℕ} {zs: List ℕ} {ws: List W}
    (hnd: (ws.map W.tt).Nodup) (hsub: ∀ w ∈ ws,w.tt &&& M = w.tt) (ht0: target ≠ 0) (ht1: target ≠ M)
    (h: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle: zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true:= by
  have hcomp_and_or: ∀ a: ℕ,a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M:= by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n=> n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr:= congrArg (fun n=> n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1: zs.length ≤ 1
  · have hr1:= reach1W_complete hnd h h1
    cases ws with
    | nil=> simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil=> simpa [reach2W,reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq] at hr1
          simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _=> simp [reach1W] at hr1
  · have hlen2: zs.length = 2:= by omega
    have hcard_ws:= liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
    match zs,hlen2 with
    | [z1,z2],_ =>
      rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨s2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2: z2 ∉ rest2:= fun hm=> hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20: rest2 = ∅:= by
        have hc:= congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g: z2 = target:= Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1': insert z1 rest1 = A2:= by simpa using hs1
      have hzr1: z1 ∉ rest1:= fun hm=> hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne: ws ≠ []:= by
        intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
        rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp): a ∈ (∅: Finset ℕ)) (Finset.notMem_empty a)
      match ws,hcard_ws,hws_ne with
      | [x],_,_ =>
        have hxfs: ({x.tt}: Finset ℕ) = A1 ∪ rest1:= by simpa using hs0
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
        · exfalso
          have ha: a ∈ ({x.tt}: Finset ℕ):= hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb: b ∈ ({x.tt}: Finset ℕ):= hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa: x.tt = a:= by
            have ha: a ∈ ({x.tt}: Finset ℕ):= hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq: z1 = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub: rest1 ⊆ {a}:= by
            intro u hu; have: u ∈ ({x.tt}: Finset ℕ):= hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · exfalso
            have hsub2: ({u,v}: Finset ℕ) ⊆ {z1,a}:= hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu: u = z1 ∨ u = a:= by simpa using hsub2 (by simp)
            have hv: v = z1 ∨ v = a:= by simpa using hsub2 (by simp)
            have huv_pair: (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1):= by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have hza:= hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: target = M ^^^ z1:= by
              have:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt: x.tt = target:= by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
            simp [reach2W,orB_eq,hxt]
      | [x,y],_,_ =>
        have hndxy: x.tt ≠ y.tt:= by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs: ({x.tt,y.tt}: Finset ℕ) = A1 ∪ rest1:= by simpa using hs0
        simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq,xor_eq]
        have hmem_xy: ∀ u,u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt:= fun u hu=> by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
        · have hab_xy: (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt):= by
            have ha:= hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb:= hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
          have hz1_op: z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt:= by
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h,Nat.and_comm]
              · right; rw [h,Nat.or_comm]
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u,v}: Finset ℕ):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1,v}: Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u,z1}: Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:= hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz: target = z1 &&& w ∨ target = z1 ||| w:= by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            have habsorb: ∀ p q: ℕ,(p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q:= fun p q=> by
              refine ⟨?_,?_,?_,?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h,(habsorb x.tt y.tt).1]
            · left; rw [h,(habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).1,Nat.and_comm]
            · right; left; rw [h,Nat.and_comm x.tt y.tt,(habsorb y.tt x.tt).2.1]
            · left; rw [h,(habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h,Nat.or_comm x.tt y.tt,(habsorb y.tt x.tt).2.2.2,Nat.or_comm]
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: z1 = M ^^^ target:= by
              have h1:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have:= congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy: a = x.tt ∨ a = y.tt:= hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq: z1 = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv: z1 = u ∨ z1 = v:= by
              have: z1 ∈ ({u,v}: Finset ℕ):= hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother: ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)):= by
              rcases hz1_uv with rfl | rfl
              · have hv: v ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: v ∈ ({z1,v}: Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu: u ∈ rest1:= (Finset.mem_insert.mp (hs1'.symm ▸ (by simp: u ∈ ({u,z1}: Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩:= hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz: target = z1 &&& w ∨ target = z1 ||| w:= by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza:= hcomp_and_or x.tt (hsub x (by simp))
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
              have hza:= hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq: z1 = u:= Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq: target = M ^^^ z1:= by
              have h1:= Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat: a = target:= by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x,y,w],_,_ =>
        have hnd3: x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt:= by
          have h1:= List.nodup_cons.mp hnd
          have h2:= List.nodup_cons.mp h1.2
          exact ⟨fun he=> h1.1 (by simp [he]),fun he=> h1.1 (by simp [he]),fun he=> h2.1 (by simp [he])⟩
        have h3fs: ({x.tt,y.tt,w.tt}: Finset ℕ) = A1 ∪ rest1:= by simpa using hs0
        have hcard3: (A1 ∪ rest1).card = 3:= by
          rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
        · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
          · have hrcard: rest1.card = 1:= by
              have hc2: (insert z1 rest1).card = 2:= by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c,hc_eq⟩:= Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair: (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1):= by
              have h1: u ∈ ({z1,c}: Finset ℕ):= hs1' ▸ by simp
              have h2: v ∈ ({z1,c}: Finset ℕ):= hs1' ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have habc: ({a,b,c}: Finset ℕ) = {x.tt,y.tt,w.tt}:= by
              rw [h3fs]; ext q; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
            have ha_nc: a ≠ c:= by
              intro he; subst he
              have: ({a,b}: Finset ℕ) ∪ {a} = {a,b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc: b ≠ c:= by
              intro he; subst he
              have: ({a,b}: Finset ℕ) ∪ {b} = {a,b}:= by ext q; simp
              rw [this] at hcard3; have:= Finset.card_insert_le a {b}; simp at this; omega
            have hperm3: (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))):= by
              have ha: a ∈ ({x.tt,y.tt,w.tt}: Finset ℕ):= habc ▸ by simp
              have hb: b ∈ ({x.tt,y.tt,w.tt}: Finset ℕ):= habc ▸ by simp
              have hc': c ∈ ({x.tt,y.tt,w.tt}: Finset ℕ):= habc ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
                | exact Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1 hz2
            have htz: target = z1 &&& c ∨ target = z1 ||| c:= by
              rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq]
            have hl3: ∀ p q r: ℕ,(p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r:= fun p q r=> by
              refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land,Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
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
            have hc1: (insert z1 rest1).card = 1:= by rw [hs1',Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0: rest1.card = 0:= by omega
            have hu:= Finset.card_union_le ({a,b}: Finset ℕ) rest1
            have h2:= Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard: rest1.card ≤ 1:= by
            rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
            · have hc2: (insert z1 rest1).card = 2:= by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1: (insert z1 rest1).card = 1:= by rw [hs1',Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu:= Finset.card_union_le ({a}: Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _,hc,_=> simp only [List.length_cons] at hc; omega

def Qq21 (ws: List W) (l: ℕ): ℕ:= (ws.map fun w=> Qq8 w.c l).sum

lemma sumLaneC_le_filter {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    {ws: List W} (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    {l: ℕ} (hl: l < lanes.length) :
    Qq21 ws l ≤ ((ws.map W.tt).toFinset.filter (fun t=> Qq17 (lanes.getD l (0,0)).1 t = true)).card:= by
  induction ws with
  | nil=> simp [Qq21]
  | cons w rest ih =>
    have hnd':= List.nodup_cons.mp hnd
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M pairs lanes x:= fun x hx=> hwf x (List.mem_cons_of_mem _ hx)
    have iht:= ih hnd'.2 hwf_r
    have ⟨hc1,hcP⟩:= (WWF_c_bitLane hwf_w).2 l hl
    simp only [Qq21,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
    have hnm: w.tt ∉ (rest.map W.tt).toFinset.filter (fun t=> Qq17 (lanes.getD l (0,0)).1 t = true):=
      fun hm=> hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf: Qq17 (lanes.getD l (0,0)).1 w.tt = true
    · simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm]; unfold Qq21 at iht; omega
    · have hc0: Qq8 w.c l = 0:= by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf,hc0,Nat.zero_add]; exact iht

def LaneInv (avM_fn: ℕ → Finset ℕ) (lanes: List (ℕ × ℕ)) (k pz: ℕ) (ws: List W): Prop:=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l:= (lanes.getD l (0,0)).1
    let lb_l:= (lanes.getD l (0,0)).2
    Qq8 pz l ≤ 62 ∧
    ∃ u: ℕ,∃ av: Finset ℕ,
      Qq24 (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws,Qq27 M_l av (w.tt &&& M_l)) ∧
      Qq8 pz l + lb_l + Qq21 ws l = 32 + u + k

lemma laneInv_guard {M target: ℕ} {avM_fn: ℕ → Finset ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hL_ok: ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz: ℕ} {zs: List ℕ} {ws: List W}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    (hinv: LaneInv avM_fn lanes k pz ws)
    (htr: Qq12 (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle: zs.length ≤ k) :
    pz &&& Qq10 lanes.length = Qq10 lanes.length:= by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem: lanes.getD l (0,0) ∈ lanes:= by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:= hL_ok _ hmem
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
  have hav_fs: ∀ t ∈ (ws.map W.tt).toFinset,Qq27 (lanes.getD l (0,0)).1 av (t &&& (lanes.getD l (0,0)).1):= by
    intro t ht; obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m,hm_le,hb_m⟩:= liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all:= reachAv_build hr_av hb_m
  have hge_lb: (lanes.getD l (0,0)).2 ≤ u + m:= by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc:= sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws pre: List W} {a b: W} :
    ∀ (l1 acc: List W) (accCut: ℕ) (post: List W) (c: St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut:= by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,kidsBInner,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsBInner,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws: List W} {a b: W} :
    ∀ (l0 acc: List W) (accCut: ℕ) (l1 post: List W) (c: St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append,kidsBOuter,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append,kidsBOuter,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard: ℕ} {d: Bool} {maxNext sz ls pz: ℕ} {ws: List W} {a: W} :
    ∀ (l0 acc: List W) (accCut: ℕ) (post: List W) (c: St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut:= by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append,kidsU,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsU,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2: List W} (hp: l1.Perm l2) (l: ℕ): Qq21 l1 l = Qq21 l2 l:=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M: ℕ} {avM_fn: ℕ → Finset ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    {k pz: ℕ} {ws r: List W} {a b nw: W} (isOr: Bool)
    (hwf_a: WWF M pairs lanes a) (hwf_b: WWF M pairs lanes b)
    (hnw_tt: nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c: nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop: nw.tt ∈ bopM M a.tt b.tt)
    (hperm: ws.Perm (a :: b :: r))
    (hinv: LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32: ∀ l < lanes.length,32 ≤ Qq8 pz l)
    (keepA keepB: Bool) :
    let pz0:= (pz + (a.c &&& b.c)) - nw.c
    let pz':= match keepA,keepB with
      | false,false=> pz0
      | true,false=> pz0 - a.c
      | false,true=> pz0 - b.c
      | true,true=> (pz0 - a.c) - b.c
    let cws:= match keepA,keepB with
      | false,false=> nw :: r
      | true,false=> nw :: a :: r
      | false,true=> nw :: b :: r
      | true,true=> nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length,Qq8 pz0 l ≤ 62 ∧
      Qq8 pz0 l + Qq8 nw.c l = Qq8 pz l + Qq8 (a.c &&& b.c) l):= by
  have hac_bl:= WWF_c_bitLane hwf_a
  have hbc_bl:= WWF_c_bitLane hwf_b
  have habc_lt: a.c &&& b.c < 64 ^ lanes.length:= lt_64_pow_land_left hac_bl.1
  have hzc_lt: nw.c < 64 ^ lanes.length:= by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1: ∀ l < lanes.length,Qq8 nw.c l ≤ 1:= by
    intro l hl; rw [hnw_c]
    have h1:= (hwf_a.ha.2 l hl).1; have h2:= (hwf_a.hb.2 l hl).1
    have h3:= (hwf_b.ha.2 l hl).1; have h4:= (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1: ∀ l < lanes.length,Qq8 (a.c &&& b.c) l ≤ 1:= by
    intro l hl; rw [laneVal_land]
    have h1:= (hac_bl.2 l hl).1; have h2:= (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd:= laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl=> by
    have:= (hinv.2 l hl).1; have:= habc_le1 l hl; omega)
  have hsub0:= Qq20 lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl=> by
    rw [hadd.2 l hl]; have:= hge32 l hl; have:= hzc_le1 l hl; omega)
  have hcl:= flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props: ∀ l < lanes.length,Qq8 ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ Qq8 ((pz + (a.c &&& b.c)) - nw.c) l ∧
      Qq8 ((pz + (a.c &&& b.c)) - nw.c) l + Qq8 nw.c l = Qq8 pz l + Qq8 (a.c &&& b.c) l:= by
    intro l hl
    rw [hsub0.2 l hl,hadd.2 l hl]
    have h62:= (hinv.2 l hl).1
    have h32:= hge32 l hl
    have hcz:= hzc_le1 l hl
    have hle_cz: Qq8 (a.c &&& b.c) l ≤ Qq8 nw.c l:= by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane: ∀ l (hl: l < lanes.length),
      let M_l:= (lanes.getD l (0,0)).1
      let lb_l:= (lanes.getD l (0,0)).2
      ∃ u': ℕ,∃ av': Finset ℕ,
        Qq24 (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r),Qq27 M_l av' (w.tt &&& M_l)) ∧
        Qq8 ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + Qq21 (nw :: r) l = 32 + u' + k:= by
    intro l hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hb_in: b ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r,x ∈ ws:= fun x hx=> hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: Qq21 ws l = Qq8 a.c l + Qq8 b.c l + Qq21 r l:= by
      rw [sumLaneC_perm hperm l]; simp only [Qq21,List.map_cons,List.sum_cons]; omega
    have hsum_nwr: Qq21 (nw :: r) l = Qq8 nw.c l + Qq21 r l:= by
      simp only [Qq21,List.map_cons,List.sum_cons]
    have ⟨_,_,hpz0_eq⟩:= hpz0_props l hl
    have hca1:= (hac_bl.2 l hl).1; have hcb1:= (hbc_bl.2 l hl).1
    by_cases hboth0: Qq8 a.c l = 0 ∧ Qq8 b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      · refine ⟨u + 1,av,reachAv_snoc_noop hr_av,?_,?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0: Qq8 (a.c &&& b.c) l = 0:= by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
          omega
      · refine ⟨u + 1,insert (nw.tt &&& (lanes.getD l (0,0)).1) av,reachAv_snoc_bop hr_av ha' hb' hab' hz',?_,?_⟩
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
        · have hab0: Qq8 (a.c &&& b.c) l = 0:= by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
          omega
    · have hone: Qq8 a.c l = 1 ∨ Qq8 b.c l = 1:= by omega
      have hz_in: Qq27 (lanes.getD l (0,0)).1 av (nw.tt &&& (lanes.getD l (0,0)).1):= by
        rcases hone with hca | hcb
        · rcases (Qq37 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [Qq30,h0]; left; simp
            · rw [Qq33,h0,Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [Qq30,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hav_ws b hb_in
            · rw [Qq33,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
        · rcases (Qq37 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [Qq30,h0]; left; simp
            · rw [Qq33,h0,Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [Qq30,h1,Nat.and_assoc,Nat.and_self]; exact hav_ws a ha_in
            · rw [Qq33,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
      refine ⟨u,av,hr_av,?_,?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel:= (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_,hsub0.1,fun l hl=> ⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw=> hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsb:= Qq20 lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl=> by have:= (hpz0_props l hl).2.1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw=> hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc: Qq21 (nw :: b :: r) l = Qq8 b.c l + Qq21 (nw :: r) l:= by
      simp only [Qq21,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= Qq20 lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl=> by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw=> hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc: Qq21 (nw :: a :: r) l = Qq8 a.c l + Qq21 (nw :: r) l:= by
      simp only [Qq21,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa:= Qq20 lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl=> by have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; omega)
    have hsab:= Qq20 lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl=> by rw [hsa.2 l hl]; have:= (hpz0_props l hl).2.1; have:= (hac_bl.2 l hl).1; have:= (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hpz0_props l hl).1; have h31:= (hpz0_props l hl).2.1
    have hca:= (hac_bl.2 l hl).1; have hcb:= (hbc_bl.2 l hl).1
    rw [hsab.2 l hl,hsa.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc: Qq21 (nw :: a :: b :: r) l = Qq8 a.c l + Qq8 b.c l + Qq21 (nw :: r) l:= by
      simp only [Qq21,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M: ℕ} {avM_fn: ℕ → Finset ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hL_sub: ∀ p ∈ lanes,p.1 &&& M = p.1)
    {k pz: ℕ} {ws r: List W} {a nw: W}
    (hwf_a: WWF M pairs lanes a)
    (hnw_tt: nw.tt = M ^^^ a.tt) (hnw_c: nw.c = a.c)
    (hz_uop: nw.tt ∈ uopM M a.tt)
    (hperm: ws.Perm (a :: r))
    (hinv: LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32: ∀ l < lanes.length,32 ≤ Qq8 pz l)
    (keepA: Bool) :
    let pz0:= pz - a.c
    let pz':= if keepA then pz0 - a.c else pz0
    let cws:= if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length,Qq8 pz0 l ≤ 62 ∧ Qq8 pz0 l = Qq8 pz l - Qq8 a.c l):= by
  have hac_bl:= WWF_c_bitLane hwf_a
  have hsub0:= Qq20 lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl=> by
    have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
  have hstep_lane: ∀ l (hl: l < lanes.length),
      let M_l:= (lanes.getD l (0,0)).1
      let lb_l:= (lanes.getD l (0,0)).2
      ∃ u': ℕ,∃ av': Finset ℕ,
        Qq24 (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r),Qq27 M_l av' (w.tt &&& M_l)) ∧
        Qq8 (pz - a.c) l + lb_l + Qq21 (nw :: r) l = 32 + u' + k:= by
    intro l hl
    have hmem: lanes.getD l (0,0) ∈ lanes:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩:= hinv.2 l hl
    have ha_in: a ∈ ws:= hperm.mem_iff.mpr (by simp)
    have hr_in: ∀ x ∈ r,x ∈ ws:= fun x hx=> hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws: Qq21 ws l = Qq8 a.c l + Qq21 r l:= by
      rw [sumLaneC_perm hperm l]; simp only [Qq21,List.map_cons,List.sum_cons]
    have hsum_nwr: Qq21 (nw :: r) l = Qq8 a.c l + Qq21 r l:= by
      simp only [Qq21,List.map_cons,List.sum_cons,hnw_c]
    have hca1:= (hac_bl.2 l hl).1; have h32:= hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0: Qq8 a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
      · refine ⟨u + 1,av,reachAv_snoc_noop hr_av,?_,by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1,insert (nw.tt &&& (lanes.getD l (0,0)).1) av,reachAv_snoc_uop hr_av ha' hz',?_,by omega⟩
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
    · have hca1': Qq8 a.c l = 1:= by omega
      have hz_in: Qq27 (lanes.getD l (0,0)).1 av (nw.tt &&& (lanes.getD l (0,0)).1):= by
        rw [hnw_tt,restrict_xor (hL_sub _ hmem)]
        rcases (Qq37 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0,Nat.xor_zero]
        · left; rw [h1,Nat.xor_self]
      refine ⟨u,av,hr_av,?_,by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_,hsub0.1,fun l hl=> ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega,hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
  · refine ⟨hsub0.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have:= (hinv.2 l hl).1; omega,u',av',hr',
      fun w hw=> hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsa:= Qq20 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl=> by rw [hsub0.2 l hl]; have:= hge32 l hl; have:= (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl=> ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩:= hstep_lane l hl
    have h62:= (hinv.2 l hl).1; have h32:= hge32 l hl; have hca:= (hac_bl.2 l hl).1
    rw [hsa.2 l hl,hsub0.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc: Qq21 (nw :: a :: r) l = Qq8 a.c l + Qq21 (nw :: r) l:= by
      simp only [Qq21,List.map_cons,List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target: ℕ} {avM_fn: ℕ → Finset ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok: ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz: ℕ} {zs: List ℕ} {ws: List W}
    (hnd: (ws.map W.tt).Nodup) (hwf: ∀ w ∈ ws,WWF M pairs lanes w)
    (hinv: LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor: livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle: zs.length ≤ k + 3) (hng: ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (Qq10 lanes.length) (k + 2) ⟨ls,pz,ws⟩,
      ∃ zs',zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:= by
  have htr:= Qq22 hpor
  cases zs with
  | nil =>
    obtain ⟨x,rfl,hx⟩:= singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
    have htl_tr:= Qq22 htl_por
    have hzr: z ∉ rest:= fun hm=> hout (hs ▸ Finset.mem_union_right _ hm)
    have hle': zs'.length ≤ k + 2:= by simp only [List.length_cons] at hle; omega
    have htr_card:= liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32: ∀ l < lanes.length,32 ≤ Qq8 pz l:=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60:= 2 ^ pairs.length - 1
    let gd:= Qq10 lanes.length
    have hmem_chk: ∀ (chkT chkS: Bool) (cls cpz: ℕ) (cws: List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls,cpz,cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws:= by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true,↓reduceIte]
        cases chkS
        · simp
        · have hd:= disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd,m60]
      · have h0:= ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0,m60]
    rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem: b_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa,hwa_in,rfl⟩:= List.mem_map.mp ha_mem
      obtain ⟨wb,hwb_in,rfl⟩:= List.mem_map.mp hb_mem
      have hwab: wa ≠ wb:= fun he=> hab_tt (congrArg W.tt he)
      have go: ∀ {d: Bool} {a b: W} {l0 l1 post: List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt,b.tt}: Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws: List W,(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs',zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset:= by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r:= l0 ++ l1 ++ post
        have hperm: ws.Perm (a :: b :: r):= by
          rw [hws]
          have p1: (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))):= List.perm_middle
          have p2: (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)):= by
            simpa [List.append_assoc] using (List.perm_middle (l₁:= l0 ++ l1) (a:= b) (l₂:= post))
          exact p1.trans (p2.cons a)
        have hnd_abr: ((a :: b :: r).map W.tt).Nodup:= (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr: a.tt ∉ r.map W.tt:= fun hm=> (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr: b.tt ∉ r.map W.tt:= (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd: (r.map W.tt).Nodup:= (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab': a.tt ≠ b.tt:= fun he=> (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len: ws.length = r.length + 2:= by simpa using hperm.length_eq
        have hwf_a: WWF M pairs lanes a:= hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b: WWF M pairs lanes b:= hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r: ∀ w ∈ r,WWF M pairs lanes w:= fun w hw=> hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props:= Finset.mem_filter.mp hz'
        have hfr: isFreshW M z ws = true:=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm=> hout (List.mem_toFinset.mpr hm))
        have hpor_b: porOk ls a.tt b.tt z = true:= porOk_of ls a.tt b.tt z hpor_ab
        have hz_op: ∃ isOr: Bool,z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt:= by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false,h⟩
          · exact ⟨true,h⟩
        obtain ⟨isOr,hz_eq⟩:= hz_op
        let zlo:= if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi:= if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1:= zlo ^^^ zhi
        let zs0:= zlo &&& zs1
        let za:= if isOr then a.a &&& b.a else a.a ||| b.a
        let zb:= if isOr then a.b ||| b.b else a.b &&& b.b
        let zc:= za ||| zb
        let nw: W:= ⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
        have hwf_nw: WWF M pairs lanes nw:= by
          cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne: ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt:= by
          intro v
          have hbase: (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset):= by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he: v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt,b.tt}: Finset ℕ) ∪ rest:= by
            rw [← hbase,← hset]
          simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
          constructor
          · intro hv
            have h1: v ≠ a.tt:= fun h=> ha_nr (h ▸ hv)
            have h2: v ≠ b.tt:= fun h=> hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr,h1,h2⟩
          · rintro ⟨hv,h1,h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA: Bool:= decide (a.tt ∈ rest)
        let keepB: Bool:= decide (b.tt ∈ rest)
        let pz0:= (pz + (a.c &&& b.c)) - nw.c
        have hli:= laneInv_binary_step (nw:= nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv:= hli.1
        have hpz0_lt:= hli.2.1
        have h_cws_def: ∃ cws cpz,
            cws = (match keepA,keepB with | false,false=> nw :: r | true,false=> nw :: a :: r | false,true=> nw :: b :: r | true,true=> nw :: a :: b :: r) ∧
            cpz = (match keepA,keepB with | false,false=> pz0 | true,false=> pz0 - a.c | false,true=> pz0 - b.c | true,true=> (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws,WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3:= by
          have hz_nr: z ∉ r.map W.tt:= fun hm=> hzr (henne z |>.mp hm).1
          have hz_na: z ≠ a.tt:= fun he=> hout (hset ▸ by simp [he])
          have hz_nb: z ≠ b.tt:= fun he=> hout (hset ▸ by simp [he])
          cases hka: keepA <;> cases hkb: keepB
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: r).map W.tt).Nodup:= List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
            have hfs_c: ((nw :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv,fun h=> ha' (h ▸ hv),fun h=> hb' (h ▸ hv)⟩
            have hlen_c: (nw :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r,pz0,rfl,rfl,hnd_c,fun w hw=> by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
            have hfs_c: ((nw :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2: v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv,fun h=> ha' (h ▸ hv),h2⟩)
            have hlen_c: (nw :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=> by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∉ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
            have hfs_c: ((nw :: a :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv,h1,fun h=> hb' (h ▸ hv)⟩)
            have hlen_c: (nw :: a :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=> by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
            have hb': b.tt ∈ rest:= by simpa [keepB] using hkb
            have hnd_c: ((nw :: a :: b :: r).map W.tt).Nodup:=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
            have hfs_c: ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest:= by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1: v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2: v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
            have hlen_c: (nw :: a :: b :: r).length ≤ k + 3:= by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=> by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
        obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:= h_cws_def
        have hstep_inv': LaneInv avM_fn lanes (k + 2) cpz cws:= by rw [hcws_eq,hcpz_eq]; exact hstep_inv
        have hcpz_gd: cpz &&& gd = gd:= laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd: pz0 &&& gd = gd:= by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c:= (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le: Qq8 cpz l ≤ Qq8 pz0 l:= by
            rw [hcpz_eq]
            have hac_bl:= WWF_c_bitLane hwf_a; have hbc_bl:= WWF_c_bitLane hwf_b
            have h31: ∀ j < lanes.length,31 ≤ Qq8 pz0 j:= by
              intro j hj
              have hq: Qq8 pz0 j + Qq8 nw.c j = Qq8 pz j + Qq8 (a.c &&& b.c) j:= (hli.2.2 j hj).2
              have:= hge32 j hj
              have:= (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(Qq20 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=> by
                have:= h31 j hj; have:= (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(Qq20 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=> by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa:= Qq20 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=> by
                have:= h31 j hj; have:= (hac_bl.2 j hj).1; omega)
              have hsab:= Qq20 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=> by
                rw [hsa.2 j hj]; have:= h31 j hj; have:= (hac_bl.2 j hj).1; have:= (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl,hsa.2 l hl]; omega
          omega
        have hcut: ncuts d cws = m60:= hcut_c cws hnc hwfc hfc
        have hbase_cut: Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r:= by
          simp [r,ncuts_append,Nat.or_assoc]
        have hbin: ⟨z,cpz,cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr:= by
          unfold kidsBOne
          have hpor': porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true:= by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hpor_b
          have hpz0': Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true:= by
            simpa [Nat.beq_eq,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
          have hfr': isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true:= by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hfr
          simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
          have hcond_pz0: Nat.beq (Nat.land pz0 gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
          have hbase_eq: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r:= by
            rw [hbase_cut,lor_eq,Nat.or_comm]; cases d <;> rfl
          have hnw_eq: (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩: W) = nw:= by
            cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
          have hz_if: (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z:= by
            cases isOr <;> simp [hz_eq]
          have hpz0_if: Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0:= by
            cases isOr <;> rfl
          simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          have hbase_if: Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r:= by
            cases isOr <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
          rw [hnw_eq,hz_if,hbase_if]
          simp only [List.mem_append]
          cases hka: keepA <;> cases hkb: keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b: Nat.ble (Nat.sub ws.length 1) (k + 3) = true:= Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b: Nat.beq (wsep d nw ||| ncuts d r) m60 = true:= by simpa [Nat.beq_eq,ncuts_cons] using hcut
            simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true:= by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            have hcut_b: Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true:= by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out: ⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0:= by
          have htmp: ⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0:= by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z,cpz,cws⟩
            have hrEq: rOfW (l0.reverse ++ []) l1.reverse post = r:= by simp [rOfW,r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t: ws.length = k + 4:= Nat.beq_eq.mp htight
        have hcut_child: ∀ (cws: List W),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60:= by
          intro cws hnc hwfc hfc
          have hwr: ws.length ≤ rest.card + 2:= by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
            have h1:= Finset.card_union_le ({wa.tt,wb.tt}: Finset ℕ) rest
            have h2:= Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen: cws.length = k + 3:= by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:= split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0:= ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair: ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z:= by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩:= split_two hwa_in hwb_in hwab
        · obtain ⟨c,hc,rest_ex⟩:= go hws hs hz hpor_pair (fun _ _ hwfc hfc=> ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
        · obtain ⟨c,hc,rest_ex⟩:= go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc=> ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
    · have ha_mem: a_tt ∈ ws.map W.tt:= List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a,ha_in,rfl⟩:= List.mem_map.mp ha_mem
      have hz_props:= Finset.mem_filter.mp hz
      have hzeq: z = M ^^^ a.tt:= Finset.mem_singleton.mp hz_props.1
      have hws_le: ws.length ≤ k + 3:= by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
        have:= Finset.card_union_le ({a.tt}: Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr: isFreshW M z ws = true:=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm=> hout (List.mem_toFinset.mpr hm))
      have hpor_u: porOk1 ls a.tt z = true:= porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0,post,hws⟩:= List.append_of_mem ha_in
      let r:= l0 ++ post
      have hperm: ws.Perm (a :: r):= by rw [hws]; exact List.perm_middle
      have hnd_ar: ((a :: r).map W.tt).Nodup:= (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr: a.tt ∉ r.map W.tt:= (List.nodup_cons.mp hnd_ar).1
      have hr_nd: (r.map W.tt).Nodup:= (List.nodup_cons.mp hnd_ar).2
      have hr_len: ws.length = r.length + 1:= by simpa using hperm.length_eq
      have hwf_a: WWF M pairs lanes a:= hwf a ha_in
      have hwf_r: ∀ w ∈ r,WWF M pairs lanes w:= fun w hw=> hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw: W:= ⟨z,m60 ^^^ a.lo,m60 ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
      have hwf_nw: WWF M pairs lanes nw:= by
        subst hzeq
        exact WWF_not (fun pq h=> ⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=> (hL_ok p h).1) hwf_a
      have henne: ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt:= by
        intro v
        have hbase: (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset:= by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he: v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt}: Finset ℕ) ∪ rest:= by rw [← hbase,← hs]
        simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
        constructor
        · intro hv; have hne: v ≠ a.tt:= fun h=> ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr,hne⟩
        · rintro ⟨hv,hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA: Bool:= decide (a.tt ∈ rest)
      have hli:= laneInv_unary_step (nw:= nw) (fun p h=> (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv:= hli.1
      have hpz0_lt:= hli.2.1
      have hz_nr: z ∉ r.map W.tt:= fun hm=> hzr (henne z |>.mp hm).1
      have hz_na: z ≠ a.tt:= fun he=> hout (hs ▸ by simp [he])
      let cws:= if keepA then nw :: a :: r else nw :: r
      let cpz:= if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c: (cws.map W.tt).Nodup:= by
        cases hka: keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
      have hwfc: ∀ w ∈ cws,WWF M pairs lanes w:= by
        cases hka: keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc: (cws.map W.tt).toFinset = insert z rest:= by
        cases hka: keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · have ha': a.tt ∉ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv,fun h=> ha' (h ▸ hv)⟩
        · have ha': a.tt ∈ rest:= by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1: v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv,h1⟩)
      have hlen_c: cws.length ≤ k + 3:= by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd: cpz &&& gd = gd:= laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd: (pz - a.c) &&& gd = gd:= by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c:= (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka: keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl:= WWF_c_bitLane hwf_a
          have hsa:= Qq20 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj=> by rw [(hli.2.2 j hj).2]; have:= hge32 j hj; have:= (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut: ncuts true cws = m60:= ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut: Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r:= by
        simp [r,ncuts_append]
      have hun: ⟨z,cpz,cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post:= by
        unfold kidsUOne
        have hpor': porOk1 ls a.tt (Nat.xor M a.tt) = true:= by simpa [xor_eq,← hzeq] using hpor_u
        have hpz0': Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true:= Nat.beq_eq.mpr hpz0_gd
        have hfr': isFreshW M (Nat.xor M a.tt) ws = true:= by simpa [xor_eq,← hzeq] using hfr
        simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
        have hnw_eq: (⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩: W) = nw:= by
          simp [nw,hzeq]
        have hbase_eq: Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r:= by
          rw [hbase_cut,lor_eq,Nat.or_comm]; rfl
        rw [hnw_eq,hbase_eq,show Nat.xor M a.tt = z from hzeq.symm]
        cases hka: keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b: Nat.ble ws.length (k + 3) = true:= Nat.ble_eq.mpr hws_le
          have hcut_b: Nat.beq (wsep true nw ||| ncuts true r) m60 = true:= by simpa [Nat.beq_eq,ncuts_cons] using hcut
          simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b: Nat.ble (Nat.succ ws.length) (k + 3) = true:= Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b: Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true:= Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h=> by have heq:= Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un: ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0:= by
        have htmp: ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0:= by
          apply mem_kidsU_app l0 [] 0 post ⟨z,cpz,cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap: Nat.beq ws.length (k + 4) = false:= by
        cases hb: Nat.beq ws.length (k + 4)
        · rfl
        · have:= Nat.beq_eq.mp hb; omega
      simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
      exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩

theorem noptF_complete {M target: ℕ} {avM_fn: ℕ → Finset ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    (ht0: target ≠ 0) (ht1: target ≠ M)
    (hp: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok: ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz: ℕ) (zs: List ℕ) (ws: List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (Qq10 lanes.length) k ls pz ws = true:= by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0: zs = []:= List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩:= singleton_list_map hnd hpor
    simp [noptF,isGoalW_eq,hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (Qq22 hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw=> (hwf w hw).sub) ht0 ht1 (Qq22 hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (Qq10 lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (Qq10 lanes.length) (k + 2)) ls pz ws = true
        have hst:= stepF_eq M target (2 ^ pairs.length - 1) (Qq10 lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (Qq10 lanes.length) (k + 2)) ⟨ls,pz,ws⟩
        rw [hst,Bool.or_eq_true]
        by_cases hg: ws.map W.tt = [target]
        · left; simp [isGoalW_eq,hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩:= step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt: ℕ): List (ℕ × ℕ) → ℕ
  | []=> 0
  | (m,_) :: rest=> (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt: ℕ): List (ℕ × ℕ) → ℕ
  | []=> 0
  | (m,_) :: rest=> (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt: ℕ) (lanes: List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l=> tt &&& (lanes.getD l (0,0)).1 = 0):= by
  induction lanes with
  | nil=> exact ⟨by simp [packFlatA],fun l hl=> by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit: (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_,fun l hl=> ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [Qq29]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit,fun he=> ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [Qq28]
        have hd: ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt: ℕ) (lanes: List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l=> tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1):= by
  induction lanes with
  | nil=> exact ⟨by simp [packFlatB],fun l hl=> by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit: (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1:= by split_ifs <;> decide
    refine ⟨?_,fun l hl=> ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have:= ih.1; omega
    · cases l with
      | zero =>
        rw [Qq29]; simp only [List.getD_cons_zero]
        have hm: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0):= by omega
        rw [hm]; refine ⟨hbit,fun he=> ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [Qq28]
        have hd: ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest:= by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)}
    {ws: List W} (hwf: ∀ w ∈ ws,WWF M pairs lanes w) (hlen: ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length,Qq8 (sumC ws) l = Qq21 ws l ∧ Qq21 ws l ≤ ws.length:= by
  induction ws with
  | nil =>
    exact ⟨Nat.pow_pos (by decide: 0 < 64),fun l _=> ⟨by simp [sumC,Qq21,laneVal_eq],by simp [Qq21]⟩⟩
  | cons w rest ih =>
    have hwf_w:= hwf w (by simp)
    have hwf_r: ∀ x ∈ rest,WWF M pairs lanes x:= fun x hx=> hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r,hl_r⟩:= ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl:= WWF_c_bitLane hwf_w
    have hadd:= laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl=> by
      have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).1; have:= (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1,fun l hl=> ?_⟩
    change Qq8 (w.c + sumC rest) l = Qq8 w.c l + Qq21 rest l ∧
      Qq8 w.c l + Qq21 rest l ≤ rest.length + 1
    rw [hadd.2 l hl,(hl_r l hl).1]
    have:= (hc_bl.2 l hl).1; have:= (hl_r l hl).2
    exact ⟨rfl,by omega⟩

end Soundness

section CircP

def NM: ℕ:= 25
def Qq18: ℕ:= 33554431
def Qq5: ℕ:= 23776879

lemma hCELL_def: Qq18 = 2 ^ NM - 1:= by decide +kernel

lemma testBit_CELL (r: ℕ): Qq18.testBit r = decide (r < NM):= by
  rw [hCELL_def,Nat.testBit_two_pow_sub_one]

def allCells: List (Fin 5 × Fin 5):= [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p: Fin 5 × Fin 5): List Bool:= PEqualNP.Represents.oneEach p.1 p.2
def X_FULL: List (List Bool):= allCells.map oneRow
def INP_ALL: List ℕ:= [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]

def avM (M: ℕ): Finset ℕ:= (INP_ALL.map (· &&& M)).toFinset.filter (fun w=> w ≠ 0 ∧ w ≠ M)

def Qq4 (M k: ℕ): Prop:= ¬ build (bopM M) (uopM M) (Qq5 &&& M) k (avM M)

def checkW (M: ℕ) (pairs: List (ℕ × ℕ)) (lanes: List (ℕ × ℕ)) (w: W): Bool:=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs: List (ℕ × ℕ)) (lanes: List (ℕ × ℕ)) (w: ℕ): W:=
  let lo:= loOf pairs w
  let hi:= hiOf pairs w
  let s1:= Nat.xor lo hi
  let s0:= Nat.land lo s1
  let a:= packFlatA w lanes
  let b:= packFlatB w lanes
  ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩

def dedupNat: List ℕ → List ℕ → List ℕ
  | [],acc=> acc.reverse
  | x :: xs,acc=> if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target: ℕ) (lanes: List (ℕ × ℕ)): List W:=
  let pairs:= mkPairs M target (List.range NM)
  let raw:= (INP_ALL.map (fun x=> Nat.land x M)).filter (fun y=> !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def Qq25 (M target ngoal m60 guard binit K: ℕ) (lanes: List (ℕ × ℕ)) (inpw: List W): Bool:=
  let pairs:= mkPairs M target (List.range NM)
  Nat.beq (Nat.land M Qq18) M &&
  Nat.beq target (Nat.land Qq5 M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (Qq10 lanes.length) &&
  Nat.beq binit (Qq13 K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p=> Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Qq5 p.1) 0 && !Nat.beq (Nat.land Qq5 p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x=> let y:= Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w=> (INP_ALL.map (fun x=> Nat.land x M)).contains w.tt)

lemma checkW_WWF {M: ℕ} {pairs: List (ℕ × ℕ)} {lanes: List (ℕ × ℕ)} {w: W}
    (h: checkW M pairs lanes w = true): WWF M pairs lanes w:= by
  unfold checkW at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq,lor_eq,xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:= h
  refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w: List Bool) (g: Gate): List Bool:=
  w ++ [g.op.eval (g.inputs.map fun i=> w.getD i false)]

def beh (W: List (List Bool)) (i: ℕ): ℕ:= enc (W.map fun w=> w.getD i false)

theorem getD_map_row (W: List (List Bool)) (i r: ℕ) :
    (W.map fun w=> w.getD i false).getD r false = (W.getD r []).getD i false:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W: List (List Bool)) (i r: ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false:= by
  rw [beh,testBit_enc,getD_map_row]

theorem row_of_lt {W: List (List Bool)} {r: ℕ} (h: r < W.length): W.getD r [] ∈ W:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W: List (List Bool)} {r: ℕ} (h: W.length ≤ r): W.getD r [] = []:= by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem getD_step_ne {w: List Bool} {g: Gate} {i: ℕ} (hi: i ≠ w.length) :
    (step w g).getD i false = w.getD i false:= by
  simp only [step,List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w: List Bool} {g: Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i=> w.getD i false):= by
  simp [step,List.getD_eq_getElem?_getD]

theorem mapstep_row (W: List (List Bool)) (g: Gate) (r: ℕ) :
    (W.map (fun w=> step w g)).getD r [] = if r < W.length then step (W.getD r []) g else []:= by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h: r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L) (g: Gate) {i: ℕ}
    (hi: i ≠ L): beh (W.map (fun w=> step w g)) i = beh W i:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,beh_testBit,mapstep_row]
  by_cases h: r < W.length
  · simp only [h,↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h,↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L) {i: ℕ}
    (hi: L ≤ i): beh W i = 0:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,Nat.zero_testBit]
  by_cases h: r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W: List (List Bool)} (hN: W.length = NM) (i r: ℕ) (hr: NM ≤ r) :
    (beh W i).testBit r = false:= by
  rw [beh_testBit,row_of_ge (by omega)]; rfl

lemma land_CELL {x: ℕ} (hx: ∀ r,NM ≤ r → x.testBit r = false): x &&& Qq18 = x:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land,testBit_CELL]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x: ℕ} (hx: ∀ r,NM ≤ r → x.testBit r = false): x ||| Qq18 = Qq18:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,testBit_CELL]
  by_cases h: r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g: Gate): Prop:=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}: Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L)
    (hN: W.length = NM) (g: Gate) (z: ℕ)
    (hz: ∀ r,(r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i=> (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w=> step w g)) L = z:= by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,mapstep_row]
  by_cases h: r < W.length
  · simp only [h,↓reduceIte]
    have:= getD_step_eq (w:= W.getD r []) (g:= g)
    rw [hl _ (row_of_lt h)] at this
    rw [this,(hz r).1 (hN ▸ h)]
  · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W: List (List Bool)} {L: ℕ} (hl: ∀ w ∈ W,w.length = L)
    (hN: W.length = NM) (av: Finset ℕ) (hinv: ∀ i,Qq27 Qq18 av (beh W i))
    (g: Gate) (hg: okGateN g) :
    ∃ z,(Qq27 Qq18 av z ∨ (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ z ∈ bopM Qq18 a b) ∨
        (∃ a ∈ av,z ∈ uopM Qq18 a)) ∧
      beh (W.map (fun w=> step w g)) L = z:= by
  obtain ⟨op,inputs⟩:= g
  obtain ⟨hop,hlen⟩:= hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi:= beh_ltNM hN
  have hmk: ∀ r,NM ≤ r → Qq18.testBit r = false:= fun r hr=> by rw [testBit_CELL]; simp; omega
  have hmk': ∀ r,r < NM → Qq18.testBit r = true:= fun r hr=> by rw [testBit_CELL]; simp; omega
  match inputs,hlen with
  | [],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨Qq18,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr=> by simp [hmk' r hr,GateOp.eval],hmk r⟩
    · refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _=> by simp [GateOp.eval],fun _=> by simp⟩
    · refine ⟨Qq18,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr=> by simp [hmk' r hr,GateOp.eval],hmk r⟩
  | [i],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _=> by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _=> by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨Qq18 ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: Qq18 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: Qq18 ^^^ beh W i = Qq18
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr=> by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr=> by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | [i,j],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i &&& beh W j = Qq18
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1,Nat.and_comm,land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1,land_CELL (hi i)]; exact hinv i
              · by_cases he: beh W i = beh W j
                · left; rw [he,Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _=> by simp [beh_testBit,GateOp.eval],fun hr=> by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0: beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1: beh W i ||| beh W j = Qq18
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0,Nat.zero_or]; exact hinv j
            · rw [hi1,Nat.or_comm,lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0,Nat.or_zero]; exact hinv i
              · rw [hj1,lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he: beh W i = beh W j
                · left; rw [he,Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _=> by simp [beh_testBit,GateOp.eval],fun hr=> by simp [hi i r hr,hi j r hr]⟩
    · refine ⟨Qq18 ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0: Qq18 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1: Qq18 ^^^ beh W i = Qq18
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr=> by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr=> by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | _ :: _ :: _ :: _,h=> simp at h

def stepAll (gs: List Gate) (W: List (List Bool)): List (List Bool):=
  gs.foldl (fun W g=> W.map (fun w=> step w g)) W

theorem stepAll_eq (gs: List Gate) :
    ∀ W,stepAll gs W = W.map (fun w=> gs.foldl step w):= by
  induction gs with
  | nil=> intro W; simp [stepAll]
  | cons g gs ih=> intro W; show stepAll gs (W.map (fun w=> step w g)) = _; rw [ih,List.map_map]; rfl

theorem to_buildM (gs: List Gate) (hg: ∀ g ∈ gs,okGateN g)
    (ht0: Qq5 ≠ 0) (ht1: Qq5 ≠ Qq18) :
    ∀ (L: ℕ) (W: List (List Bool)) (av: Finset ℕ),(∀ w ∈ W,w.length = L) → W.length = NM →
      (∀ i,Qq27 Qq18 av (beh W i)) → ∀ o,beh (stepAll gs W) o = Qq5 →
      build (bopM Qq18) (uopM Qq18) Qq5 gs.length av:= by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z,hz,hbz⟩:= gate_stepM hl hN av hinv g (hg g (by simp))
    have hl': ∀ w ∈ W.map (fun w=> step w g),w.length = L + 1:= by
      intro w hw; obtain ⟨w0,hw0,rfl⟩:= List.mem_map.mp hw; simp [step,hl w0 hw0]
    have hN': (W.map (fun w=> step w g)).length = NM:= by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
    · have hinv': ∀ i,Qq27 Qq18 av (beh (W.map (fun w=> step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg'=> hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv': ∀ i,Qq27 Qq18 (insert z av) (beh (W.map (fun w=> step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
        ih (fun g hg'=> hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv': ∀ i,Qq27 Qq18 (insert z av) (beh (W.map (fun w=> step w g)) i):= by
        intro i; by_cases hi: i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a,ha,z,hz,
        ih (fun g hg'=> hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len: X_FULL.length = NM:= by decide +kernel
lemma hX_wlen: ∀ w ∈ X_FULL,w.length = 10:= by decide +kernel
lemma hTARGET_proper: Qq5 ≠ 0 ∧ Qq5 ≠ Qq18 ∧ Qq5 &&& Qq18 = Qq5:= by decide +kernel
lemma hINP_cov: (List.range 10).all (fun i =>
    let x:= beh X_FULL i
    Nat.beq x 0 || Nat.beq x Qq18 || (INP_ALL.map (fun u=> Nat.land u Qq18)).contains x) = true:= by decide +kernel
lemma hGOAL_eq: enc (allCells.map (fun p=> (23776879: ℕ).testBit (5 * p.1.val + p.2.val))) = Qq5:= by decide +kernel

def swapGateWord (i j w: Nat): Nat:=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k: Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k):= by
  by_cases eqij: i = j
  · subst j
    simp [swapGateWord]
  by_cases ki: k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [swapGateWord,if_pos h] using h
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.true_or]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  by_cases kj: k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h: w.testBit i = w.testBit j
    · simpa only [swapGateWord,if_pos h] using h.symm
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.or_true]
      cases a: w.testBit i <;> cases b: w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def Qq15: List (Nat × Nat) → Nat → Nat
  | [],w=> w
  | (i,j)::xs,w=> swapGateWord i j (Qq15 xs w)

def permGateIndex: List (Nat × Nat) → Equiv.Perm Nat
  | []=> Equiv.refl _
  | (i,j)::xs=> (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs: List (Nat × Nat)) (w k: Nat) :
    (Qq15 xs w).testBit k = w.testBit (permGateIndex xs k):= by
  induction xs generalizing k with
  | nil=> rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs: List (Nat × Nat)): Function.Injective (Qq15 xs):= by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩:= (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z: Nat=> z.testBit j) eq

theorem permGateWord_and (xs: List (Nat × Nat)) (a b: Nat) :
    Qq15 xs (a &&& b) = Qq15 xs a &&& Qq15 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_land]

theorem permGateWord_or (xs: List (Nat × Nat)) (a b: Nat) :
    Qq15 xs (a ||| b) = Qq15 xs a ||| Qq15 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_lor]

theorem permGateWord_xor (xs: List (Nat × Nat)) (a b: Nat) :
    Qq15 xs (a ^^^ b) = Qq15 xs a ^^^ Qq15 xs b:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_xor]

theorem permGateWord_zero (xs: List (Nat × Nat)): Qq15 xs 0 = 0:= by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs: List (Nat × Nat)) (m g: Nat) (k: Nat) (s: Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (Qq15 xs m)) (uopM (Qq15 xs m))
      (Qq15 xs g) k (s.image (Qq15 xs)):= by
  let f:= Qq15 xs
  have fi: Function.Injective f:= permGateWord_inj xs
  have z0: f 0 = 0:= permGateWord_zero xs
  have proper {x: Nat} (hn: x ≠ 0 ∧ x ≠ m): f x ≠ 0 ∧ f x ≠ f m:=
    ⟨fun eq=> hn.1 (fi (eq.trans z0.symm)),fun eq=> hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩:= Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        fun e=> ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩:= Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
        ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M: ℕ) (A: List ℕ): Finset ℕ:= (A.map (· &&& M)).toFinset.filter (fun w=> w ≠ 0 ∧ w ≠ M)

def Qq0 (M: ℕ) (A: List ℕ) (k: ℕ): Prop:=
  ¬ build (bopM M) (uopM M) (Qq5 &&& M) k (avMA M A)

def maskList: List ℕ → ℕ → List ℕ
  | [],_=> []
  | x :: xs,am=> if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am: ℕ): List ℕ:= maskList INP_ALL am

theorem subRefuteFrom_all {M k: ℕ} (h: Qq4 M k): Qq0 M INP_ALL k:= h

theorem subRefute_of_all {M k: ℕ} (h: Qq0 M INP_ALL k): Qq4 M k:= h

theorem avMA_mono {M: ℕ} {A A': List ℕ} (h: ∀ a ∈ A,a ∈ A'): avMA M A ⊆ avMA M A':= by
  intro x hx
  simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx ⊢
  obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:= hx
  exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩

theorem subRefuteFrom_mono' {M k: ℕ} {A A': List ℕ} (h: ∀ a ∈ A,a ∈ A')
    (h': Qq0 M A' k): Qq0 M A k:=
  fun hb=> h' (Qq26 hb (avMA_mono h))

theorem subRefuteFrom_mono {M k: ℕ} {A A': List ℕ} (h: A.all (fun a=> A'.contains a) = true)
    (h': Qq0 M A' k): Qq0 M A k:=
  subRefuteFrom_mono' (fun a ha=> List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L: List ℕ): ∀ (am a: ℕ),a ∈ maskList L am → a ∈ L:= by
  induction L with
  | nil=> intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am: ℕ) {M k: ℕ} (h: Qq4 M k): Qq0 M (inpA am) k:=
  subRefuteFrom_mono' (fun a ha=> maskList_sub INP_ALL am a ha) h

theorem ball_full (am: ℕ) {lanes: List (ℕ × ℕ)} (h: ∀ p ∈ lanes,Qq4 p.1 (p.2 - 1)) :
    ∀ p ∈ lanes,Qq0 p.1 (inpA am) (p.2 - 1):=
  fun p hp=> subRefuteFrom_of_full am (h p hp)

def Qq16 (M: ℕ) (A: List ℕ) (K: ℕ) (req: List ℕ): Prop:=
  ∀ (zs: List ℕ) (S: Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (Qq5 &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K: ℕ} {A: List ℕ} (h: Qq16 M A K []) :
    Qq0 M A K:= by
  intro hb
  obtain ⟨zs,hle,S,hS,hpor⟩:= exists_min_por hb
  exact h zs S hle hS (fun _ hr=> nomatch hr) hpor

theorem rootFree_split (w: ℕ) {M K: ℕ} {A A' req: List ℕ}
    (hA: A.all (fun a=> a == w || A'.contains a) = true)
    (h1: Qq16 M A' K req) (h2: Qq16 M A K (w :: req)): Qq16 M A K req:= by
  intro zs S hle hS hreq hpor
  by_cases hw: w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA:= hS hx
    simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hxA ⊢
    obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:= hxA
    refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩
    have hb:= List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M: ℕ) (req: List ℕ) (l: List W): Bool:=
  req.all (fun r=> (l.map W.tt).contains (Nat.land r M))

def Qq32 (M target: ℕ) (lanes: List (ℕ × ℕ)) (A: List ℕ): List W:=
  let pairs:= mkPairs M target (List.range NM)
  let raw:= (A.map (fun x=> Nat.land x M)).filter (fun y=> !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K: ℕ) (lanes: List (ℕ × ℕ)) (inpw: List W)
    (A: List ℕ): Bool:=
  let pairs:= mkPairs M target (List.range NM)
  Nat.beq (Nat.land M Qq18) M &&
  Nat.beq target (Nat.land Qq5 M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (Qq10 lanes.length) &&
  Nat.beq binit (Qq13 K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p=> Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Qq5 p.1) 0 && !Nat.beq (Nat.land Qq5 p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x=> let y:= Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w=> (A.map (fun x=> Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)} {inpw: List W}
    {A req: List ℕ}
    (hchk: checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL: ∀ p ∈ lanes,Qq0 p.1 A (p.2 - 1))
    (hRoots: ((inpw.sublists.filter (fun l=> reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq16 M A K req:= by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:= hchk
  have ht0: target ≠ 0:= fun he=> by simp [he] at ht0_b
  have ht1: target ≠ M:= fun he=> by simp [he] at ht1_b
  let pairs:= mkPairs M target (List.range NM)
  have hpairs: ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false:= valid_mkPairs M target (List.range NM)
  have hL_props: ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A):= by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:= hL_chk p hp
    have htp_eq: target &&& p.1 = Qq5 &&& p.1:= by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd: ∀ p ∈ lanes,1 ≤ p.2 ∧ p.2 ≤ 17 + K:= by
    intro p hp
    have hc:= hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l:= inpw.filter (fun w=> decide (w.tt ∈ S))
  have hl_sub: l ∈ inpw.sublists:= List.mem_sublists.mpr List.filter_sublist
  have hl_nd: (l.map W.tt).Nodup:= by
    have hsubl: (l.map W.tt).Sublist (inpw.map W.tt):= List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l: ∀ w ∈ l,WWF M pairs lanes w:= fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs: (l.map W.tt).toFinset = S:= by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av:= hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩:= List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor': livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset:= hl_fs ▸ hpor
  have htr':= Qq22 hpor'
  have hcard_l: l.length ≤ K + 1:= by
    have:= liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi:= packedBInit_props K lanes (by omega)
    (fun p hp=> ⟨(hL_bnd p hp).1,by have:= (hL_bnd p hp).2; omega⟩)
  have hsc:= sumC_props hwf_l (by omega)
  have hsub_bi:= Qq20 lanes.length (Qq13 K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx=> by
    have hmem: lanes.getD idx (0,0) ∈ lanes:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have:= hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:= (hsc.2 idx hidx).2; omega)
  have hinv_l: LaneInv (fun M'=> avMA M' A) lanes K (binit - sumC l) l:= by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx=> ?_⟩
    have hmem: lanes.getD idx (0,0) ∈ lanes:= by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp:= hL_props _ hmem
    have hlb:= hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl:= (hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw: w ∈ inpw:= (List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩:= List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm: w.tt &&& (lanes.getD idx (0,0)).1 = u &&& (lanes.getD idx (0,0)).1:= by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0: u &&& (lanes.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1: u &&& (lanes.getD idx (0,0)).1 = (lanes.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l: (binit - sumC l) &&& guard = guard:= by
    rw [hguard]
    exact laneInv_guard (avM_fn:= fun M'=> avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne: l.isEmpty = false:= by
    cases hl: l
    · exfalso
      have h1:= ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos: 0 < pairs.length:= by
        have hpos: ∃ b < NM,M.testBit b = true ∧ target.testBit b = true:= by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n=> n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg: ∃ b < NM,M.testBit b = true ∧ target.testBit b = false:= by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb': b < NM
          · by_cases hMb: M.testBit b = true
            · have htb: target.testBit b = true:= by
                cases h: target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0: M.testBit b = false:= Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb: M.testBit b = false:= by
              have:= congrArg (fun n=> n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩:= hpos
        obtain ⟨q,hq1,hq2,hq3⟩:= hneg
        have hmem: (p,q) ∈ pairs:= by
          simp only [pairs,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow: 1 < 2 ^ pairs.length:= Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok: okRoot m60 guard binit K l = true:= by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen: Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l: reqIn M req l = true:= by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS:= hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root: l ∈ inpw.sublists.filter (fun l=> reqIn M req l && okRoot m60 guard binit K l):=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  have h1:= noptF_complete (avM_fn:= fun M'=> avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal,← hm60,← hguard] at h1
  have h2:= List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M: ℕ) (p: List W → Bool) (L: List (List W)) :
    L.filter (fun l=> reqIn M [] l && p l) = L.filter p:= by
  have h: (fun l=> reqIn M [] l && p l) = p:= by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)} {inpw: List W}
    {A: List ℕ}
    (hchk: checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL: ∀ p ∈ lanes,Qq0 p.1 A (p.2 - 1))
    (hRoots: ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq0 M A K:= by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req:= []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem Qq11 (xs: List (ℕ × ℕ)) {M M' k: ℕ} {A A': List ℕ}
    (hM: Qq15 xs M = M')
    (hT: Qq15 xs (Qq5 &&& M) = Qq5 &&& M')
    (hA: (avMA M A).image (Qq15 xs) = avMA M' A')
    (h: Qq0 M' A' k): Qq0 M A k:= by
  intro hb
  have hb':= permGateWord_build xs M (Qq5 &&& M) k (avMA M A) hb
  rw [hM,hT,hA] at hb'
  exact h hb'

theorem Qq35 {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)} {inpw: List W}
    (hchk: Qq25 M target ngoal m60 guard binit K lanes inpw = true)
    (hL: ∀ p ∈ lanes,Qq4 p.1 (p.2 - 1))
    (hRoots: ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq4 M K:=
  prove_submatA (A:= INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K: ℕ) (lanes: List (ℕ × ℕ)): Bool:=
  let pairs:= mkPairs M target (List.range NM)
  Nat.beq (Nat.land M Qq18) M &&
  Nat.beq target (Nat.land Qq5 M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (Qq10 lanes.length) &&
  Nat.beq binit (Qq13 K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p=> Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Qq5 p.1) 0 && !Nat.beq (Nat.land Qq5 p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K: ℕ) (lanes: List (ℕ × ℕ)) (inpw: List W)
    (A: List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x=> let y:= Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w=> (A.map (fun x=> Nat.land x M)).contains w.tt)):= rfl

theorem dedupNat_mem: ∀ (xs acc: List ℕ) (y: ℕ),y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc:= by
  intro xs
  induction xs with
  | nil=> intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc: acc.contains x = true
    · have hx: x ∈ acc:= List.contains_iff_mem.mp hc
      rw [dedupNat,if_pos hc,ih,List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat,if_neg hc,ih,List.mem_cons,List.mem_cons]
      tauto

theorem dedupNat_nodup: ∀ (xs acc: List ℕ),acc.Nodup → (dedupNat xs acc).Nodup:= by
  intro xs
  induction xs with
  | nil=> intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc: acc.contains x = true
    · rw [dedupNat,if_pos hc]; exact ih acc h
    · rw [dedupNat,if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx=> hc (List.contains_iff_mem.mpr hx),h⟩)

theorem mkW_tt (pairs lanes: List (ℕ × ℕ)) (w: ℕ): (mkW pairs lanes w).tt = w:= rfl

theorem map_tt_mkW (pairs lanes: List (ℕ × ℕ)) :
    ∀ L: List ℕ,(L.map (mkW pairs lanes)).map W.tt = L:= by
  intro L
  induction L with
  | nil=> rfl
  | cons x L ih=> simp only [List.map_cons,ih,mkW_tt]

theorem mkInpwA_tt (M target: ℕ) (lanes: List (ℕ × ℕ)) (A: List ℕ) :
    (Qq32 M target lanes A).map W.tt =
      dedupNat ((A.map (fun x=> Nat.land x M)).filter (fun y=> !Nat.beq y 0 && !Nat.beq y M)) []:=
  map_tt_mkW _ _ _

theorem checkW_mkW {M: ℕ} {pairs lanes: List (ℕ × ℕ)} {y: ℕ} (hy: Nat.land y M = y)
    (h0: Nat.beq y 0 = false) (h1: Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true:= by
  have e: checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))):= rfl
  rw [e,hy,h0,h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target: ℕ} {lanes: List (ℕ × ℕ)} {A: List ℕ} {w: W}
    (hw: w ∈ Qq32 M target lanes A) :
    ∃ x ∈ A,w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false:= by
  simp only [Qq32,List.mem_map] at hw
  obtain ⟨y,hy,rfl⟩:= hw
  have h:= (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:= h
  exact ⟨x,hx,rfl,h0,h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)} {A: List ℕ}
    (h: checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (Qq32 M target lanes A) A = true:= by
  rw [checkNodeA_eqS,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩:= mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((Qq32 M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0: Nat.beq (Nat.land x M) 0
    · cases h1: Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x,hx,rfl,_,_⟩:= mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)}
    (hchk: checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL: ∀ p ∈ lanes,Qq4 p.1 (p.2 - 1))
    (hRoots: (((Qq32 M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq4 M K:=
  prove_submatA (A:= INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)} {A: List ℕ}
    (hchk: checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL: ∀ p ∈ lanes,Qq0 p.1 A (p.2 - 1))
    (hRoots: (((Qq32 M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq0 M A K:=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K: ℕ} {lanes: List (ℕ × ℕ)}
    {A req: List ℕ}
    (hchk: checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL: ∀ p ∈ lanes,Qq0 p.1 A (p.2 - 1))
    (hRoots: (((Qq32 M target lanes A).sublists.filter
      (fun l=> reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l=> (⟨0,Nat.sub binit (sumC l),l⟩: St))).all
      (fun (s: St)=> !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Qq16 M A K req:=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α: Type} {P: α → Prop} {a: α} {l: List α} (ha: P a) (hl: ∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x:= Qq2 ha hl

theorem rootFree_of_subRefuteFrom {M K: ℕ} {A: List ℕ} (req: List ℕ) (h: Qq0 M A K) :
    Qq16 M A K req:= by
  intro zs S hle hS _ hpor
  exact h (Qq26 (build_mono (liveTrace_to_build (Qq22 hpor)) hle) hS)


end CircP
end PEqualNP.Outside.V_meta_124005__k12_aux
namespace PEqualNP.Outside.V_meta_124005__k12_aux

def witness12: PEqualNP.CircuitLowerBounds.Circuit:= ⟨[
  ⟨.or,[1,2]⟩,⟨.not,[0]⟩,⟨.and,[0,9]⟩,⟨.and,[11,8]⟩,⟨.and,[10,7]⟩,
  ⟨.and,[3,6]⟩,⟨.and,[4,5]⟩,⟨.or,[12,13]⟩,⟨.or,[14,15]⟩,
  ⟨.or,[16,17]⟩,⟨.or,[18,19]⟩,⟨.not,[20]⟩],21⟩

lemma upper12: ∃ C: PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 12 ∧
    PEqualNP.Represents.Represents (fun (i j: Fin 5)=> Nat.testBit 23776879 (5 * i.val + j.val)) C:= by
  refine ⟨witness12,?_,by decide +kernel,by decide,by decide +kernel⟩
  intro g hg
  simp only [witness12,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124005__k12_aux
namespace PEqualNP.Outside.V_meta_124005__k12_aux.SoloOrd
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
lemma Qq3 {M k: ℕ} {A B: List ℕ} (hb: Qq0 M B k) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (Qq26 ha h)
theorem Qq14 {M m K t: ℕ} {A req: List ℕ}
    (hb: Qq0 m A t) (hs: m &&& M = m)
    (h0: Qq5 &&& m ≠ 0) (h1: Qq5 &&& m ≠ m)
    (hc: K ≤ (((req.map (· &&& M)).toFinset).filter (fun w=> Qq17 m w = true)).card + t) :
    Qq16 M A K req:= by
  intro zs S hlen hsub hreq hpor
  have hmem: (req.map (· &&& M)).toFinset ⊆ S:= by
    intro x hx
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hreq w hw
  have hf:= Finset.card_le_card (Finset.filter_subset_filter (p:= (fun w=> Qq17 m w = true)) hmem)
  have hav: ∀ w ∈ S,Qq27 m (avMA m A) (w &&& m):= by
    intro w hw
    have h:= hsub hw
    obtain ⟨⟨v,hv,rfl⟩,_⟩:= (show (∃ v ∈ A,v &&& M = w) ∧ _ from by simpa [avMA] using h)
    rw [Nat.and_assoc,Nat.and_comm M m,hs]
    by_cases h: v &&& m = 0
    · exact Or.inl h
    by_cases h': v &&& m = m
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),h,h'⟩))
  have he: (Qq5 &&& M) &&& m = Qq5 &&& m:= by rw [Nat.and_assoc,Nat.and_comm M m,hs]
  obtain ⟨b,hb',ht⟩:= liveTrace_proj_submat hs (he ▸ h0) (he ▸ h1) zs _ (avMA m A) (Qq22 hpor) hav
  rw [he] at ht
  exact hb (build_mono ht (by omega))


lemma required (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1))
    (hv: (((Qq32 M (Qq5 &&& M) L A).sublists.filter (fun l=> reqIn M A l && okRoot (2^n-1) (Qq10 L.length) (Qq13 k L) k l)).map (fun l=> (⟨0,Qq13 k L - sumC l,l⟩: St))).all (pass M n k L) = true): Qq16 M A k A:= prove_rootFreeS hc hp hv
lemma Qq9 {M k t: ℕ} {A B: List ℕ} (hb: Qq0 M B t) (hk: k ≤ t) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (build_mono (Qq26 ha h) hk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 24600 (inpA 773) 2:= cert 24600 4 2 [] (inpA 773) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 3244032 (inpA 120) 2:= cert 3244032 4 2 [] (inpA 120) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 589842 (inpA 585) 2:= cert 589842 4 2 [] (inpA 585) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 26 (inpA 833) 0:= cert 26 2 0 [] (inpA 833) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 540688 (inpA 525) 0:= cert 540688 2 0 [] (inpA 525) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 878618 (inpA 845) 5:= cert 878618 20 5 [(24600,3),(589842,3),(26,1),(540688,1)] (inpA 845) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 845) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 845) f2 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 845) f3 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 845) f4 (by decide +kernel)) Qq6)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 1081345 (inpA 57) 0:= cert 1081345 2 0 [] (inpA 57) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 20545555 (inpA 633) 5:= cert 20545555 18 5 [(17825809,3),(3244032,3),(1081345,1)] (inpA 633) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 633) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 17825809) (A:= inpA 561) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 585) (k:= 2) f2 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 633) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 633) f6 (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 25625 (inpA 805) 3:= cert 25625 8 3 [] (inpA 805) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9: Qq0 622611 (inpA 617) 3:= cert 622611 8 3 [] (inpA 617) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f10: Qq0 844825 (inpA 813) 4:= cert 844825 18 4 [] (inpA 813) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f11: Qq0 11264 (inpA 356) 0:= cert 11264 2 0 [] (inpA 356) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f12: Qq0 25600 (inpA 804) 0:= cert 25600 2 0 [] (inpA 804) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f13: Qq0 622592 (inpA 616) 0:= cert 622592 2 0 [] (inpA 616) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f14: Qq0 912411 (inpA 877) 6:= cert 912411 32 6 [(878618,6),(25625,4),(622611,4),(819225,4),(844825,5),(11264,1),(25600,1),(622592,1)] (inpA 877) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 877) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f8 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f9 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 819225) (A:= inpA 809) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 805) (k:= 3) f8 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f10 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f11 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f12 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 877) f13 (by decide +kernel)) Qq6)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f15: Qq0 3247104 (inpA 124) 3:= cert 3247104 8 3 [] (inpA 124) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f16: Qq0 11906048 (inpA 380) 4:= cert 11906048 20 4 [] (inpA 380) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f17: Qq0 608274 (inpA 589) 3:= cert 608274 8 3 [] (inpA 589) (by decide +kernel) Qq6 (by decide +kernel)
abbrev L18: List (Nat × Nat):= [(24600,3),(3244032,3),(878618,6),(26240025,6),(20545555,6),(27033625,6),(28114970,6),(912411,7),(28339227,7),(3247104,4),(11906048,5),(608274,4),(17843217,4)]
abbrev G18:= Qq10 L18.length
abbrev B18:= Qq13 8 L18
abbrev N18:= 2^60-1
abbrev R18: List St:= (((Qq32 29223963 (Qq5 &&& 29223963) L18 (inpA 893)).sublists.filter (okRoot N18 G18 B18 8)).map fun l=> ⟨0,B18-sumC l,l⟩)
abbrev P18 (k: ℕ) (s: St):= !noptF 29223963 (Qq5 &&& 29223963) (29223963 ^^^ (Qq5 &&& 29223963)) N18 G18 k s.ls s.pz s.ws
abbrev K18 (k: ℕ):= kidsL 29223963 N18 G18 k
abbrev D18r0: List St:= (R18.take 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u18r0: D18r0.all (P18 8) = true:= by decide +kernel
abbrev D18r1: List St:= ((R18.drop 11).take 5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u18r1: D18r1.all (P18 8) = true:= by decide +kernel
abbrev D18r2: List St:= (R18.drop 16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u18r2: D18r2.all (P18 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z18: R18.all (P18 8) = true:= (Qq7 R18 (P18 8) 11 u18r0 (Qq1 R18 (P18 8) 11 5 u18r1 u18r2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f18: Qq0 29223963 (inpA 893) 8:= cert 29223963 60 8 [(24600,3),(3244032,3),(878618,6),(26240025,6),(20545555,6),(27033625,6),(28114970,6),(912411,7),(28339227,7),(3247104,4),(11906048,5),(608274,4),(17843217,4)] (inpA 893) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 893) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 26240025) (A:= inpA 821) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f7 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 27033625) (A:= inpA 825) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) (Qq11 [(0,2),(5,7),(10,22),(11,21),(12,20),(13,23),(14,24),(15,17)] (M:= 28114970) (A:= inpA 857) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f14 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 28339227) (A:= inpA 885) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 877) (k:= 6) f14 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f15 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f16 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) f17 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 893) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 17843217) (A:= inpA 565) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 589) (k:= 3) f17 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6))))))))))))) z18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f19: Qq0 1082368 (inpA 60) 0:= cert 1082368 2 0 [] (inpA 60) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f20: Qq0 7576576 (inpA 252) 5:= cert 7576576 18 5 [(5248000,3),(3244032,3),(1082368,1)] (inpA 252) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 252) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 5248000) (A:= inpA 180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 120) (k:= 2) f1 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 252) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 252) f19 (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f21: Qq0 473088 (inpA 460) 2:= cert 473088 8 2 [] (inpA 460) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f22: Qq0 16235520 (inpA 508) 6:= cert 16235520 36 6 [(7576576,6),(15153152,5),(473088,3),(13644800,3),(11894784,3),(11264,1),(425984,1),(14680064,1)] (inpA 508) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 508) f20 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 15153152) (A:= inpA 476) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 380) (k:= 4) f16 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) f21 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 13644800) (A:= inpA 436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 460) (k:= 2) f21 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 11894784) (A:= inpA 376) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 460) (k:= 2) f21 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) f11 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 425984) (A:= inpA 424) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 356) (k:= 0) f11 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 508) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 14680064) (A:= inpA 464) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 356) (k:= 0) f11 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f23: Qq0 202758 (inpA 205) 3:= cert 202758 8 3 [] (inpA 205) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f24: Qq0 11906059 (inpA 381) 5:= cert 11906059 35 5 [] (inpA 381) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f25: Qq0 16235535 (inpA 509) 7:= cert 16235535 60 7 [(16235520,7),(202758,4),(5248005,4),(3244035,4),(11906059,6),(14070797,6),(15153166,6)] (inpA 509) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 509) f22 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) f23 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 5248005) (A:= inpA 181) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 205) (k:= 3) f23 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 3244035) (A:= inpA 121) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 205) (k:= 3) f23 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) f24 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 14070797) (A:= inpA 445) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 381) (k:= 5) f24 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 509) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 15153166) (A:= inpA 477) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 381) (k:= 5) f24 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6))))))) (by decide +kernel)
abbrev L26: List (Nat × Nat):= [(29223963,9),(7576576,6),(31388701,9),(32471070,9),(20545555,6),(878618,6),(22041621,6),(27033625,6),(16235520,7),(743446,6),(26240025,6),(946204,6),(16235535,8)]
abbrev G26:= Qq10 L26.length
abbrev B26:= Qq13 10 L26
abbrev N26:= 2^91-1
abbrev R26: List St:= (((Qq32 33553439 (Qq5 &&& 33553439) L26 (inpA 1021)).sublists.filter (fun l=> reqIn 33553439 (inpA 1021) l && okRoot N26 G26 B26 10 l)).map fun l=> ⟨0,B26-sumC l,l⟩)
abbrev P26 (k: ℕ) (s: St):= !noptF 33553439 (Qq5 &&& 33553439) (33553439 ^^^ (Qq5 &&& 33553439)) N26 G26 k s.ls s.pz s.ws
abbrev K26 (k: ℕ):= kidsL 33553439 N26 G26 k
abbrev D26r0: List St:= R26
abbrev J26r0:= D26r0.flatMap (K26 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c0: (J26r0.take 4).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c1: ((J26r0.drop 4).take 3).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c2: ((J26r0.drop 7).take 5).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c3: ((J26r0.drop 12).take 1).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c4: ((J26r0.drop 13).take 1).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c5: ((J26r0.drop 14).take 4).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c6: ((J26r0.drop 18).take 4).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c7: ((J26r0.drop 22).take 2).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c8: ((J26r0.drop 24).take 1).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c9: ((J26r0.drop 25).take 6).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c10: ((J26r0.drop 31).take 7).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c11: ((J26r0.drop 38).take 1).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c12: ((J26r0.drop 39).take 4).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c13: ((J26r0.drop 43).take 19).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v26r0c14: (J26r0.drop 62).all (P26 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u26r0: D26r0.all (P26 10) = true:= Qq23 33553439 (Qq5 &&& 33553439) (33553439 ^^^ (Qq5 &&& 33553439)) N26 G26 7 D26r0 (by decide +kernel) (Qq7 J26r0 (P26 9) 4 v26r0c0 (Qq1 J26r0 (P26 9) 4 3 v26r0c1 (Qq1 J26r0 (P26 9) 7 5 v26r0c2 (Qq1 J26r0 (P26 9) 12 1 v26r0c3 (Qq1 J26r0 (P26 9) 13 1 v26r0c4 (Qq1 J26r0 (P26 9) 14 4 v26r0c5 (Qq1 J26r0 (P26 9) 18 4 v26r0c6 (Qq1 J26r0 (P26 9) 22 2 v26r0c7 (Qq1 J26r0 (P26 9) 24 1 v26r0c8 (Qq1 J26r0 (P26 9) 25 6 v26r0c9 (Qq1 J26r0 (P26 9) 31 7 v26r0c10 (Qq1 J26r0 (P26 9) 38 1 v26r0c11 (Qq1 J26r0 (P26 9) 39 4 v26r0c12 (Qq1 J26r0 (P26 9) 43 19 v26r0c13 v26r0c14))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26: R26.all (P26 10) = true:= u26r0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f26: Qq16 33553439 (inpA 1021) 10 (inpA 1021):= required 33553439 91 10 [(29223963,9),(7576576,6),(31388701,9),(32471070,9),(20545555,6),(878618,6),(22041621,6),(27033625,6),(16235520,7),(743446,6),(26240025,6),(946204,6),(16235535,8)] (inpA 1021) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 1021) f18 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) f20 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 31388701) (A:= inpA 957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 893) (k:= 8) f18 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 32471070) (A:= inpA 989) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 893) (k:= 8) f18 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) f7 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 22041621) (A:= inpA 693) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 633) (k:= 5) f7 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 27033625) (A:= inpA 825) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) f22 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 743446) (A:= inpA 717) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 633) (k:= 5) f7 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 26240025) (A:= inpA 821) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 946204) (A:= inpA 909) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 845) (k:= 5) f5 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 1021) f25 (by decide +kernel)) Qq6))))))))))))) z26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f27: Qq0 20500 (inpA 644) 3:= cert 20500 4 3 [] (inpA 644) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f28: Qq0 786456 (inpA 776) 3:= cert 786456 4 3 [] (inpA 776) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f29: Qq0 878618 (inpA 844) 6:= cert 878618 20 6 [(589842,4),(786456,4)] (inpA 844) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 844) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 589842) (A:= inpA 584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 644) (k:= 3) f27 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 844) f28 (by decide +kernel)) Qq6)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f30: Qq0 22550 (inpA 708) 4:= cert 22550 8 4 [] (inpA 708) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f31: Qq0 473102 (inpA 460) 4:= cert 473102 20 4 [] (inpA 460) (by decide +kernel) Qq6 (by decide +kernel)
abbrev L32: List (Nat × Nat):= [(20500,4),(878618,7),(946204,7),(589842,4),(24600,4),(786456,4),(22550,5),(720918,5),(202758,4),(473102,5)]
abbrev G32:= Qq10 L32.length
abbrev B32:= Qq13 8 L32
abbrev N32:= 2^35-1
abbrev R32: List St:= (((Qq32 1013790 (Qq5 &&& 1013790) L32 (inpA 972)).sublists.filter (okRoot N32 G32 B32 8)).map fun l=> ⟨0,B32-sumC l,l⟩)
abbrev P32 (k: ℕ) (s: St):= !noptF 1013790 (Qq5 &&& 1013790) (1013790 ^^^ (Qq5 &&& 1013790)) N32 G32 k s.ls s.pz s.ws
abbrev K32 (k: ℕ):= kidsL 1013790 N32 G32 k
abbrev D32r0: List St:= (R32.take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u32r0: D32r0.all (P32 8) = true:= by decide +kernel
abbrev D32r1: List St:= ((R32.drop 2).take 2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u32r1: D32r1.all (P32 8) = true:= by decide +kernel
abbrev D32r2: List St:= (R32.drop 4)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u32r2: D32r2.all (P32 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z32: R32.all (P32 8) = true:= (Qq7 R32 (P32 8) 2 u32r0 (Qq1 R32 (P32 8) 2 2 u32r1 u32r2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f32: Qq0 1013790 (inpA 972) 8:= cert 1013790 35 8 [(20500,4),(878618,7),(946204,7),(589842,4),(24600,4),(786456,4),(22550,5),(720918,5),(202758,4),(473102,5)] (inpA 972) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 972) f27 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) f29 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 946204) (A:= inpA 908) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 844) (k:= 6) f29 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 589842) (A:= inpA 584) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 644) (k:= 3) f27 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 24600) (A:= inpA 772) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 776) (k:= 3) f28 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) f28 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) f30 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 720918) (A:= inpA 712) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 708) (k:= 4) f30 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) f23 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 972) f31 (by decide +kernel)) Qq6)))))))))) z32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f33: Qq0 20500 (inpA 641) 3:= cert 20500 4 3 [] (inpA 641) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f34: Qq0 202752 (inpA 200) 3:= cert 202752 4 3 [] (inpA 200) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f35: Qq0 21525 (inpA 673) 4:= cert 21525 8 4 [] (inpA 673) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f36: Qq0 236544 (inpA 232) 4:= cert 236544 8 4 [] (inpA 232) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f37: Qq0 743424 (inpA 712) 4:= cert 743424 8 4 [] (inpA 712) (by decide +kernel) Qq6 (by decide +kernel)
abbrev L38: List (Nat × Nat):= [(20500,4),(202752,4),(5248000,4),(21525,5),(22550,5),(236544,5),(743424,5),(22041600,5),(7347200,5)]
abbrev G38:= Qq10 L38.length
abbrev B38:= Qq13 9 L38
abbrev N38:= 2^48-1
abbrev R38: List St:= (((Qq32 24894487 (Qq5 &&& 24894487) L38 (inpA 761)).sublists.filter (okRoot N38 G38 B38 9)).map fun l=> ⟨0,B38-sumC l,l⟩)
abbrev P38 (k: ℕ) (s: St):= !noptF 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 k s.ls s.pz s.ws
abbrev K38 (k: ℕ):= kidsL 24894487 N38 G38 k
abbrev D38r0: List St:= (R38.take 1)
abbrev J38r0:= D38r0.flatMap (K38 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r0c0: (J38r0.take 9).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r0c1: ((J38r0.drop 9).take 5).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r0c2: (J38r0.drop 14).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38r0: D38r0.all (P38 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 6 D38r0 (by decide +kernel) (Qq7 J38r0 (P38 8) 9 v38r0c0 (Qq1 J38r0 (P38 8) 9 5 v38r0c1 v38r0c2))
abbrev D38r1: List St:= ((R38.drop 1).take 1)
abbrev J38r1:= D38r1.flatMap (K38 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r1c0: (J38r1.take 7).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r1c1: ((J38r1.drop 7).take 5).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r1c2: ((J38r1.drop 12).take 7).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r1c3: (J38r1.drop 19).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38r1: D38r1.all (P38 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 6 D38r1 (by decide +kernel) (Qq7 J38r1 (P38 8) 7 v38r1c0 (Qq1 J38r1 (P38 8) 7 5 v38r1c1 (Qq1 J38r1 (P38 8) 12 7 v38r1c2 v38r1c3)))
abbrev D38r2: List St:= ((R38.drop 2).take 1)
abbrev J38r2:= D38r2.flatMap (K38 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r2c0: (J38r2.take 4).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r2c1: ((J38r2.drop 4).take 7).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r2c2: ((J38r2.drop 11).take 20).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r2c3: (J38r2.drop 31).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38r2: D38r2.all (P38 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 6 D38r2 (by decide +kernel) (Qq7 J38r2 (P38 8) 4 v38r2c0 (Qq1 J38r2 (P38 8) 4 7 v38r2c1 (Qq1 J38r2 (P38 8) 11 20 v38r2c2 v38r2c3)))
abbrev D38r3: List St:= ((R38.drop 3).take 1)
abbrev J38r3:= D38r3.flatMap (K38 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r3c0: (J38r3.take 6).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r3c1: ((J38r3.drop 6).take 15).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r3c2: (J38r3.drop 21).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38r3: D38r3.all (P38 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 6 D38r3 (by decide +kernel) (Qq7 J38r3 (P38 8) 6 v38r3c0 (Qq1 J38r3 (P38 8) 6 15 v38r3c1 v38r3c2))
abbrev D38r4: List St:= (R38.drop 4)
abbrev J38r4:= D38r4.flatMap (K38 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r4c0: (J38r4.take 7).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r4c1: ((J38r4.drop 7).take 7).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r4c2: ((J38r4.drop 14).take 13).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v38r4c3: (J38r4.drop 27).all (P38 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38r4: D38r4.all (P38 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N38 G38 6 D38r4 (by decide +kernel) (Qq7 J38r4 (P38 8) 7 v38r4c0 (Qq1 J38r4 (P38 8) 7 7 v38r4c1 (Qq1 J38r4 (P38 8) 14 13 v38r4c2 v38r4c3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38: R38.all (P38 9) = true:= (Qq7 R38 (P38 9) 1 u38r0 (Qq1 R38 (P38 9) 1 1 u38r1 (Qq1 R38 (P38 9) 2 1 u38r2 (Qq1 R38 (P38 9) 3 1 u38r3 u38r4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f38: Qq0 24894487 (inpA 761) 9:= cert 24894487 48 9 [(20500,4),(202752,4),(5248000,4),(21525,5),(22550,5),(236544,5),(743424,5),(22041600,5),(7347200,5)] (inpA 761) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 761) f33 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f34 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 5248000) (A:= inpA 176) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 200) (k:= 3) f34 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f35 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 22550) (A:= inpA 705) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 673) (k:= 4) f35 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f36 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f37 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 22041600) (A:= inpA 688) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 712) (k:= 4) f37 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 7347200) (A:= inpA 240) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 232) (k:= 4) f36 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6))))))))) z38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f39: Qq0 17825809 (inpA 529) 3:= cert 17825809 4 3 [] (inpA 529) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f40: Qq0 5248000 (inpA 148) 3:= cert 5248000 4 3 [] (inpA 148) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f41: Qq0 5411840 (inpA 156) 4:= cert 5411840 8 4 [] (inpA 156) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f42: Qq0 18382865 (inpA 537) 4:= cert 18382865 8 4 [] (inpA 537) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f43: Qq0 3244035 (inpA 89) 4:= cert 3244035 8 4 [] (inpA 89) (by decide +kernel) Qq6 (by decide +kernel)
abbrev L44: List (Nat × Nat):= [(17825809,4),(5248000,4),(3244032,4),(5411840,5),(3247104,5),(18382865,5),(3244035,5),(5248005,5),(17843217,5)]
abbrev G44:= Qq10 L44.length
abbrev B44:= Qq13 9 L44
abbrev N44:= 2^48-1
abbrev R44: List St:= (((Qq32 24894487 (Qq5 &&& 24894487) L44 (inpA 733)).sublists.filter (okRoot N44 G44 B44 9)).map fun l=> ⟨0,B44-sumC l,l⟩)
abbrev P44 (k: ℕ) (s: St):= !noptF 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 k s.ls s.pz s.ws
abbrev K44 (k: ℕ):= kidsL 24894487 N44 G44 k
abbrev D44r0: List St:= (R44.take 1)
abbrev J44r0:= D44r0.flatMap (K44 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r0c0: (J44r0.take 7).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r0c1: ((J44r0.drop 7).take 5).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r0c2: ((J44r0.drop 12).take 9).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r0c3: (J44r0.drop 21).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44r0: D44r0.all (P44 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 6 D44r0 (by decide +kernel) (Qq7 J44r0 (P44 8) 7 v44r0c0 (Qq1 J44r0 (P44 8) 7 5 v44r0c1 (Qq1 J44r0 (P44 8) 12 9 v44r0c2 v44r0c3)))
abbrev D44r1: List St:= ((R44.drop 1).take 1)
abbrev J44r1:= D44r1.flatMap (K44 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r1c0: (J44r1.take 10).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r1c1: ((J44r1.drop 10).take 19).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r1c2: (J44r1.drop 29).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44r1: D44r1.all (P44 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 6 D44r1 (by decide +kernel) (Qq7 J44r1 (P44 8) 10 v44r1c0 (Qq1 J44r1 (P44 8) 10 19 v44r1c1 v44r1c2))
abbrev D44r2: List St:= ((R44.drop 2).take 1)
abbrev J44r2:= D44r2.flatMap (K44 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r2c0: (J44r2.take 9).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r2c1: ((J44r2.drop 9).take 17).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r2c2: (J44r2.drop 26).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44r2: D44r2.all (P44 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 6 D44r2 (by decide +kernel) (Qq7 J44r2 (P44 8) 9 v44r2c0 (Qq1 J44r2 (P44 8) 9 17 v44r2c1 v44r2c2))
abbrev D44r3: List St:= ((R44.drop 3).take 1)
abbrev J44r3:= D44r3.flatMap (K44 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r3c0: (J44r3.take 9).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r3c1: ((J44r3.drop 9).take 16).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r3c2: (J44r3.drop 25).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44r3: D44r3.all (P44 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 6 D44r3 (by decide +kernel) (Qq7 J44r3 (P44 8) 9 v44r3c0 (Qq1 J44r3 (P44 8) 9 16 v44r3c1 v44r3c2))
abbrev D44r4: List St:= (R44.drop 4)
abbrev J44r4:= D44r4.flatMap (K44 8)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r4c0: (J44r4.take 9).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r4c1: ((J44r4.drop 9).take 8).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r4c2: ((J44r4.drop 17).take 11).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v44r4c3: (J44r4.drop 28).all (P44 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44r4: D44r4.all (P44 9) = true:= Qq23 24894487 (Qq5 &&& 24894487) (24894487 ^^^ (Qq5 &&& 24894487)) N44 G44 6 D44r4 (by decide +kernel) (Qq7 J44r4 (P44 8) 9 v44r4c0 (Qq1 J44r4 (P44 8) 9 8 v44r4c1 (Qq1 J44r4 (P44 8) 17 11 v44r4c2 v44r4c3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z44: R44.all (P44 9) = true:= (Qq7 R44 (P44 9) 1 u44r0 (Qq1 R44 (P44 9) 1 1 u44r1 (Qq1 R44 (P44 9) 2 1 u44r2 (Qq1 R44 (P44 9) 3 1 u44r3 u44r4))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f44: Qq0 24894487 (inpA 733) 9:= cert 24894487 48 9 [(17825809,4),(5248000,4),(3244032,4),(5411840,5),(3247104,5),(18382865,5),(3244035,5),(5248005,5),(17843217,5)] (inpA 733) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 733) f39 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) f40 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 3244032) (A:= inpA 88) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 148) (k:= 3) f40 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) f41 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 3247104) (A:= inpA 92) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 156) (k:= 4) f41 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) f42 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) f43 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 5248005) (A:= inpA 149) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 89) (k:= 4) f43 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 733) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 17843217) (A:= inpA 533) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 537) (k:= 4) f42 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6))))))))) z44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f45: Qq0 786456 (inpA 521) 3:= cert 786456 4 3 [] (inpA 521) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f46: Qq0 11894795 (inpA 377) 3:= cert 11894795 20 3 [] (inpA 377) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f47: Qq0 29196315 (inpA 633) 7:= cert 29196315 35 7 [(786456,4),(25165848,4),(11894784,3),(11894795,4)] (inpA 633) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 633) f45 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 633) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 25165848) (A:= inpA 529) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 521) (k:= 3) f45 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 633) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 11894784) (A:= inpA 376) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 460) (k:= 2) f21 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 633) f46 (by decide +kernel)) Qq6)))) (by decide +kernel)
abbrev L48: List (Nat × Nat):= [(29196315,8),(1013790,8),(30438429,8),(16235520,7)]
abbrev G48:= Qq10 L48.length
abbrev B48:= Qq13 10 L48
abbrev N48:= 2^91-1
abbrev R48: List St:= (((Qq32 33553439 (Qq5 &&& 33553439) L48 (inpA 765)).sublists.filter (fun l=> reqIn 33553439 (inpA 765) l && okRoot N48 G48 B48 10 l)).map fun l=> ⟨0,B48-sumC l,l⟩)
abbrev P48 (k: ℕ) (s: St):= !noptF 33553439 (Qq5 &&& 33553439) (33553439 ^^^ (Qq5 &&& 33553439)) N48 G48 k s.ls s.pz s.ws
abbrev K48 (k: ℕ):= kidsL 33553439 N48 G48 k
abbrev D48r0: List St:= R48
abbrev J48r0:= D48r0.flatMap (K48 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v48r0c0: (J48r0.take 4).all (P48 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v48r0c1: ((J48r0.drop 4).take 3).all (P48 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v48r0c2: ((J48r0.drop 7).take 6).all (P48 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v48r0c3: (J48r0.drop 13).all (P48 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u48r0: D48r0.all (P48 10) = true:= Qq23 33553439 (Qq5 &&& 33553439) (33553439 ^^^ (Qq5 &&& 33553439)) N48 G48 7 D48r0 (by decide +kernel) (Qq7 J48r0 (P48 9) 4 v48r0c0 (Qq1 J48r0 (P48 9) 4 3 v48r0c1 (Qq1 J48r0 (P48 9) 7 6 v48r0c2 v48r0c3)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48: R48.all (P48 10) = true:= u48r0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f48: Qq16 33553439 (inpA 765) 10 (inpA 765):= required 33553439 91 10 [(29196315,8),(1013790,8),(30438429,8),(16235520,7)] (inpA 765) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 765) f47 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 765) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 1013790) (A:= inpA 717) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 633) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 765) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 30438429) (A:= inpA 693) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 633) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 765) f22 (by decide +kernel)) Qq6)))) z48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f49: Qq0 20500 (inpA 133) 3:= cert 20500 4 3 [] (inpA 133) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f50: Qq0 24600 (inpA 261) 3:= cert 24600 4 3 [] (inpA 261) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f51: Qq0 878618 (inpA 333) 6:= cert 878618 20 6 [(24600,4),(786456,4)] (inpA 333) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 333) f50 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 333) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 786456) (A:= inpA 265) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 261) (k:= 3) f50 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f52: Qq0 608274 (inpA 77) 4:= cert 608274 8 4 [] (inpA 77) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f53: Qq0 743424 (inpA 716) 3:= cert 743424 8 3 [] (inpA 716) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f54: Qq0 1013790 (inpA 461) 8:= cert 1013790 35 8 [(20500,4),(878618,7),(946204,7),(589842,4),(24600,4),(786456,4),(608274,5),(675860,5),(743424,4)] (inpA 461) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 461) f49 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) f51 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 946204) (A:= inpA 397) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 333) (k:= 6) f51 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 589842) (A:= inpA 73) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 133) (k:= 3) f49 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) f50 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 786456) (A:= inpA 265) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 261) (k:= 3) f50 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) f52 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 675860) (A:= inpA 141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 77) (k:= 4) f52 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 461) f53 (by decide +kernel)) Qq6))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f55: Qq0 29223963 (inpA 636) 9:= cert 29223963 60 9 [(29196315,9)] (inpA 636) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 636) (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 29196315) (A:= inpA 632) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 716) (k:= 8) f32 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f56: Qq0 473088 (inpA 200) 3:= cert 473088 8 3 [] (inpA 200) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f57: Qq0 337920 (inpA 72) 1:= cert 337920 3 1 [] (inpA 72) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f58: Qq0 16235520 (inpA 248) 7:= cert 16235520 36 7 [(473088,4),(13644800,4),(11906048,5),(337920,2),(9446400,2)] (inpA 248) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 248) f56 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 13644800) (A:= inpA 176) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 200) (k:= 3) f56 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) f16 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) f57 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 9446400) (A:= inpA 48) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 72) (k:= 1) f57 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f59: Qq16 33553439 (inpA 761) 10 (inpA 761):= required 33553439 91 10 [(16235520,8),(1013790,8),(30438429,8),(29223963,9)] (inpA 761) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 761) f58 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 1013790) (A:= inpA 713) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 625) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 30438429) (A:= inpA 689) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 625) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f18 (by decide +kernel)) Qq6)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f60: Qq16 33553439 (inpA 757) 10 (inpA 757):= required 33553439 91 10 [(16235520,8),(1013790,8),(29196315,8),(31388701,9)] (inpA 757) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 757) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 16235520) (A:= inpA 244) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 248) (k:= 7) f58 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 757) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 1013790) (A:= inpA 709) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 617) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 757) (Qq9 (A:= inpA 625) (k:= 7) f47 (by decide) (by decide +kernel)) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 757) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 31388701) (A:= inpA 957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 893) (k:= 8) f18 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f61: Qq16 33553439 (inpA 749) 10 (inpA 749):= required 33553439 91 10 [(16235520,8),(30438429,8),(29196315,8),(32471070,9)] (inpA 749) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 749) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 16235520) (A:= inpA 236) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 248) (k:= 7) f58 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 749) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 30438429) (A:= inpA 677) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 617) (k:= 7) f47 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 749) (Qq9 (A:= inpA 617) (k:= 7) f47 (by decide) (by decide +kernel)) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 749) (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 32471070) (A:= inpA 989) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 893) (k:= 8) f18 (by decide) (by decide +kernel))) (by decide +kernel)) Qq6)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f62: Qq0 878618 (inpA 332) 7:= cert 878618 20 7 [(24600,4),(589842,4),(786456,4)] (inpA 332) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 332) (Qq9 (A:= inpA 260) (k:= 3) f50 (by decide) (by decide +kernel)) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 332) (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 589842) (A:= inpA 72) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 132) (k:= 3) f49 (by decide) (by decide +kernel))) (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 332) (Qq9 (A:= inpA 264) (k:= 3) f28 (by decide) (by decide +kernel)) (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1021: Qq16 33553439 (inpA 1021) 10 (inpA 1021):= f26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1020: Qq16 33553439 (inpA 1020) 10 (inpA 1020):= Qq14 (A:= inpA 1020) (m:= 1013790) (Qq3 f32 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1017: Qq16 33553439 (inpA 1017) 10 (inpA 1017):= Qq14 (A:= inpA 1017) (m:= 24894487) (Qq3 f38 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1013: Qq16 33553439 (inpA 1013) 10 (inpA 1013):= Qq14 (A:= inpA 1013) (m:= 24894487) (Qq3 (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 24894487) (A:= inpA 757) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 761) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1005: Qq16 33553439 (inpA 1005) 10 (inpA 1005):= Qq14 (A:= inpA 1005) (m:= 24894487) (Qq3 (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 24894487) (A:= inpA 749) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 761) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c989: Qq16 33553439 (inpA 989) 10 (inpA 989):= Qq14 (A:= inpA 989) (m:= 24894487) (Qq3 f44 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c957: Qq16 33553439 (inpA 957) 10 (inpA 957):= Qq14 (A:= inpA 957) (m:= 24894487) (Qq3 (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 24894487) (A:= inpA 701) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 733) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c893: Qq16 33553439 (inpA 893) 10 (inpA 893):= Qq14 (A:= inpA 893) (m:= 24894487) (Qq3 (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 24894487) (A:= inpA 637) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 733) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c765: Qq16 33553439 (inpA 765) 10 (inpA 765):= f48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c509: Qq16 33553439 (inpA 509) 10 (inpA 509):= Qq14 (A:= inpA 509) (m:= 1013790) (Qq3 f54 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c988: Qq16 33553439 (inpA 988) 10 (inpA 988):= Qq14 (A:= inpA 988) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 732) (k:= 9) f44 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c985: Qq16 33553439 (inpA 985) 10 (inpA 985):= Qq14 (A:= inpA 985) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 729) (k:= 9) f44 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c981: Qq16 33553439 (inpA 981) 10 (inpA 981):= Qq14 (A:= inpA 981) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 725) (k:= 9) f44 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c973: Qq16 33553439 (inpA 973) 10 (inpA 973):= Qq14 (A:= inpA 973) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 717) (k:= 9) f44 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c956: Qq16 33553439 (inpA 956) 10 (inpA 956):= Qq14 (A:= inpA 956) (m:= 24894487) (Qq3 (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 24894487) (A:= inpA 700) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 732) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c953: Qq16 33553439 (inpA 953) 10 (inpA 953):= Qq14 (A:= inpA 953) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 697) (k:= 9) f38 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c949: Qq16 33553439 (inpA 949) 10 (inpA 949):= Qq14 (A:= inpA 949) (m:= 24894487) (Qq3 (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 24894487) (A:= inpA 693) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 633) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c941: Qq16 33553439 (inpA 941) 10 (inpA 941):= Qq14 (A:= inpA 941) (m:= 24894487) (Qq3 (Qq11 [(0,1),(5,6),(10,11),(15,21),(16,20),(17,22),(18,23),(19,24)] (M:= 24894487) (A:= inpA 685) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 725) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c892: Qq16 33553439 (inpA 892) 10 (inpA 892):= Qq14 (A:= inpA 892) (m:= 24894487) (Qq3 (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 24894487) (A:= inpA 636) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 732) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c889: Qq16 33553439 (inpA 889) 10 (inpA 889):= Qq14 (A:= inpA 889) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 633) (k:= 9) f38 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c885: Qq16 33553439 (inpA 885) 10 (inpA 885):= Qq14 (A:= inpA 885) (m:= 24894487) (Qq3 (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 24894487) (A:= inpA 629) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 697) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c877: Qq16 33553439 (inpA 877) 10 (inpA 877):= Qq14 (A:= inpA 877) (m:= 24894487) (Qq3 (Qq11 [(0,1),(1,2),(5,6),(6,7),(10,21),(11,22),(12,20),(13,23),(14,24),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 24894487) (A:= inpA 621) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 725) (k:= 9) f44 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c764: Qq16 33553439 (inpA 764) 10 (inpA 764):= Qq14 (A:= inpA 764) (m:= 29223963) (Qq3 f55 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c761: Qq16 33553439 (inpA 761) 10 (inpA 761):= f59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c757: Qq16 33553439 (inpA 757) 10 (inpA 757):= f60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c749: Qq16 33553439 (inpA 749) 10 (inpA 749):= f61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c508: Qq16 33553439 (inpA 508) 10 (inpA 508):= Qq14 (A:= inpA 508) (m:= 878618) (Qq3 f62 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c505: Qq16 33553439 (inpA 505) 10 (inpA 505):= Qq14 (A:= inpA 505) (m:= 24894487) (Qq3 (Qq9 (A:= inpA 249) (k:= 9) f38 (by decide) (by decide +kernel)) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c501: Qq16 33553439 (inpA 501) 10 (inpA 501):= Qq14 (A:= inpA 501) (m:= 24894487) (Qq3 (Qq11 [(1,2),(6,7),(10,15),(11,17),(12,16),(13,18),(14,19),(21,22)] (M:= 24894487) (A:= inpA 245) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 249) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c493: Qq16 33553439 (inpA 493) 10 (inpA 493):= Qq14 (A:= inpA 493) (m:= 24894487) (Qq3 (Qq11 [(0,2),(1,2),(5,7),(6,7),(10,17),(11,15),(12,16),(13,18),(14,19),(15,22),(16,20),(17,21),(18,23),(19,24)] (M:= 24894487) (A:= inpA 237) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Qq9 (A:= inpA 249) (k:= 9) f38 (by decide) (by decide +kernel))) (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
abbrev testedPairs: List (Nat × Nat):= [(2,12),(1,16),(0,20),(11,16),(10,20),(15,20),(15,16),(10,12),(10,13),(0,4),(11,12),(11,13),(1,4),(17,18),(2,4),(3,4)]
abbrev testedSupports: List Nat:= [1021,1020,1017,1013,1005,989,957,893,765,509,988,985,981,973,956,953,949,941,892,889,885,877,764,761,757,749,508,505,501,493]
abbrev distinguish (S: Finset Nat):= ∀ p ∈ testedPairs,∃ w ∈ S,w.testBit p.1 ≠ w.testBit p.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkList: ∀ S ∈ (avMA 33553439 INP_ALL).powerset,distinguish S → ∃ b ∈ testedSupports,S = avMA 33553439 (inpA b):= by decide +kernel
lemma allPairs: ∀ p ∈ testedPairs,Nat.testBit 33553439 p.1 = true ∧ Nat.testBit 33553439 p.2 = true ∧ (Nat.testBit (Qq5 &&& 33553439) p.1 ≠ Nat.testBit (Qq5 &&& 33553439) p.2):= by decide +kernel
lemma allNonFlat: ∀ b ∈ testedSupports,∀ r ∈ inpA b,r &&& 33553439 ∈ avMA 33553439 (inpA b):= by decide +kernel
lemma allCases: ∀ b ∈ testedSupports,Qq16 33553439 (inpA b) 10 (inpA b):= (Qq2 c1021 (Qq2 c1020 (Qq2 c1017 (Qq2 c1013 (Qq2 c1005 (Qq2 c989 (Qq2 c957 (Qq2 c893 (Qq2 c765 (Qq2 c509 (Qq2 c988 (Qq2 c985 (Qq2 c981 (Qq2 c973 (Qq2 c956 (Qq2 c953 (Qq2 c949 (Qq2 c941 (Qq2 c892 (Qq2 c889 (Qq2 c885 (Qq2 c877 (Qq2 c764 (Qq2 c761 (Qq2 c757 (Qq2 c749 (Qq2 c508 (Qq2 c505 (Qq2 c501 (Qq2 c493 Qq6))))))))))))))))))))))))))))))
lemma ordinary: Qq0 33553439 INP_ALL 10:= by
  intro h
  obtain ⟨zs,hz,S,hs,hp⟩:= exists_min_por h
  have distinguishS: distinguish S:= by
    intro p hp'
    obtain ⟨p0,p1,p2⟩:= allPairs p hp'
    exact liveTrace_separates (fun w: Nat=> w.testBit p.1 ≠ w.testBit p.2) p2
      (bopM_sep _ _ _) (uopM_sep _ _ _ p0 p1) (Qq22 hp)
  obtain ⟨b,hb,rfl⟩:= checkList S (Finset.mem_powerset.mpr hs) distinguishS
  exact allCases b hb zs _ hz (Finset.Subset.refl _) (allNonFlat b hb) hp
end PEqualNP.Outside.V_meta_124005__k12_aux.SoloOrd
namespace PEqualNP.Outside.V_meta_124005__k12_aux

theorem Qq14 {M m K t: ℕ} {A req: List ℕ}
    (hb: Qq0 m A t) (hs: m &&& M = m)
    (h0: Qq5 &&& m ≠ 0) (h1: Qq5 &&& m ≠ m)
    (hc: K ≤ (((req.map (· &&& M)).toFinset).filter (fun w=> Qq17 m w = true)).card + t) :
    Qq16 M A K req:= by
  intro zs S hlen hsub hreq hpor
  have hmem: (req.map (· &&& M)).toFinset ⊆ S:= by
    intro x hx
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hreq w hw
  have hf:= Finset.card_le_card (Finset.filter_subset_filter (p:= (fun w=> Qq17 m w = true)) hmem)
  have hav: ∀ w ∈ S,Qq27 m (avMA m A) (w &&& m):= by
    intro w hw
    have h:= hsub hw
    obtain ⟨⟨v,hv,rfl⟩,_⟩:= (show (∃ v ∈ A,v &&& M = w) ∧ _ from by simpa [avMA] using h)
    rw [Nat.and_assoc,Nat.and_comm M m,hs]
    by_cases h: v &&& m = 0
    · exact Or.inl h
    by_cases h': v &&& m = m
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),h,h'⟩))
  have he: (Qq5 &&& M) &&& m = Qq5 &&& m:= by rw [Nat.and_assoc,Nat.and_comm M m,hs]
  obtain ⟨b,hb',ht⟩:= liveTrace_proj_submat hs (he ▸ h0) (he ▸ h1) zs _ (avMA m A) (Qq22 hpor) hav
  rw [he] at ht
  exact hb (build_mono ht (by omega))


abbrev DupFull: List ℕ:= [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
abbrev DupBank: List ℕ:= [31,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
theorem foldDuplicate (k: ℕ)
    (ordinary: Qq0 33553439 DupFull k)
    (missing: Qq0 33522687 DupBank (k+1)) :
    Qq0 33554431 DupFull (k+1):= by
  apply subRefuteFrom_of_rootFree
  apply rootFree_split 992 (A':= DupBank) (by decide +kernel)
  · apply Qq14 missing (by decide) (by decide) (by decide)
    simp
  · apply Qq14 ordinary (by decide) (by decide) (by decide)
    have h: ((([992].map (· &&& 33554431)).toFinset).filter (fun w=> Qq17 33553439 w = true)).card = 1:= by decide +kernel
    omega
open PEqualNP.CircuitLowerBounds
theorem refuteN {k: ℕ} (hb0: Qq4 Qq18 k) (C: Circuit) (hF: ∀ g ∈ C.gates,okGateN g) (hs: C.size ≤ k)
    (hrep: PEqualNP.Represents.Represents (fun (u: Fin 5) (v: Fin 5)=> (23776879: ℕ).testBit (5 * u.val + v.val)) C): False:= by
  have hinv: ∀ i,Qq27 Qq18 (avM Qq18) (beh X_FULL i):= by
    intro i; by_cases h: i < 10
    · have hm:= List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0: beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1: beh X_FULL i = Qq18
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u,hu,heq⟩:= List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin: beh (stepAll C.gates X_FULL) C.output = Qq5:= by
    rw [← hGOAL_eq,beh,stepAll_eq,List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:= build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM Qq18) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact hb0 hb



lemma circuitLB {k: ℕ} (hb: Qq4 Qq18 k) (C: Circuit) (hf: PEqualNP.MetaComplexity.FanInTwo C)
    (hr: PEqualNP.Represents.Represents (fun (i j: Fin 5)=> Nat.testBit 23776879 (5*i.val+j.val)) C): k+1 ≤ C.size:= by
  by_contra h; exact refuteN hb C (fun g hg=> ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
lemma properLower11: Qq4 Qq18 10:= by
  apply subRefute_of_all; apply subRefuteFrom_of_rootFree
  exact Qq14 SoloOrd.ordinary (by decide) (by decide) (by decide) (by decide +kernel)
lemma finish12 (missing: Qq0 33522687 (inpA 1017) 11): Qq4 Qq18 11:= by
  apply subRefute_of_all; apply foldDuplicate 10 SoloOrd.ordinary
  intro h
  exact missing (Qq26 h (show avMA 33522687 DupBank ⊆ avMA 33522687 (inpA 1017) by decide +kernel))
end PEqualNP.Outside.V_meta_124005__k12_aux
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Default5
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
abbrev L0: List (ℕ × ℕ):= []
abbrev R0:= rows 660 4 3 L0 (inpA 1017)
abbrev P0:= pass 660 4 3 L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0: R0.all P0 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 660 (inpA 1017) 3:= cert 660 4 3 L0 (inpA 1017) (by decide +kernel) Qq6 z0
abbrev L1: List (ℕ × ℕ):= []
abbrev R1:= rows 196800 4 3 L1 (inpA 1017)
abbrev P1:= pass 196800 4 3 L1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1: R1.all P1 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 196800 (inpA 1017) 3:= cert 196800 4 3 L1 (inpA 1017) (by decide +kernel) Qq6 z1
abbrev L2: List (ℕ × ℕ):= []
abbrev R2:= rows 5243040 4 3 L2 (inpA 1017)
abbrev P2:= pass 5243040 4 3 L2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2: R2.all P2 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 5243040 (inpA 1017) 3:= cert 5243040 4 3 L2 (inpA 1017) (by decide +kernel) Qq6 z2
abbrev L3: List (ℕ × ℕ):= []
abbrev R3:= rows 693 8 4 L3 (inpA 1017)
abbrev P3:= pass 693 8 4 L3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3: R3.all P3 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 693 (inpA 1017) 4:= cert 693 8 4 L3 (inpA 1017) (by decide +kernel) Qq6 z3
abbrev L4: List (ℕ × ℕ):= []
abbrev R4:= rows 726 8 4 L4 (inpA 1017)
abbrev P4:= pass 726 8 4 L4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4: R4.all P4 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 726 (inpA 1017) 4:= cert 726 8 4 L4 (inpA 1017) (by decide +kernel) Qq6 z4
abbrev L5: List (ℕ × ℕ):= []
abbrev R5:= rows 229600 8 4 L5 (inpA 1017)
abbrev P5:= pass 229600 8 4 L5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z5: R5.all P5 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 229600 (inpA 1017) 4:= cert 229600 8 4 L5 (inpA 1017) (by decide +kernel) Qq6 z5
abbrev L6: List (ℕ × ℕ):= []
abbrev R6:= rows 721600 8 4 L6 (inpA 1017)
abbrev P6:= pass 721600 8 4 L6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z6: R6.all P6 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 721600 (inpA 1017) 4:= cert 721600 8 4 L6 (inpA 1017) (by decide +kernel) Qq6 z6
abbrev L7: List (ℕ × ℕ):= []
abbrev R7:= rows 22020768 8 4 L7 (inpA 1017)
abbrev P7:= pass 22020768 8 4 L7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7: R7.all P7 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 22020768 (inpA 1017) 4:= cert 22020768 8 4 L7 (inpA 1017) (by decide +kernel) Qq6 z7
abbrev L8: List (ℕ × ℕ):= []
abbrev R8:= rows 7340256 8 4 L8 (inpA 1017)
abbrev P8:= pass 7340256 8 4 L8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8: R8.all P8 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 7340256 (inpA 1017) 4:= cert 7340256 8 4 L8 (inpA 1017) (by decide +kernel) Qq6 z8
abbrev L9: List (ℕ × ℕ):= [(660,4),(196800,4),(5243040,4),(693,5),(726,5),(229600,5),(721600,5),(22020768,5),(7340256,5)]
abbrev R9:= rows 24871671 48 9 L9 (inpA 1017)
abbrev P9:= pass 24871671 48 9 L9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9: R9.all P9 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9: Qq0 24871671 (inpA 1017) 9:= cert 24871671 48 9 L9 (inpA 1017) (by decide +kernel) (Qq2 f0 (Qq2 f1 (Qq2 f2 (Qq2 f3 (Qq2 f4 (Qq2 f5 (Qq2 f6 (Qq2 f7 (Qq2 f8 Qq6))))))))) z9
end PEqualNP.Outside.V_meta_124005__k12_aux.Default5
namespace PEqualNP.Outside.V_meta_124005__k12_aux
section Intrinsic
abbrev valOn (m x: ℕ):= x &&& m
def cutFlat (m x: ℕ): Prop:= valOn m x = 0 ∨ valOn m x = m
instance decCutFlat (m x: ℕ): Decidable (cutFlat m x):= inferInstanceAs (Decidable (_ ∨ _))
def Vcut (m: ℕ) (s: Finset ℕ): Finset ℕ:= s.biUnion fun w=> if cutFlat m w then ∅ else {valOn m w}
def ncut (m: ℕ) (s: Finset ℕ): ℕ:= (s.filter (cutFlat m)).card
lemma Vcut_ins {m a: ℕ} (s: Finset ℕ): Vcut m (insert a s) = if cutFlat m a then Vcut m s else insert (valOn m a) (Vcut m s):= by
  by_cases h: cutFlat m a <;> simp [Vcut,Finset.biUnion_insert,h]
lemma ncut_ins {m a: ℕ} (s: Finset ℕ) (hn: a ∉ s): ncut m (insert a s) = ncut m s + if cutFlat m a then 1 else 0:= by
  have hh: a ∉ s.filter (cutFlat m):= fun h=> hn (Finset.mem_filter.mp h).1
  by_cases h: cutFlat m a <;> simp [ncut,Finset.filter_insert,h,hh]
lemma ncut_ins_le {m a: ℕ} (s: Finset ℕ): ncut m (insert a s) ≤ ncut m s + if cutFlat m a then 1 else 0:= by
  by_cases h: a ∈ s
  · rw [Finset.insert_eq_of_mem h]; omega
  · exact (ncut_ins s h).le
lemma val_and_or {M m a b z: ℕ} (h: z ∈ bopM M a b): valOn m z = valOn m a &&& valOn m b ∨ valOn m z = valOn m a ||| valOn m b:= by
  rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl | h
  · exact Or.inl (Qq30 m a b)
  · rw [Finset.mem_singleton.mp h]; exact Or.inr (Qq33 m a b)
lemma cutFlat_two {M m a b z: ℕ} (hz: z ∈ bopM M a b) (ha: cutFlat m a) (hb: cutFlat m b): cutFlat m z:= by
  rcases val_and_or (m:=m) hz with e|e <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [cutFlat,e,ha,hb]
lemma cutFlat_pass {M m a b z: ℕ} (hz: z ∈ bopM M a b) (ha: cutFlat m a) (hn: ¬ cutFlat m z): valOn m z = valOn m b:= by
  have hb:= lor_M_of_sub (M:=m) (x:=valOn m b) (by simp [valOn,Nat.and_assoc]); have hbb: m &&& valOn m b = valOn m b:= by simp [valOn,Nat.and_left_comm,Nat.and_comm,Nat.and_assoc]
  rcases val_and_or (m:=m) hz with e|e <;> rcases ha with ha|ha <;> simp only [ha,Nat.zero_and,Nat.zero_or,hbb,Nat.or_comm m _,hb] at e <;> first | exact e | exact (hn (Or.inl e)).elim | exact (hn (Or.inr e)).elim

def projStep (m z: ℕ) (s t: Finset ℕ): Prop:=
  (Vcut m t ⊆ Vcut m s ∧ ncut m s ≤ ncut m t + 1 ∧ (ncut m s = ncut m t + 1 → Vcut m s = Vcut m t)) ∨
  (Qq31 (bopM m) (uopM m) (Vcut m s) (valOn m z) (Vcut m t) ∧ ncut m s ≤ ncut m t)
lemma projBin {M m a b z: ℕ} {r: Finset ℕ} (h: z ∈ bopM M a b) (hzr: z ∉ r): projStep m z (insert a (insert b r)) (insert z r):= by
  have hfz:= ncut_ins (m:=m) r hzr
  have hfa:= ncut_ins_le (m:=m) (a:=a) (insert b r)
  have hfb:= ncut_ins_le (m:=m) (a:=b) r
  by_cases ha: cutFlat m a <;> by_cases hb: cutFlat m b
  · have hz:= cutFlat_two h ha hb
    left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte,Finset.Subset.refl,implies_true,true_and,and_true]; simp only [ha,hb,hz,↓reduceIte] at hfa hfb hfz; omega
  · by_cases hz: cutFlat m z
    · left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte]; refine ⟨Finset.subset_insert _ _,?_,?_⟩ <;> simp only [ha,hb,hz,↓reduceIte] at hfz hfa hfb <;> omega
    · have e:= cutFlat_pass h ha hz
      left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte,e,Finset.Subset.refl,implies_true,true_and,and_true]; simp only [ha,hb,hz,↓reduceIte] at hfa hfb hfz; omega
  · by_cases hz: cutFlat m z
    · left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte]; refine ⟨Finset.subset_insert _ _,?_,?_⟩ <;> simp only [ha,hb,hz,↓reduceIte] at hfz hfa hfb <;> omega
    · have hh: z ∈ bopM M b a:= bopM_comm M a b ▸ h
      have e:= cutFlat_pass hh hb hz
      left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte,e,Finset.Subset.refl,implies_true,true_and,and_true]; simp only [ha,hb,hz,↓reduceIte] at hfa hfb hfz; omega
  · simp only [ha,hb,↓reduceIte,Nat.add_zero] at hfa hfb
    by_cases hz: cutFlat m z
    · left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte]; refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _),?_,?_⟩ <;> simp only [hz,↓reduceIte] at hfz <;> omega
    · simp only [hz,↓reduceIte,Nat.add_zero] at hfz
      by_cases mem: valOn m z ∈ insert (valOn m a) (insert (valOn m b) (Vcut m r))
      · left; simp only [Vcut_ins,ha,hb,hz,↓reduceIte]; exact ⟨Finset.insert_subset mem ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)),by omega,by omega⟩
      · right; refine ⟨?_,by omega⟩; have e:= val_and_or (m:=m) h
        have hab: valOn m a ≠ valOn m b:= by intro eq; rcases e with e|e <;> simp [eq] at e <;> simp [e] at mem
        simp only [Vcut_ins,ha,hb,hz,↓reduceIte]
        refine ⟨{valOn m a,valOn m b},Vcut m r,Or.inl ⟨_,_,hab,rfl,?_⟩,mem,by simp,rfl⟩
        exact Finset.mem_filter.mpr ⟨by simpa using e,(not_or.mp hz)⟩

lemma projUn {M m a z: ℕ} {r: Finset ℕ} (hs: m &&& M = m) (h: z ∈ uopM M a) (hzr: z ∉ r): projStep m z (insert a r) (insert z r):= by
  have hfz:= ncut_ins (m:=m) r hzr
  have hfa:= ncut_ins_le (m:=m) (a:=a) r
  have hz': z = M ^^^ a:= Finset.mem_singleton.mp (Finset.mem_filter.mp h).1
  have eqn: valOn m z = m ^^^ valOn m a:= by rw [hz']; exact restrict_xor hs _
  by_cases ha: cutFlat m a
  · have hz: cutFlat m z:= by rcases ha with ha|ha <;> simp [cutFlat,eqn,ha]
    left; simp only [Vcut_ins,ha,hz,↓reduceIte,Finset.Subset.refl,implies_true,true_and,and_true]; simp only [ha,hz,↓reduceIte] at hfa hfz; omega
  · simp only [ha,↓reduceIte,Nat.add_zero] at hfa
    by_cases hz: cutFlat m z
    · left; simp only [Vcut_ins,ha,hz,↓reduceIte]; refine ⟨Finset.subset_insert _ _,?_,?_⟩ <;> simp only [hz,↓reduceIte] at hfz <;> omega
    · simp only [hz,↓reduceIte,Nat.add_zero] at hfz
      by_cases mem: valOn m z ∈ insert (valOn m a) (Vcut m r)
      · left; simp only [Vcut_ins,ha,hz,↓reduceIte]; exact ⟨Finset.insert_subset mem (Finset.subset_insert _ _),by omega,by omega⟩
      · right; refine ⟨?_,by omega⟩; simp only [Vcut_ins,ha,hz,↓reduceIte]
        refine ⟨{valOn m a},Vcut m r,Or.inr ⟨_,rfl,?_⟩,mem,by simp,rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_singleton.mpr eqn,not_or.mp hz⟩
lemma proj_liveStep {M m z: ℕ} {s t: Finset ℕ} (hs: m &&& M = m) (h: Qq31 (bopM M) (uopM M) s z t): projStep m z s t:= by
  rcases h with ⟨A,r,hok,hn,rfl,rfl⟩
  have hzr: z ∉ r:= fun hz=> hn (Finset.mem_union_right _ hz)
  rcases hok with ⟨a,b,_,rfl,hab⟩ | ⟨a,rfl,ha⟩
  · simpa using projBin (m:=m) hab hzr
  · simpa using projUn hs ha hzr

theorem live_project_intrinsic {M m goal: ℕ} (hs: m &&& M = m) (hgoal: ¬ cutFlat m goal) :
    ∀ (zs: List ℕ) (S: Finset ℕ),Qq12 (bopM M) (uopM M) goal zs S →
    ∃ Q ⊆ Vcut m S,∃ ys: List ℕ,Qq12 (bopM m) (uopM m) (valOn m goal) ys Q ∧
      ys.length + ncut m S ≤ zs.length ∧ (ys.length + ncut m S = zs.length → Q = Vcut m S):= by
  intro zs; induction zs with
  | nil=> intro S h; change S = {goal} at h; subst S; refine ⟨{valOn m goal},?_,[],rfl,?_,?_⟩ <;> simp [Vcut,ncut,hgoal]
  | cons z zs ih =>
    intro S h; rcases h with ⟨t,hstep,ht⟩
    obtain ⟨Q,hQ,ys,hys,hle,heq⟩:= ih t ht
    rcases proj_liveStep hs hstep with ⟨hsub,hf,htight⟩ | ⟨hnew,hf⟩
    · exact ⟨Q,hQ.trans hsub,ys,hys,by simp;omega,fun h=> by simp only [List.length_cons] at h;rw [heq (by omega),htight (by omega)]⟩
    · by_cases tight: ys.length + ncut m S = zs.length
      · have e:= heq (by omega); subst Q
        exact ⟨Vcut m S,Finset.Subset.refl _,valOn m z :: ys,⟨Vcut m t,hnew,hys⟩,by simp;omega,fun _=> rfl⟩
      · have h0: Qq24 (bopM m) (uopM m) 0 (Vcut m S) (Vcut m S):= Finset.Subset.refl _
        have hr:= liveStep_reachAv h0 hnew
        have hb:= reachAv_build hr (Qq26 (liveTrace_to_build hys) hQ)
        obtain ⟨xs,hxs,Q',hQ',htr'⟩:= compress_trace hb
        exact ⟨Q',hQ',xs,htr',by simp only [List.length_cons];omega,fun h=> by simp only [List.length_cons] at h;omega⟩
variable {bop: ℕ → ℕ → Finset ℕ} {uop: ℕ → Finset ℕ} {goal: ℕ}
lemma suffix_por_fixed {t: ℕ} {av0 s0: Finset ℕ} {full_zs: List ℕ} (hs0: s0 ⊆ av0)
    (hmin_len: ∀ zs,zs.length < t → ∀ s ⊆ av0,¬ Qq12 bop uop goal zs s)
    (hmin_lex: ∀ ys,ys.length = t → Qq12 bop uop goal ys s0 → ¬ listLex ys full_zs) :
    ∀ (sfx: List ℕ) (pfx: List ℕ) (s: Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      Qq19 bop uop pfx s0 s →
      Qq12 bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s:= by
  intro sfx; induction sfx with
  | nil=> intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next,hst2,htr_tl⟩
    have hpor2: liveStepPor bop uop (pfx.getLastD 0) s z2 s_next:= by
      cases hpeq: pfx.reverse with
      | nil =>
        have hp: pfx = []:= List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
        exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
      | cons z1 prev_rev =>
        have hp: pfx = prev_rev.reverse ++ [z1]:= by
          have:= congrArg List.reverse hpeq; simpa using this
        have hlast: pfx.getLastD 0 = z1:= by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit: ∃ s_prev,Qq19 bop uop prev_rev.reverse s0 s_prev ∧ Qq31 bop uop s_prev z1 s:= by
          rw [hp] at hreach
          have go: ∀ L s_cur,Qq19 bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev,Qq19 bop uop L s_cur s_prev ∧ Qq31 bop uop s_prev z1 s:= by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold Qq19 at hr
              rcases hr with ⟨sm,hs1,hsm⟩
              unfold Qq19 at hsm; subst hsm
              exact ⟨s_cur,rfl,hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm,Qq31 bop uop s_cur u sm ∧ Qq19 bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm,hsu,htr_u⟩
              obtain ⟨s_prev,htr_p,hst1⟩:= ihp sm htr_u
              exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev,hr_prev,hst1⟩:= hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
        · have hr_av: Qq24 bop uop prev_rev.reverse.length av0 s':=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short: Qq12 bop uop goal (z1 :: sfx) s':= ⟨s_next,hst_short,htr_tl⟩
          have hb_tl: build bop uop goal (1 + sfx.length) s':= by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all: build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0:=
            reachAv_build hr_av hb_tl
          obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:= compress_trace hb_all
          have hlt_t: zs'.length < t:= by
            rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys:= prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys: Qq12 bop uop goal ys s0:=
            traceReach_to_liveTrace hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
          have hlen_ys: ys.length = t:= by
            rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
          have hlex: listLex ys full_zs:= by
            have heq: full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx):= by rw [← heq_full,hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys htr_ys hlex
    have hreach': Qq19 bop uop (pfx ++ [z2]) s0 s_next:= traceReach_snoc hreach hst2
    have heq': (pfx ++ [z2]) ++ sfx = full_zs:= by simpa [List.append_assoc] using heq_full
    have hlast': (pfx ++ [z2]).getLastD 0 = z2:= by simp
    have htl_por:= ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next,hpor2,htl_por⟩


theorem reorder_tight {m g k: ℕ} {zs: List ℕ} {av: Finset ℕ}
    (hn: ¬build (bopM m) (uopM m) g (k-1) av)
    (htr: Qq12 (bopM m) (uopM m) g zs av) (hlen: zs.length = k) :
    ∃ xs: List ℕ,xs.length = k ∧ livePor (bopM m) (uopM m) g 0 xs av:= by
  classical
  obtain ⟨xs,hx,ht,hlex⟩:= exists_lex_min k (fun t=> Qq12 (bopM m) (uopM m) g t av) ⟨zs,hlen,htr⟩
  have hs: ∀ us: List ℕ,us.length < k → ∀ s ⊆ av,¬Qq12 (bopM m) (uopM m) g us s:= by
    intro us hlt s hsub htr'; exact hn (build_mono (Qq26 (liveTrace_to_build htr') hsub) (by omega))
  exact ⟨xs,hx,by simpa using (suffix_por_fixed (Finset.Subset.refl av) hs hlex xs [] av rfl hx rfl ht)⟩

theorem intrinsic_suffix {M m k f: ℕ} {A R: List ℕ} {zs: List ℕ} {S: Finset ℕ}
   (hs: m &&& M = m) (hg: ¬cutFlat m (Qq5 &&& M))
   (hTarget: valOn m (Qq5 &&& M) = Qq5 &&& m)
   (hf: ncut m S = f) (hav: Vcut m S = avMA m A)
   (hr: ∀ r ∈ R,r &&& m ∈ avMA m A)
   (hlo: Qq0 m A (k-1)) (hstrict: Qq16 m A k R)
   (hlen: zs.length ≤ k+f): ¬Qq12 (bopM M) (uopM M) (Qq5 &&& M) zs S:= by
  intro h
  obtain ⟨Q,hQ,ys,hys,hl,he⟩:= live_project_intrinsic hs hg zs _ h
  rw [hTarget] at hys
  rw [hf] at hl he
  rw [hav] at hQ he
  have hb:= Qq26 (liveTrace_to_build hys) hQ
  have lo: k ≤ ys.length:= by by_contra! hlt; exact hlo (build_mono hb (by omega))
  all_goals
    have eqn:= he (by omega)
    rw [eqn] at hys
    have hh: ¬build (bopM m) (uopM m) (Qq5 &&& m) (k-1) (avMA m A):= hlo
    obtain ⟨ts,hk,hp⟩:= reorder_tight hh hys (by omega)
    exact hstrict ts (avMA m A) (by omega) (Finset.Subset.refl _) hr hp

theorem strict5Root (h: Qq16 24871671 (inpA 761) 10 (inpA 761)) :
    Qq16 33522687 (inpA 1017) 11 (inpA 1017):= by
  intro zs S hz hs hr tr
  have he: avMA 33522687 (inpA 1017) = S:= by
    apply Finset.Subset.antisymm _ hs
    intro w hw
    obtain ⟨⟨v,hv,rfl⟩,_⟩:= (show (∃ v ∈ inpA 1017,v &&& 33522687 = w) ∧ _ from by simpa [avMA] using hw)
    exact hr _ hv
  subst S
  have lo: Qq0 24871671 (inpA 761) 9:= fun h=> Default5.f9 (Qq26 h (by decide +kernel))
  exact intrinsic_suffix (m:= 24871671) (k:= 10) (f:= 1) (A:= inpA 761) (R:= inpA 761) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) lo h hz (Qq22 tr)
end Intrinsic
end PEqualNP.Outside.V_meta_124005__k12_aux

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
lemma Qq3 {M k: ℕ} {A B: List ℕ} (hb: Qq0 M B k) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (Qq26 ha h)
theorem Qq14 {M m K t: ℕ} {A req: List ℕ}
    (hb: Qq0 m A t) (hs: m &&& M = m)
    (h0: Qq5 &&& m ≠ 0) (h1: Qq5 &&& m ≠ m)
    (hc: K ≤ (((req.map (· &&& M)).toFinset).filter (fun w=> Qq17 m w = true)).card + t) :
    Qq16 M A K req:= by
  intro zs S hlen hsub hreq hpor
  have hmem: (req.map (· &&& M)).toFinset ⊆ S:= by
    intro x hx
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hreq w hw
  have hf:= Finset.card_le_card (Finset.filter_subset_filter (p:= (fun w=> Qq17 m w = true)) hmem)
  have hav: ∀ w ∈ S,Qq27 m (avMA m A) (w &&& m):= by
    intro w hw
    have h:= hsub hw
    obtain ⟨⟨v,hv,rfl⟩,_⟩:= (show (∃ v ∈ A,v &&& M = w) ∧ _ from by simpa [avMA] using h)
    rw [Nat.and_assoc,Nat.and_comm M m,hs]
    by_cases h: v &&& m = 0
    · exact Or.inl h
    by_cases h': v &&& m = m
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),h,h'⟩))
  have he: (Qq5 &&& M) &&& m = Qq5 &&& m:= by rw [Nat.and_assoc,Nat.and_comm M m,hs]
  obtain ⟨b,hb',ht⟩:= liveTrace_proj_submat hs (he ▸ h0) (he ▸ h1) zs _ (avMA m A) (Qq22 hpor) hav
  rw [he] at ht
  exact hb (build_mono ht (by omega))


lemma required (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1))
    (hv: (((Qq32 M (Qq5 &&& M) L A).sublists.filter (fun l=> reqIn M A l && okRoot (2^n-1) (Qq10 L.length) (Qq13 k L) k l)).map (fun l=> (⟨0,Qq13 k L - sumC l,l⟩: St))).all (pass M n k L) = true): Qq16 M A k A:= prove_rootFreeS hc hp hv
lemma Qq9 {M k t: ℕ} {A B: List ℕ} (hb: Qq0 M B t) (hk: k ≤ t) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (build_mono (Qq26 ha h) hk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 660 (inpA 641) 3:= cert 660 4 3 [] (inpA 641) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 196800 (inpA 200) 3:= cert 196800 4 3 [] (inpA 200) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 5243040 (inpA 176) 3:= cert 5243040 4 3 [] (inpA 176) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 693 (inpA 673) 4:= cert 693 8 4 [] (inpA 673) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 726 (inpA 705) 4:= cert 726 8 4 [] (inpA 705) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 229600 (inpA 232) 4:= cert 229600 8 4 [] (inpA 232) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 721600 (inpA 712) 4:= cert 721600 8 4 [] (inpA 712) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 22020768 (inpA 688) 4:= cert 22020768 8 4 [] (inpA 688) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 7340256 (inpA 240) 4:= cert 7340256 8 4 [] (inpA 240) (by decide +kernel) Qq6 (by decide +kernel)
abbrev L9: List (Nat × Nat):= [(660,4),(196800,4),(5243040,4),(693,5),(726,5),(229600,5),(721600,5),(22020768,5),(7340256,5)]
abbrev G9:= Qq10 L9.length
abbrev B9:= Qq13 10 L9
abbrev N9:= 2^48-1
abbrev R9: List St:= (((Qq32 24871671 (Qq5 &&& 24871671) L9 (inpA 761)).sublists.filter (fun l=> reqIn 24871671 (inpA 761) l && okRoot N9 G9 B9 10 l)).map fun l=> ⟨0,B9-sumC l,l⟩)
abbrev P9 (k: ℕ) (s: St):= !noptF 24871671 (Qq5 &&& 24871671) (24871671 ^^^ (Qq5 &&& 24871671)) N9 G9 k s.ls s.pz s.ws
abbrev K9 (k: ℕ):= kidsL 24871671 N9 G9 k
abbrev w0: W:= ⟨753687,68702703615,93824992236885,45801802410,93847893138090,285873023225856,0,285873023225856⟩
abbrev w1: W:= ⟨23,4095,18764998447377,3822,18764998450926,285942816444480,0,285942816444480⟩
abbrev w2: W:= ⟨24117248,281406257233920,150119987579016,131322920042496,131359570430088,69810257985,0,69810257985⟩
abbrev w3: W:= ⟨1081377,251719695,150119987579016,117469191,150119970797703,68736254017,0,68736254017⟩
abbrev w4: W:= ⟨2162754,1030793134320,75059993789508,755914965168,75541030585524,4398046777345,0,4398046777345⟩
abbrev w5: W:= ⟨4325508,16496700952320,37529996894754,14297140825344,49627577593122,0,0,0⟩
abbrev w6: W:= ⟨17302032,263947230904320,18764998447377,246350748844032,247519265231121,281476050456640,0,281476050456640⟩
abbrev g0: St:= ⟨753687,9436113522006114,[w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w7: W:= ⟨753664,68702699520,75059993789508,50381979648,75092055049284,285873040265217,0,285873040265217⟩
abbrev g1: St:= ⟨753687,9436183298185377,[w0,w7,w2,w3,w4,w5,w6]⟩
abbrev g2: St:= ⟨753687,9150240481740897,[w0,w1,w7,w2,w3,w4,w5,w6]⟩
abbrev w8: W:= ⟨24117271,281406257238015,168884986026393,112562502895206,112603734578790,69793218624,0,69793218624⟩
abbrev g3: St:= ⟨24117271,9436113522006114,[w8,w1,w7,w3,w4,w5,w6]⟩
abbrev g4: St:= ⟨24117271,9721986528192609,[w8,w2,w7,w3,w4,w5,w6]⟩
abbrev g5: St:= ⟨24117271,9436043711748129,[w8,w1,w2,w7,w3,w4,w5,w6]⟩
abbrev w9: W:= ⟨1,15,0,15,15,285942833221697,0,285942833221697⟩
abbrev g6: St:= ⟨1,9150239408261217,[w9,w1,w7,w2,w4,w5,w6]⟩
abbrev g7: St:= ⟨1,9150170672007200,[w9,w1,w3,w7,w2,w4,w5,w6]⟩
abbrev w10: W:= ⟨1081399,251723775,168884986026393,100689510,168884935681638,68719476800,0,68719476800⟩
abbrev g8: St:= ⟨1081399,9722056338450594,[w10,w7,w2,w4,w5,w6]⟩
abbrev g9: St:= ⟨1081399,9436113522006114,[w10,w1,w7,w2,w4,w5,w6]⟩
abbrev g10: St:= ⟨1081399,9721987602196577,[w10,w3,w7,w2,w4,w5,w6]⟩
abbrev g11: St:= ⟨1081399,9436044785752097,[w10,w1,w3,w7,w2,w4,w5,w6]⟩
abbrev w11: W:= ⟨2,240,0,240,240,285942816706625,0,285942816706625⟩
abbrev g12: St:= ⟨2,9154568751814689,[w11,w1,w7,w2,w3,w5,w6]⟩
abbrev g13: St:= ⟨2,9150170705037344,[w11,w1,w4,w7,w2,w3,w5,w6]⟩
abbrev w12: W:= ⟨2162775,1030793138175,93824992236885,687195425450,94168589949610,4398046515200,0,4398046515200⟩
abbrev g14: St:= ⟨2162775,9722056338450594,[w12,w7,w2,w3,w5,w6]⟩
abbrev g15: St:= ⟨2162775,9436113522006114,[w12,w1,w7,w2,w3,w5,w6]⟩
abbrev g16: St:= ⟨2162775,9717658291673249,[w12,w4,w7,w2,w3,w5,w6]⟩
abbrev g17: St:= ⟨2162775,9431715475228769,[w12,w1,w4,w7,w2,w3,w5,w6]⟩
abbrev w13: W:= ⟨4,3840,0,3840,3840,285942816444480,0,285942816444480⟩
abbrev g18: St:= ⟨4,9150170705561634,[w13,w1,w7,w2,w3,w4,w6]⟩
abbrev g19: St:= ⟨4,9150170705561634,[w13,w1,w5,w7,w2,w3,w4,w6]⟩
abbrev w14: W:= ⟨4325527,16496700952575,56294995342131,13197360762060,66193015913676,0,0,0⟩
abbrev g20: St:= ⟨4325527,9436113522006114,[w14,w1,w7,w2,w3,w4,w6]⟩
abbrev g21: St:= ⟨4325527,9436113522006114,[w14,w1,w5,w7,w2,w3,w4,w6]⟩
abbrev w15: W:= ⟨16,0,18764998447377,0,18764998447377,285942816444480,0,285942816444480⟩
abbrev g22: St:= ⟨16,9431646756018274,[w15,w1,w7,w2,w3,w4,w5]⟩
abbrev g23: St:= ⟨16,9150170705561634,[w15,w1,w6,w7,w2,w3,w4,w5]⟩
abbrev w16: W:= ⟨17302039,263947230908415,18764998447377,246350748847854,247519265234670,281476050456640,0,281476050456640⟩
abbrev g24: St:= ⟨17302039,9436113522006114,[w16,w1,w7,w2,w3,w4,w5]⟩
abbrev g25: St:= ⟨17302039,9154637471549474,[w16,w1,w6,w7,w2,w3,w4,w5]⟩
abbrev w17: W:= ⟨24870912,281474959933440,225179981368524,56294991986688,56295005408460,17039361,0,17039361⟩
abbrev g26: St:= ⟨24870912,9436183298185377,[w17,w7,w1,w3,w4,w5,w6]⟩
abbrev g27: St:= ⟨24870912,9721986528192609,[w17,w2,w1,w3,w4,w5,w6]⟩
abbrev g28: St:= ⟨24870912,9436113487927392,[w17,w7,w2,w1,w3,w4,w5,w6]⟩
abbrev w18: W:= ⟨32768,251658240,0,251658240,251658240,285941759742017,0,285941759742017⟩
abbrev g29: St:= ⟨32768,9150241555220577,[w18,w7,w1,w2,w4,w5,w6]⟩
abbrev g30: St:= ⟨32768,9150172818966560,[w18,w7,w3,w1,w2,w4,w5,w6]⟩
abbrev w19: W:= ⟨1802273,68702760975,225179981368524,13740552195,225138759711939,16777217,0,16777217⟩
abbrev g31: St:= ⟨1802273,9722056338450594,[w19,w1,w2,w4,w5,w6]⟩
abbrev g32: St:= ⟨1802273,9436183298185377,[w19,w7,w1,w2,w4,w5,w6]⟩
abbrev g33: St:= ⟨1802273,9721987602196577,[w19,w3,w1,w2,w4,w5,w6]⟩
abbrev g34: St:= ⟨1802273,9436114561931360,[w19,w7,w3,w1,w2,w4,w5,w6]⟩
abbrev w20: W:= ⟨65536,0,75059993789508,0,75059993789508,285873040265217,0,285873040265217⟩
abbrev g35: St:= ⟨65536,9154708304697505,[w20,w7,w1,w2,w3,w5,w6]⟩
abbrev g36: St:= ⟨65536,9150310257920160,[w20,w7,w4,w1,w2,w3,w5,w6]⟩
abbrev w21: W:= ⟨2850882,1099495833840,75059993789508,806296944816,75573091845300,4398046777345,0,4398046777345⟩
abbrev g37: St:= ⟨2850882,9436183298185377,[w21,w7,w1,w2,w3,w5,w6]⟩
abbrev g38: St:= ⟨2850882,9431785251408032,[w21,w7,w4,w1,w2,w3,w5,w6]⟩
abbrev w22: W:= ⟨131072,4026531840,0,4026531840,4026531840,285873040265217,0,285873040265217⟩
abbrev g39: St:= ⟨131072,9150310257920160,[w22,w7,w1,w2,w3,w4,w6]⟩
abbrev g40: St:= ⟨131072,9150310257920160,[w22,w7,w5,w1,w2,w3,w4,w6]⟩
abbrev w23: W:= ⟨4948100,16561377120000,112589990684262,9936826272000,115902266108262,0,0,0⟩
abbrev g41: St:= ⟨4948100,9436183298185377,[w23,w7,w1,w2,w3,w4,w6]⟩
abbrev g42: St:= ⟨4948100,9436183298185377,[w23,w7,w5,w1,w2,w3,w4,w6]⟩
abbrev w24: W:= ⟨524288,64424509440,0,64424509440,64424509440,285874114007105,0,285874114007105⟩
abbrev g43: St:= ⟨524288,9431784160893024,[w24,w7,w1,w2,w3,w4,w5]⟩
abbrev g44: St:= ⟨524288,9150308110436384,[w24,w7,w6,w1,w2,w3,w4,w5]⟩
abbrev w25: W:= ⟨17531408,263951509094400,93824992236885,175967672729600,181808828601685,281474976714752,0,281474976714752⟩
abbrev g45: St:= ⟨17531408,9722056338450594,[w25,w1,w2,w3,w4,w5]⟩
abbrev g46: St:= ⟨17531408,9436183298185377,[w25,w7,w1,w2,w3,w4,w5]⟩
abbrev g47: St:= ⟨17531408,9440580287993954,[w25,w6,w1,w2,w3,w4,w5]⟩
abbrev g48: St:= ⟨17531408,9154707247728737,[w25,w7,w6,w1,w2,w3,w4,w5]⟩
abbrev w26: W:= ⟨1048576,0,150119987579016,0,150119987579016,69810257985,0,69810257985⟩
abbrev g49: St:= ⟨1048576,9721985454188641,[w26,w2,w1,w7,w4,w5,w6]⟩
abbrev g50: St:= ⟨1048576,9721916717934624,[w26,w2,w3,w1,w7,w4,w5,w6]⟩
abbrev w27: W:= ⟨24150049,281406508953615,150119987579016,131323037511687,131359553648775,68736254017,0,68736254017⟩
abbrev g51: St:= ⟨24150049,9721986528192609,[w27,w2,w1,w7,w4,w5,w6]⟩
abbrev g52: St:= ⟨24150049,9721917791938592,[w27,w2,w3,w1,w7,w4,w5,w6]⟩
abbrev w28: W:= ⟨2097152,1030792151040,0,1030792151040,1030792151040,4467856773185,0,4467856773185⟩
abbrev g53: St:= ⟨2097152,9717518671681569,[w28,w2,w1,w7,w3,w5,w6]⟩
abbrev g54: St:= ⟨2097152,9713120624904224,[w28,w2,w4,w1,w7,w3,w5,w6]⟩
abbrev w29: W:= ⟨24182850,281406258217200,225179981368524,56281251643440,56336226438204,262145,0,262145⟩
abbrev g55: St:= ⟨24182850,9722056338450594,[w29,w1,w7,w3,w5,w6]⟩
abbrev g56: St:= ⟨24182850,9721986528192609,[w29,w2,w1,w7,w3,w5,w6]⟩
abbrev g57: St:= ⟨24182850,9717658291673249,[w29,w4,w1,w7,w3,w5,w6]⟩
abbrev g58: St:= ⟨24182850,9717588481415264,[w29,w2,w4,w1,w7,w3,w5,w6]⟩
abbrev w30: W:= ⟨4194304,16492674416640,0,16492674416640,16492674416640,69810257985,0,69810257985⟩
abbrev g59: St:= ⟨4194304,9721916717934624,[w30,w2,w1,w7,w3,w4,w6]⟩
abbrev g60: St:= ⟨4194304,9721916717934624,[w30,w2,w5,w1,w7,w3,w4,w6]⟩
abbrev w31: W:= ⟨24248452,281410283769600,187649984473770,93803427923200,93846556550570,0,0,0⟩
abbrev g61: St:= ⟨24248452,9721986528192609,[w31,w2,w1,w7,w3,w4,w6]⟩
abbrev g62: St:= ⟨24248452,9721986528192609,[w31,w2,w5,w1,w7,w3,w4,w6]⟩
abbrev w32: W:= ⟨16777216,263882790666240,0,263882790666240,263882790666240,281544786972737,0,281544786972737⟩
abbrev g63: St:= ⟨16777216,9440442814961760,[w32,w2,w1,w7,w3,w4,w5]⟩
abbrev g64: St:= ⟨16777216,9158966764505120,[w32,w2,w6,w1,w7,w3,w4,w5]⟩
abbrev w33: W:= ⟨24642064,281470697472000,168884986026393,112588278988800,112590846531993,1073741888,0,1073741888⟩
abbrev g65: St:= ⟨24642064,9722056338450594,[w33,w1,w7,w3,w4,w5]⟩
abbrev g66: St:= ⟨24642064,9721986528192609,[w33,w2,w1,w7,w3,w4,w5]⟩
abbrev g67: St:= ⟨24642064,9440580287993954,[w33,w6,w1,w7,w3,w4,w5]⟩
abbrev g68: St:= ⟨24642064,9440510477735969,[w33,w2,w6,w1,w7,w3,w4,w5]⟩
abbrev w34: W:= ⟨3244131,1031044854015,225179981368524,206208970803,224561354456115,1,0,1⟩
abbrev g69: St:= ⟨3244131,9721987602196577,[w34,w3,w1,w7,w2,w5,w6]⟩
abbrev g70: St:= ⟨3244131,9717658291673249,[w34,w4,w1,w7,w2,w5,w6]⟩
abbrev g71: St:= ⟨3244131,9717589555419232,[w34,w3,w4,w1,w7,w2,w5,w6]⟩
abbrev w35: W:= ⟨5406885,16496952672015,187649984473770,5498984224005,182151000249765,0,0,0⟩
abbrev g72: St:= ⟨5406885,9721987602196577,[w35,w3,w1,w7,w2,w4,w6]⟩
abbrev g73: St:= ⟨5406885,9722056338450594,[w35,w5,w1,w7,w2,w4,w6]⟩
abbrev g74: St:= ⟨5406885,9721987602196577,[w35,w3,w5,w1,w7,w2,w4,w6]⟩
abbrev w36: W:= ⟨18383409,263947482624015,168884986026393,105578993049606,116095489501590,64,0,64⟩
abbrev g75: St:= ⟨18383409,9721987602196577,[w36,w3,w1,w7,w2,w4,w5]⟩
abbrev g76: St:= ⟨18383409,9440580287993954,[w36,w6,w1,w7,w2,w4,w5]⟩
abbrev g77: St:= ⟨18383409,9440511551739937,[w36,w3,w6,w1,w7,w2,w4,w5]⟩
abbrev w37: W:= ⟨6488262,17527494086640,112589990684262,10516496451984,116095489501590,0,0,0⟩
abbrev g78: St:= ⟨6488262,9717658291673249,[w37,w4,w1,w7,w2,w3,w6]⟩
abbrev g79: St:= ⟨6488262,9722056338450594,[w37,w5,w1,w7,w2,w3,w6]⟩
abbrev g80: St:= ⟨6488262,9717658291673249,[w37,w4,w5,w1,w7,w2,w3,w6]⟩
abbrev w38: W:= ⟨19464786,264978024038640,93824992236885,176652016025760,182151000249765,4096,0,4096⟩
abbrev g81: St:= ⟨19464786,9717658291673249,[w38,w4,w1,w7,w2,w3,w5]⟩
abbrev g82: St:= ⟨19464786,9440580287993954,[w38,w6,w1,w7,w2,w3,w5]⟩
abbrev g83: St:= ⟨19464786,9436182241216609,[w38,w4,w6,w1,w7,w2,w3,w5]⟩
abbrev w39: W:= ⟨21627540,280443931856640,56294995342131,224355145485312,224561354456115,0,0,0⟩
abbrev g84: St:= ⟨21627540,9722056338450594,[w39,w5,w1,w7,w2,w3,w4]⟩
abbrev g85: St:= ⟨21627540,9440580287993954,[w39,w6,w1,w7,w2,w3,w4]⟩
abbrev g86: St:= ⟨21627540,9440580287993954,[w39,w5,w6,w1,w7,w2,w3,w4]⟩
abbrev w40: W:= ⟨24871648,281474976706560,262709978263278,18764998447104,18764998450926,0,285942816444480,285942816444480⟩
abbrev g87: St:= ⟨24871648,9436113522006114,[w40,w7,w2,w3,w4,w5,w6]⟩
abbrev g88: St:= ⟨24871648,9150170705561634,[w40,w1,w7,w2,w3,w4,w5,w6]⟩
abbrev w41: W:= ⟨24118007,281406274011135,206414982921147,75041673069636,75092055049284,0,285873040265217,285873040265217⟩
abbrev g89: St:= ⟨24118007,9436183298185377,[w41,w1,w2,w3,w4,w5,w6]⟩
abbrev g90: St:= ⟨24118007,9150310257920160,[w41,w7,w1,w2,w3,w4,w5,w6]⟩
abbrev w42: W:= ⟨754423,68719476735,131354989131639,36650387592,131359570430088,0,69810257985,69810257985⟩
abbrev g91: St:= ⟨754423,9721986528192609,[w42,w1,w7,w3,w4,w5,w6]⟩
abbrev g92: St:= ⟨754423,9721916717934624,[w42,w2,w1,w7,w3,w4,w5,w6]⟩
abbrev w43: W:= ⟨23790294,281474724990960,131354989131639,150119853328512,150119970797703,0,68736254017,68736254017⟩
abbrev g93: St:= ⟨23790294,9721987602196577,[w43,w1,w7,w2,w4,w5,w6]⟩
abbrev g94: St:= ⟨23790294,9721918865942560,[w43,w3,w1,w7,w2,w4,w5,w6]⟩
abbrev w44: W:= ⟨22708917,280444183576335,206414982921147,74785115620356,75541030585524,0,4398046777345,4398046777345⟩
abbrev g95: St:= ⟨22708917,9717658291673249,[w44,w1,w7,w2,w3,w5,w6]⟩
abbrev g96: St:= ⟨22708917,9713260244895904,[w44,w4,w1,w7,w2,w3,w5,w6]⟩
abbrev w45: W:= ⟨20546163,264978275758335,243944979815901,35330436767778,49627577593122,0,0,0⟩
abbrev g97: St:= ⟨20546163,9722056338450594,[w45,w1,w7,w2,w3,w4,w6]⟩
abbrev g98: St:= ⟨20546163,9722056338450594,[w45,w5,w1,w7,w2,w3,w4,w6]⟩
abbrev w46: W:= ⟨7569639,17527745806335,262709978263278,1168516387089,247519265231121,0,281476050456640,281476050456640⟩
abbrev g99: St:= ⟨7569639,9440580287993954,[w46,w1,w7,w2,w3,w4,w5]⟩
abbrev g100: St:= ⟨7569639,9159104237537314,[w46,w6,w1,w7,w2,w3,w4,w5]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev children: List St:= [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma same: R9.flatMap (K9 9) = children:= by rfl
lemma step9 (s: St) (hn: isGoalW (Qq5 &&& 24871671) s.ws = false) (h: (K9 8 s).all (P9 8) = true): P9 9 s = true:= by
  have a:= Qq23 24871671 (Qq5 &&& 24871671) (24871671 ^^^ (Qq5 &&& 24871671)) N9 G9 6 [s] (by simp [hn]) (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using h)
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using a
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
abbrev k31:= K9 8 g31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x0: (k31.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x1: ((k31.drop 2).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x2: ((k31.drop 3).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x3: ((k31.drop 10).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x4: ((k31.drop 12).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x5: ((k31.drop 13).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x6: ((k31.drop 17).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x7: ((k31.drop 20).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x8: ((k31.drop 22).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x9: ((k31.drop 23).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x10: ((k31.drop 25).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x11: ((k31.drop 26).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x12: ((k31.drop 30).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x13: ((k31.drop 31).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x14: ((k31.drop 36).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x15: ((k31.drop 43).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x16: ((k31.drop 44).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x17: ((k31.drop 47).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x18: ((k31.drop 49).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x19: ((k31.drop 50).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x20: ((k31.drop 52).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x21: ((k31.drop 58).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x22: ((k31.drop 60).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk31x23: (k31.drop 61).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p31: P9 9 g31 = true:= step9 g31 (by decide +kernel) (Qq7 k31 (P9 8) 2 wk31x0 (Qq1 k31 (P9 8) 2 1 wk31x1 (Qq1 k31 (P9 8) 3 7 wk31x2 (Qq1 k31 (P9 8) 10 2 wk31x3 (Qq1 k31 (P9 8) 12 1 wk31x4 (Qq1 k31 (P9 8) 13 4 wk31x5 (Qq1 k31 (P9 8) 17 3 wk31x6 (Qq1 k31 (P9 8) 20 2 wk31x7 (Qq1 k31 (P9 8) 22 1 wk31x8 (Qq1 k31 (P9 8) 23 2 wk31x9 (Qq1 k31 (P9 8) 25 1 wk31x10 (Qq1 k31 (P9 8) 26 4 wk31x11 (Qq1 k31 (P9 8) 30 1 wk31x12 (Qq1 k31 (P9 8) 31 5 wk31x13 (Qq1 k31 (P9 8) 36 7 wk31x14 (Qq1 k31 (P9 8) 43 1 wk31x15 (Qq1 k31 (P9 8) 44 3 wk31x16 (Qq1 k31 (P9 8) 47 2 wk31x17 (Qq1 k31 (P9 8) 49 1 wk31x18 (Qq1 k31 (P9 8) 50 2 wk31x19 (Qq1 k31 (P9 8) 52 6 wk31x20 (Qq1 k31 (P9 8) 58 2 wk31x21 (Qq1 k31 (P9 8) 60 1 wk31x22 wk31x23)))))))))))))))))))))))
abbrev k0:= K9 8 g0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk0x0: (k0.take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk0x1: ((k0.drop 6).take 9).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk0x2: ((k0.drop 15).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk0x3: ((k0.drop 22).take 24).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk0x4: (k0.drop 46).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0: P9 9 g0 = true:= step9 g0 (by decide +kernel) (Qq7 k0 (P9 8) 6 wk0x0 (Qq1 k0 (P9 8) 6 9 wk0x1 (Qq1 k0 (P9 8) 15 7 wk0x2 (Qq1 k0 (P9 8) 22 24 wk0x3 wk0x4))))
abbrev k55:= K9 8 g55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk55x0: (k55.take 9).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk55x1: ((k55.drop 9).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk55x2: ((k55.drop 13).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk55x3: (k55.drop 19).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p55: P9 9 g55 = true:= step9 g55 (by decide +kernel) (Qq7 k55 (P9 8) 9 wk55x0 (Qq1 k55 (P9 8) 9 4 wk55x1 (Qq1 k55 (P9 8) 13 6 wk55x2 wk55x3)))
abbrev k41:= K9 8 g41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk41x0: (k41.take 10).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk41x1: ((k41.drop 10).take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk41x2: (k41.drop 21).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p41: P9 9 g41 = true:= step9 g41 (by decide +kernel) (Qq7 k41 (P9 8) 10 wk41x0 (Qq1 k41 (P9 8) 10 11 wk41x1 wk41x2))
abbrev k79:= K9 8 g79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk79x0: (k79.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk79x1: ((k79.drop 2).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk79x2: ((k79.drop 6).take 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk79x3: (k79.drop 23).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p79: P9 9 g79 = true:= step9 g79 (by decide +kernel) (Qq7 k79 (P9 8) 2 wk79x0 (Qq1 k79 (P9 8) 2 4 wk79x1 (Qq1 k79 (P9 8) 6 17 wk79x2 wk79x3)))
abbrev k99:= K9 8 g99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk99x0: (k99.take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk99x1: ((k99.drop 3).take 15).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk99x2: (k99.drop 18).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p99: P9 9 g99 = true:= step9 g99 (by decide +kernel) (Qq7 k99 (P9 8) 3 wk99x0 (Qq1 k99 (P9 8) 3 15 wk99x1 wk99x2))
abbrev k85:= K9 8 g85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk85x0: (k85.take 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk85x1: (k85.drop 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p85: P9 9 g85 = true:= step9 g85 (by decide +kernel) (Qq7 k85 (P9 8) 17 wk85x0 wk85x1)
abbrev k61:= K9 8 g61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk61x0: (k61.take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk61x1: (k61.drop 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p61: P9 9 g61 = true:= step9 g61 (by decide +kernel) (Qq7 k61 (P9 8) 13 wk61x0 wk61x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4: P9 9 g4 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p82: P9 9 g82 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p22: P9 9 g22 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p49: P9 9 g49 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p75: P9 9 g75 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p12: P9 9 g12 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p92: P9 9 g92 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p50: P9 9 g50 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p30: P9 9 g30 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p57: P9 9 g57 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p62: P9 9 g62 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p38: P9 9 g38 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p86: P9 9 g86 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p63: P9 9 g63 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p88: P9 9 g88 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p52: P9 9 g52 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p58: P9 9 g58 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
abbrev k8:= K9 8 g8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x0: (k8.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x1: ((k8.drop 2).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x2: ((k8.drop 3).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x3: ((k8.drop 9).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x4: ((k8.drop 10).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x5: ((k8.drop 12).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x6: ((k8.drop 14).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x7: ((k8.drop 15).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x8: ((k8.drop 22).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x9: ((k8.drop 24).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x10: ((k8.drop 25).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x11: ((k8.drop 27).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x12: ((k8.drop 31).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x13: ((k8.drop 36).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x14: ((k8.drop 39).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x15: ((k8.drop 40).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x16: ((k8.drop 43).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x17: ((k8.drop 44).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x18: ((k8.drop 45).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x19: ((k8.drop 48).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x20: ((k8.drop 52).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x21: ((k8.drop 56).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk8x22: (k8.drop 58).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8: P9 9 g8 = true:= step9 g8 (by decide +kernel) (Qq7 k8 (P9 8) 2 wk8x0 (Qq1 k8 (P9 8) 2 1 wk8x1 (Qq1 k8 (P9 8) 3 6 wk8x2 (Qq1 k8 (P9 8) 9 1 wk8x3 (Qq1 k8 (P9 8) 10 2 wk8x4 (Qq1 k8 (P9 8) 12 2 wk8x5 (Qq1 k8 (P9 8) 14 1 wk8x6 (Qq1 k8 (P9 8) 15 7 wk8x7 (Qq1 k8 (P9 8) 22 2 wk8x8 (Qq1 k8 (P9 8) 24 1 wk8x9 (Qq1 k8 (P9 8) 25 2 wk8x10 (Qq1 k8 (P9 8) 27 4 wk8x11 (Qq1 k8 (P9 8) 31 5 wk8x12 (Qq1 k8 (P9 8) 36 3 wk8x13 (Qq1 k8 (P9 8) 39 1 wk8x14 (Qq1 k8 (P9 8) 40 3 wk8x15 (Qq1 k8 (P9 8) 43 1 wk8x16 (Qq1 k8 (P9 8) 44 1 wk8x17 (Qq1 k8 (P9 8) 45 3 wk8x18 (Qq1 k8 (P9 8) 48 4 wk8x19 (Qq1 k8 (P9 8) 52 4 wk8x20 (Qq1 k8 (P9 8) 56 2 wk8x21 wk8x22))))))))))))))))))))))
abbrev k16:= K9 8 g16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x0: (k16.take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x1: ((k16.drop 6).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x2: ((k16.drop 13).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x3: ((k16.drop 15).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x4: ((k16.drop 19).take 12).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk16x5: (k16.drop 31).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p16: P9 9 g16 = true:= step9 g16 (by decide +kernel) (Qq7 k16 (P9 8) 6 wk16x0 (Qq1 k16 (P9 8) 6 7 wk16x1 (Qq1 k16 (P9 8) 13 2 wk16x2 (Qq1 k16 (P9 8) 15 4 wk16x3 (Qq1 k16 (P9 8) 19 12 wk16x4 wk16x5)))))
abbrev k65:= K9 8 g65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk65x0: (k65.take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk65x1: ((k65.drop 11).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk65x2: ((k65.drop 17).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk65x3: (k65.drop 19).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p65: P9 9 g65 = true:= step9 g65 (by decide +kernel) (Qq7 k65 (P9 8) 11 wk65x0 (Qq1 k65 (P9 8) 11 6 wk65x1 (Qq1 k65 (P9 8) 17 2 wk65x2 wk65x3)))
abbrev k93:= K9 8 g93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk93x0: (k93.take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk93x1: ((k93.drop 4).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk93x2: (k93.drop 8).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p93: P9 9 g93 = true:= step9 g93 (by decide +kernel) (Qq7 k93 (P9 8) 4 wk93x0 (Qq1 k93 (P9 8) 4 4 wk93x1 wk93x2))
abbrev k97:= K9 8 g97
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk97x0: (k97.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk97x1: ((k97.drop 2).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk97x2: (k97.drop 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p97: P9 9 g97 = true:= step9 g97 (by decide +kernel) (Qq7 k97 (P9 8) 2 wk97x0 (Qq1 k97 (P9 8) 2 2 wk97x1 wk97x2))
abbrev k69:= K9 8 g69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk69x0: (k69.take 9).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk69x1: ((k69.drop 9).take 15).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk69x2: (k69.drop 24).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p69: P9 9 g69 = true:= step9 g69 (by decide +kernel) (Qq7 k69 (P9 8) 9 wk69x0 (Qq1 k69 (P9 8) 9 15 wk69x1 wk69x2))
abbrev k91:= K9 8 g91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk91x0: (k91.take 16).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk91x1: (k91.drop 16).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p91: P9 9 g91 = true:= step9 g91 (by decide +kernel) (Qq7 k91 (P9 8) 16 wk91x0 wk91x1)
abbrev k2:= K9 8 g2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk2x0: (k2.take 14).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk2x1: (k2.drop 14).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2: P9 9 g2 = true:= step9 g2 (by decide +kernel) (Qq7 k2 (P9 8) 14 wk2x0 wk2x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p46: P9 9 g46 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p24: P9 9 g24 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p42: P9 9 g42 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p66: P9 9 g66 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p40: P9 9 g40 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p43: P9 9 g43 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p36: P9 9 g36 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p100: P9 9 g100 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7: P9 9 g7 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p44: P9 9 g44 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p48: P9 9 g48 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p60: P9 9 g60 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5: P9 9 g5 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p94: P9 9 g94 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p25: P9 9 g25 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p77: P9 9 g77 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p68: P9 9 g68 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
abbrev k14:= K9 8 g14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x0: (k14.take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x1: ((k14.drop 6).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x2: ((k14.drop 9).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x3: ((k14.drop 10).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x4: ((k14.drop 12).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x5: ((k14.drop 14).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x6: ((k14.drop 15).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x7: ((k14.drop 22).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x8: ((k14.drop 24).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x9: ((k14.drop 25).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x10: ((k14.drop 26).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x11: ((k14.drop 28).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x12: ((k14.drop 32).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x13: ((k14.drop 38).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x14: ((k14.drop 39).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x15: ((k14.drop 40).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x16: ((k14.drop 45).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x17: ((k14.drop 51).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk14x18: (k14.drop 53).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p14: P9 9 g14 = true:= step9 g14 (by decide +kernel) (Qq7 k14 (P9 8) 6 wk14x0 (Qq1 k14 (P9 8) 6 3 wk14x1 (Qq1 k14 (P9 8) 9 1 wk14x2 (Qq1 k14 (P9 8) 10 2 wk14x3 (Qq1 k14 (P9 8) 12 2 wk14x4 (Qq1 k14 (P9 8) 14 1 wk14x5 (Qq1 k14 (P9 8) 15 7 wk14x6 (Qq1 k14 (P9 8) 22 2 wk14x7 (Qq1 k14 (P9 8) 24 1 wk14x8 (Qq1 k14 (P9 8) 25 1 wk14x9 (Qq1 k14 (P9 8) 26 2 wk14x10 (Qq1 k14 (P9 8) 28 4 wk14x11 (Qq1 k14 (P9 8) 32 6 wk14x12 (Qq1 k14 (P9 8) 38 1 wk14x13 (Qq1 k14 (P9 8) 39 1 wk14x14 (Qq1 k14 (P9 8) 40 5 wk14x15 (Qq1 k14 (P9 8) 45 6 wk14x16 (Qq1 k14 (P9 8) 51 2 wk14x17 wk14x18))))))))))))))))))
abbrev k32:= K9 8 g32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x0: (k32.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x1: ((k32.drop 2).take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x2: ((k32.drop 13).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x3: ((k32.drop 15).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x4: ((k32.drop 22).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x5: ((k32.drop 24).take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk32x6: (k32.drop 37).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p32: P9 9 g32 = true:= step9 g32 (by decide +kernel) (Qq7 k32 (P9 8) 2 wk32x0 (Qq1 k32 (P9 8) 2 11 wk32x1 (Qq1 k32 (P9 8) 13 2 wk32x2 (Qq1 k32 (P9 8) 15 7 wk32x3 (Qq1 k32 (P9 8) 22 2 wk32x4 (Qq1 k32 (P9 8) 24 13 wk32x5 wk32x6))))))
abbrev k1:= K9 8 g1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk1x0: (k1.take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk1x1: ((k1.drop 5).take 9).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk1x2: ((k1.drop 14).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk1x3: ((k1.drop 19).take 26).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk1x4: (k1.drop 45).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p1: P9 9 g1 = true:= step9 g1 (by decide +kernel) (Qq7 k1 (P9 8) 5 wk1x0 (Qq1 k1 (P9 8) 5 9 wk1x1 (Qq1 k1 (P9 8) 14 5 wk1x2 (Qq1 k1 (P9 8) 19 26 wk1x3 wk1x4))))
abbrev k20:= K9 8 g20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk20x0: (k20.take 10).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk20x1: ((k20.drop 10).take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk20x2: (k20.drop 21).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p20: P9 9 g20 = true:= step9 g20 (by decide +kernel) (Qq7 k20 (P9 8) 10 wk20x0 (Qq1 k20 (P9 8) 10 11 wk20x1 wk20x2))
abbrev k78:= K9 8 g78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk78x0: (k78.take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk78x1: ((k78.drop 11).take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk78x2: (k78.drop 24).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p78: P9 9 g78 = true:= step9 g78 (by decide +kernel) (Qq7 k78 (P9 8) 11 wk78x0 (Qq1 k78 (P9 8) 11 13 wk78x1 wk78x2))
abbrev k95:= K9 8 g95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk95x0: (k95.take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk95x1: ((k95.drop 4).take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk95x2: (k95.drop 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p95: P9 9 g95 = true:= step9 g95 (by decide +kernel) (Qq7 k95 (P9 8) 4 wk95x0 (Qq1 k95 (P9 8) 4 13 wk95x1 wk95x2))
abbrev k84:= K9 8 g84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk84x0: (k84.take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk84x1: (k84.drop 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p84: P9 9 g84 = true:= step9 g84 (by decide +kernel) (Qq7 k84 (P9 8) 4 wk84x0 wk84x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p37: P9 9 g37 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p56: P9 9 g56 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p18: P9 9 g18 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p11: P9 9 g11 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p34: P9 9 g34 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p19: P9 9 g19 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p29: P9 9 g29 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p23: P9 9 g23 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p74: P9 9 g74 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p13: P9 9 g13 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p51: P9 9 g51 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p89: P9 9 g89 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p26: P9 9 g26 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p54: P9 9 g54 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p96: P9 9 g96 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p28: P9 9 g28 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p87: P9 9 g87 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p83: P9 9 g83 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
abbrev k45:= K9 8 g45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x0: (k45.take 9).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x1: ((k45.drop 9).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x2: ((k45.drop 12).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x3: ((k45.drop 17).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x4: ((k45.drop 20).take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x5: ((k45.drop 25).take 8).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x6: ((k45.drop 33).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk45x7: (k45.drop 37).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p45: P9 9 g45 = true:= step9 g45 (by decide +kernel) (Qq7 k45 (P9 8) 9 wk45x0 (Qq1 k45 (P9 8) 9 3 wk45x1 (Qq1 k45 (P9 8) 12 5 wk45x2 (Qq1 k45 (P9 8) 17 3 wk45x3 (Qq1 k45 (P9 8) 20 5 wk45x4 (Qq1 k45 (P9 8) 25 8 wk45x5 (Qq1 k45 (P9 8) 33 4 wk45x6 wk45x7)))))))
abbrev k10:= K9 8 g10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x0: (k10.take 5).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x1: ((k10.drop 5).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x2: ((k10.drop 9).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x3: ((k10.drop 12).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x4: ((k10.drop 15).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x5: ((k10.drop 16).take 12).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk10x6: (k10.drop 28).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p10: P9 9 g10 = true:= step9 g10 (by decide +kernel) (Qq7 k10 (P9 8) 5 wk10x0 (Qq1 k10 (P9 8) 5 4 wk10x1 (Qq1 k10 (P9 8) 9 3 wk10x2 (Qq1 k10 (P9 8) 12 3 wk10x3 (Qq1 k10 (P9 8) 15 1 wk10x4 (Qq1 k10 (P9 8) 16 12 wk10x5 wk10x6))))))
abbrev k9:= K9 8 g9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x0: (k9.take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x1: ((k9.drop 2).take 10).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x2: ((k9.drop 12).take 3).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x3: ((k9.drop 15).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x4: ((k9.drop 16).take 14).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x5: ((k9.drop 30).take 15).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk9x6: (k9.drop 45).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9: P9 9 g9 = true:= step9 g9 (by decide +kernel) (Qq7 k9 (P9 8) 2 wk9x0 (Qq1 k9 (P9 8) 2 10 wk9x1 (Qq1 k9 (P9 8) 12 3 wk9x2 (Qq1 k9 (P9 8) 15 1 wk9x3 (Qq1 k9 (P9 8) 16 14 wk9x4 (Qq1 k9 (P9 8) 30 15 wk9x5 wk9x6))))))
abbrev k33:= K9 8 g33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x0: (k33.take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x1: ((k33.drop 11).take 2).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x2: ((k33.drop 13).take 6).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x3: ((k33.drop 19).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x4: ((k33.drop 20).take 14).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk33x5: (k33.drop 34).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p33: P9 9 g33 = true:= step9 g33 (by decide +kernel) (Qq7 k33 (P9 8) 11 wk33x0 (Qq1 k33 (P9 8) 11 2 wk33x1 (Qq1 k33 (P9 8) 13 6 wk33x2 (Qq1 k33 (P9 8) 19 1 wk33x3 (Qq1 k33 (P9 8) 20 14 wk33x4 wk33x5)))))
abbrev k15:= K9 8 g15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk15x0: (k15.take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk15x1: ((k15.drop 13).take 1).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk15x2: ((k15.drop 14).take 8).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk15x3: ((k15.drop 22).take 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk15x4: (k15.drop 39).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p15: P9 9 g15 = true:= step9 g15 (by decide +kernel) (Qq7 k15 (P9 8) 13 wk15x0 (Qq1 k15 (P9 8) 13 1 wk15x1 (Qq1 k15 (P9 8) 14 8 wk15x2 (Qq1 k15 (P9 8) 22 17 wk15x3 wk15x4))))
abbrev k73:= K9 8 g73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk73x0: (k73.take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk73x1: ((k73.drop 11).take 4).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk73x2: ((k73.drop 15).take 14).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk73x3: (k73.drop 29).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p73: P9 9 g73 = true:= step9 g73 (by decide +kernel) (Qq7 k73 (P9 8) 11 wk73x0 (Qq1 k73 (P9 8) 11 4 wk73x1 (Qq1 k73 (P9 8) 15 14 wk73x2 wk73x3)))
abbrev k47:= K9 8 g47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk47x0: (k47.take 11).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk47x1: ((k47.drop 11).take 7).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk47x2: (k47.drop 18).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p47: P9 9 g47 = true:= step9 g47 (by decide +kernel) (Qq7 k47 (P9 8) 11 wk47x0 (Qq1 k47 (P9 8) 11 7 wk47x1 wk47x2))
abbrev k70:= K9 8 g70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk70x0: (k70.take 10).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk70x1: ((k70.drop 10).take 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk70x2: (k70.drop 27).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p70: P9 9 g70 = true:= step9 g70 (by decide +kernel) (Qq7 k70 (P9 8) 10 wk70x0 (Qq1 k70 (P9 8) 10 17 wk70x1 wk70x2))
abbrev k72:= K9 8 g72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk72x0: (k72.take 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk72x1: (k72.drop 17).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p72: P9 9 g72 = true:= step9 g72 (by decide +kernel) (Qq7 k72 (P9 8) 17 wk72x0 wk72x1)
abbrev k76:= K9 8 g76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk76x0: (k76.take 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wk76x1: (k76.drop 13).all (P9 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p76: P9 9 g76 = true:= step9 g76 (by decide +kernel) (Qq7 k76 (P9 8) 13 wk76x0 wk76x1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p21: P9 9 g21 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p39: P9 9 g39 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p35: P9 9 g35 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p17: P9 9 g17 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p81: P9 9 g81 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6: P9 9 g6 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p59: P9 9 g59 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p71: P9 9 g71 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p80: P9 9 g80 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p67: P9 9 g67 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p27: P9 9 g27 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p53: P9 9 g53 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p3: P9 9 g3 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p64: P9 9 g64 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p98: P9 9 g98 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p90: P9 9 g90 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma whole: children.all (P9 9) = true:= by
  simp only [children,List.all_cons,List.all_nil,Bool.and_self,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59,p60,p61,p62,p63,p64,p65,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78,p79,p80,p81,p82,p83,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97,p98,p99,p100]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9: R9.all (P9 10) = true:= Qq23 24871671 (Qq5 &&& 24871671) (24871671 ^^^ (Qq5 &&& 24871671)) N9 G9 7 R9 (by decide +kernel) (by rw [same]; exact whole)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9: Qq16 24871671 (inpA 761) 10 (inpA 761):= required 24871671 48 10 [(660,4),(196800,4),(5243040,4),(693,5),(726,5),(229600,5),(721600,5),(22020768,5),(7340256,5)] (inpA 761) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 761) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f2 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f3 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f4 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f6 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f7 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 761) f8 (by decide +kernel)) Qq6))))))))) z9
lemma strict: Qq16 24871671 (inpA 761) 10 (inpA 761):= f9
end PEqualNP.Outside.V_meta_124005__k12_aux.StrictFour

namespace PEqualNP.Outside.V_meta_124005__k12_aux.OmitFour
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
lemma Qq3 {M k: ℕ} {A B: List ℕ} (hb: Qq0 M B k) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (Qq26 ha h)
theorem Qq14 {M m K t: ℕ} {A req: List ℕ}
    (hb: Qq0 m A t) (hs: m &&& M = m)
    (h0: Qq5 &&& m ≠ 0) (h1: Qq5 &&& m ≠ m)
    (hc: K ≤ (((req.map (· &&& M)).toFinset).filter (fun w=> Qq17 m w = true)).card + t) :
    Qq16 M A K req:= by
  intro zs S hlen hsub hreq hpor
  have hmem: (req.map (· &&& M)).toFinset ⊆ S:= by
    intro x hx
    obtain ⟨w,hw,rfl⟩:= List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hreq w hw
  have hf:= Finset.card_le_card (Finset.filter_subset_filter (p:= (fun w=> Qq17 m w = true)) hmem)
  have hav: ∀ w ∈ S,Qq27 m (avMA m A) (w &&& m):= by
    intro w hw
    have h:= hsub hw
    obtain ⟨⟨v,hv,rfl⟩,_⟩:= (show (∃ v ∈ A,v &&& M = w) ∧ _ from by simpa [avMA] using h)
    rw [Nat.and_assoc,Nat.and_comm M m,hs]
    by_cases h: v &&& m = 0
    · exact Or.inl h
    by_cases h': v &&& m = m
    · exact Or.inr (Or.inl h')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),h,h'⟩))
  have he: (Qq5 &&& M) &&& m = Qq5 &&& m:= by rw [Nat.and_assoc,Nat.and_comm M m,hs]
  obtain ⟨b,hb',ht⟩:= liveTrace_proj_submat hs (he ▸ h0) (he ▸ h1) zs _ (avMA m A) (Qq22 hpor) hav
  rw [he] at ht
  exact hb (build_mono ht (by omega))


lemma required (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1))
    (hv: (((Qq32 M (Qq5 &&& M) L A).sublists.filter (fun l=> reqIn M A l && okRoot (2^n-1) (Qq10 L.length) (Qq13 k L) k l)).map (fun l=> (⟨0,Qq13 k L - sumC l,l⟩: St))).all (pass M n k L) = true): Qq16 M A k A:= prove_rootFreeS hc hp hv
lemma Qq9 {M k t: ℕ} {A B: List ℕ} (hb: Qq0 M B t) (hk: k ≤ t) (h: avMA M A ⊆ avMA M B): Qq0 M A k:= fun ha=> hb (build_mono (Qq26 ha h) hk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 660 (inpA 129) 3:= cert 660 4 3 [] (inpA 129) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 721600 (inpA 200) 4:= cert 721600 8 4 [] (inpA 200) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 590418 (inpA 73) 4:= cert 590418 8 4 [] (inpA 73) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 721622 (inpA 201) 7:= cert 721622 18 7 [(660,4),(721600,5),(590418,5)] (inpA 201) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 201) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 201) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 201) f2 (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 22020768 (inpA 176) 4:= cert 22020768 8 4 [] (inpA 176) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 17826353 (inpA 49) 4:= cert 17826353 8 4 [] (inpA 49) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 22020789 (inpA 177) 7:= cert 22020789 18 7 [(660,4),(22020768,5),(17826353,5)] (inpA 177) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 177) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 177) f4 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 177) f5 (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 640 (inpA 128) 0:= cert 640 1 0 [] (inpA 128) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 24871648 (inpA 248) 7:= cert 24871648 27 7 [(721600,5),(22020768,5),(640,1)] (inpA 248) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 248) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) f4 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 248) f7 (by decide +kernel)) Qq6))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9: Qq0 528 (inpA 1) 0:= cert 528 1 0 [] (inpA 1) (by decide +kernel) Qq6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f10: Qq0 20546163 (inpA 121) 7:= cert 20546163 27 7 [(590418,5),(17826353,5),(528,1)] (inpA 121) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 121) f2 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 121) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 121) f9 (by decide +kernel)) Qq6))) (by decide +kernel)
abbrev L11: List (Nat × Nat):= [(721622,8),(22020789,8),(24871648,8),(20546163,8),(660,4),(721600,5),(17826353,5),(590418,5),(22020768,5)]
abbrev G11:= Qq10 L11.length
abbrev B11:= Qq13 10 L11
abbrev N11:= 2^48-1
abbrev R11: List St:= (((Qq32 24871671 (Qq5 &&& 24871671) L11 (inpA 249)).sublists.filter (okRoot N11 G11 B11 10)).map fun l=> ⟨0,B11-sumC l,l⟩)
abbrev P11 (k: ℕ) (s: St):= !noptF 24871671 (Qq5 &&& 24871671) (24871671 ^^^ (Qq5 &&& 24871671)) N11 G11 k s.ls s.pz s.ws
abbrev K11 (k: ℕ):= kidsL 24871671 N11 G11 k
abbrev D11r0: List St:= R11
abbrev J11r0:= D11r0.flatMap (K11 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v11r0c0: (J11r0.take 4).all (P11 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma v11r0c1: (J11r0.drop 4).all (P11 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u11r0: D11r0.all (P11 10) = true:= Qq23 24871671 (Qq5 &&& 24871671) (24871671 ^^^ (Qq5 &&& 24871671)) N11 G11 7 D11r0 (by decide +kernel) (Qq7 J11r0 (P11 9) 4 v11r0c0 v11r0c1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11: R11.all (P11 10) = true:= u11r0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f11: Qq0 24871671 (inpA 249) 10:= cert 24871671 48 10 [(721622,8),(22020789,8),(24871648,8),(20546163,8),(660,4),(721600,5),(17826353,5),(590418,5),(22020768,5)] (inpA 249) (by decide +kernel) (Qq2 (Qq3 (A:= inpA 249) f3 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f6 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f8 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f10 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f0 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f1 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f5 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f2 (by decide +kernel)) (Qq2 (Qq3 (A:= inpA 249) f4 (by decide +kernel)) Qq6))))))))) z11
lemma strict: Qq0 24871671 (inpA 249) 10:= f11
lemma r505: Qq16 33522687 (inpA 505) 11 (inpA 505):= Qq14 (Qq3 (A:= inpA 505) f11 (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel)
lemma r953: Qq16 33522687 (inpA 953) 11 (inpA 953):= Qq14 (Qq11 [(0,15),(1,19),(2,17),(3,18),(4,16),(6,9),(11,14),(21,24)] (M:= 24871671) (A:= inpA 953) (by decide +kernel) (by decide +kernel) (by decide +kernel) f11) (by decide) (by decide) (by decide) (by decide +kernel)
lemma r985: Qq16 33522687 (inpA 985) 11 (inpA 985):= Qq14 (Qq11 [(0,24),(1,21),(2,22),(3,23),(4,20),(5,9),(10,14),(15,19)] (M:= 24871671) (A:= inpA 985) (by decide +kernel) (by decide +kernel) (by decide +kernel) f11) (by decide) (by decide) (by decide) (by decide +kernel)
end PEqualNP.Outside.V_meta_124005__k12_aux.OmitFour
namespace PEqualNP.Outside.V_meta_124005__k12_aux
lemma liveAllEight: Qq16 33522687 (inpA 1017) 11 (inpA 1017):= strict5Root StrictFour.strict
end PEqualNP.Outside.V_meta_124005__k12_aux
namespace PEqualNP.Outside.V_meta_124005__k12_aux.SupportCombine
abbrev testedPairs: List (Nat × Nat):= [(2,7),(5,20),(6,16),(0,4),(6,7),(3,4),(5,8),(1,4),(2,4),(5,7),(6,8),(15,16),(17,18)]
abbrev testedSupports: List Nat:= [505,761,889,953,985,1017]
abbrev distinguish (S: Finset Nat):= ∀ p ∈ testedPairs,∃ w ∈ S,w.testBit p.1 ≠ w.testBit p.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma checkList: ∀ S ∈ (avMA 33522687 (inpA 1017)).powerset,distinguish S → ∃ b ∈ testedSupports,S = avMA 33522687 (inpA b):= by decide +kernel
lemma allPairs: ∀ p ∈ testedPairs,Nat.testBit 33522687 p.1 = true ∧ Nat.testBit 33522687 p.2 = true ∧ (Nat.testBit (Qq5 &&& 33522687) p.1 ≠ Nat.testBit (Qq5 &&& 33522687) p.2):= by decide +kernel
lemma allNonFlat: ∀ b ∈ testedSupports,∀ r ∈ inpA b,r &&& 33522687 ∈ avMA 33522687 (inpA b):= by decide +kernel
lemma assemble (c505: Qq16 33522687 (inpA 505) 11 (inpA 505)) (c761: Qq16 33522687 (inpA 761) 11 (inpA 761)) (c889: Qq16 33522687 (inpA 889) 11 (inpA 889)) (c953: Qq16 33522687 (inpA 953) 11 (inpA 953)) (c985: Qq16 33522687 (inpA 985) 11 (inpA 985)) (c1017: Qq16 33522687 (inpA 1017) 11 (inpA 1017)): Qq0 33522687 (inpA 1017) 11:= by
  have allCases: ∀ b ∈ testedSupports,Qq16 33522687 (inpA b) 11 (inpA b):= (Qq2 c505 (Qq2 c761 (Qq2 c889 (Qq2 c953 (Qq2 c985 (Qq2 c1017 Qq6))))))
  intro h
  obtain ⟨zs,hz,S,hs,hp⟩:= exists_min_por h
  have distinguishS: distinguish S:= by
    intro p hp'
    obtain ⟨p0,p1,p2⟩:= allPairs p hp'
    exact liveTrace_separates (fun w: Nat=> w.testBit p.1 ≠ w.testBit p.2) p2
      (bopM_sep _ _ _) (uopM_sep _ _ _ p0 p1) (Qq22 hp)
  obtain ⟨b,hb,rfl⟩:= checkList S (Finset.mem_powerset.mpr hs) distinguishS
  exact allCases b hb zs _ hz (Finset.Subset.refl _) (allNonFlat b hb) hp
end PEqualNP.Outside.V_meta_124005__k12_aux.SupportCombine
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
theorem shareSlice (x y : List St) (p : St → Bool) (h : x = y) (hp : x.all p = true) : y.all p = true := h ▸ hp
abbrev L: List (Nat × Nat):= [(984030,8),(16220640,8),(30409661,8),(1016831,9),(16220655,9),(29197179,9),(31359933,9),(32441310,9),(32506879,9),(33522656,9),(24871671,10),(792,4),(825,5),(858,5),(891,6)]
abbrev gd:= Qq10 L.length
abbrev K (k: Nat):= kidsL 33522687 (2^91-1) gd k
abbrev P (k: Nat) (st: St):= !noptF 33522687 23757423 9765264 (2^91-1) gd k st.ls st.pz st.ws
lemma E (k: Nat) (st: St) (hn: isGoalW 23757423 st.ws = false) (hc: (K (k+2) st).all (P (k+2)) = true): P (k+3) st = true:= by
  have h:= Qq23 33522687 23757423 9765264 (2^91-1) gd k [st] (by simp [hn]) (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using hc)
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using h
abbrev seg (l: List St) (p: St → Bool) (start count: Nat):= ((l.drop start).take count).all p = true
abbrev tailB (l: List St) (p: St → Bool) (start: Nat):= (l.drop start).all p = true
abbrev w0: W:= ⟨31,268435455,(16909320*2^60+72624976668147841),266321790,(16909320*2^60+72624976932355966),18014398509482048,0,18014398509482048⟩
abbrev w1: W:= ⟨1015808,(1023*2^60+1152358554653425664),(405823681*2^60+590077935428701208),(830*2^60+562387003467890688),(405824318*2^60+562493387711056920),(17043520*2^60+281474976714752),0,(17043520*2^60+281474976714752)⟩
abbrev w2: W:= ⟨32505856,(2147482624*2^60+0),(1623294726*2^60+54468732501110880),(524188672*2^60+0),(524189446*2^60+54468732501110880),(17043520*2^60+262145),0,(17043520*2^60+262145)⟩
abbrev w3: W:= ⟨1081377,71494678175809663,(541098242*2^60+18156244167036960),53480271076393055,(541098242*2^60+53622108144013407),(262208*2^60+4398046511105),0,(262208*2^60+4398046511105)⟩
abbrev w4: W:= ⟨2162754,(130048*2^60+4363686788992),(135274560*2^60+580999813345182728),(121856*2^60+4088808881024),(135388224*2^60+581003627276155784),(4160*2^60+68719480832),0,(4160*2^60+68719480832)⟩
abbrev w5: W:= ⟨4325508,(16646151*2^60+1080863910570999808),(33818640*2^60+145249953336295682),(16384007*2^60+936748722495111168),(49940503*2^60+937883487755518210),(17043520*2^60+1073741824),0,(17043520*2^60+1073741824)⟩
abbrev w6: W:= ⟨17302032,(2130707448*2^60+558551906910208),(16909320*2^60+72624976668147841),(2113930224*2^60+554153860399104),(2114062320*2^60+73174732482035841),16777280,0,16777280⟩
abbrev s0: St:= ⟨0,(579479713*2^60+603911264317872225),[w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w7: W:= ⟨1015839,(1023*2^60+1152358554921861119),(422733001*2^60+662702912096849049),(822*2^60+489766459692135270),(422733622*2^60+489877276559258470),0,0,0⟩
abbrev s1: St:= ⟨1015839,(579479713*2^60+585896865808390177),[w7,w0,w2,w3,w4,w5,w6]⟩
abbrev s2: St:= ⟨1015839,(562436193*2^60+603629789341157473),[w7,w1,w2,w3,w4,w5,w6]⟩
abbrev s3: St:= ⟨1015839,(562436193*2^60+585615390831675425),[w7,w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w8: W:= ⟨32505887,(2147482624*2^60+268435455),(1640204046*2^60+127093709169258721),(507279360*2^60+63409950),(507280142*2^60+127093709027643166),0,0,0⟩
abbrev s4: St:= ⟨32505887,(579479713*2^60+585896865808390177),[w8,w0,w1,w3,w4,w5,w6]⟩
abbrev s5: St:= ⟨32505887,(562436193*2^60+603911264317610080),[w8,w2,w1,w3,w4,w5,w6]⟩
abbrev s6: St:= ⟨32505887,(562436193*2^60+585896865808128032),[w8,w0,w2,w1,w3,w4,w5,w6]⟩
abbrev w9: W:= ⟨1081407,71494678444244991,(558007562*2^60+90781220835184801),52917321053220702,(558007562*2^60+125121184497381214),0,0,0⟩
abbrev s7: St:= ⟨1081407,(579479713*2^60+603911264317872225),[w9,w1,w2,w4,w5,w6]⟩
abbrev s8: St:= ⟨1081407,(579479713*2^60+585896865808390177),[w9,w0,w1,w2,w4,w5,w6]⟩
abbrev s9: St:= ⟨1081407,(579217505*2^60+603906866271361120),[w9,w3,w1,w2,w4,w5,w6]⟩
abbrev s10: St:= ⟨1081407,(579217505*2^60+585892467761879072),[w9,w0,w3,w1,w2,w4,w5,w6]⟩
abbrev w10: W:= ⟨2162783,(130048*2^60+4363955208191),(152183880*2^60+653624790013330569),(120832*2^60+4054698539894),(152295496*2^60+653628535455202166),0,0,0⟩
abbrev s11: St:= ⟨2162783,(579479713*2^60+603911264317872225),[w10,w1,w2,w3,w5,w6]⟩
abbrev s12: St:= ⟨2162783,(579479713*2^60+585896865808390177),[w10,w0,w1,w2,w3,w5,w6]⟩
abbrev s13: St:= ⟨2162783,(579475553*2^60+603911195598391393),[w10,w4,w1,w2,w3,w5,w6]⟩
abbrev s14: St:= ⟨2162783,(579475553*2^60+585896797088909345),[w10,w0,w4,w1,w2,w3,w5,w6]⟩
abbrev w11: W:= ⟨4325535,(16646151*2^60+1080863910837354495),(50727960*2^60+217874930004443523),(16252935*2^60+864691128717229692),(66587679*2^60+866393276601548412),0,0,0⟩
abbrev s15: St:= ⟨4325535,(579479713*2^60+585896865808390177),[w11,w0,w1,w2,w3,w4,w6]⟩
abbrev s16: St:= ⟨4325535,(562436193*2^60+585896864734648353),[w11,w0,w5,w1,w2,w3,w4,w6]⟩
abbrev w12: W:= ⟨33521664,(2147483647*2^60+1152358554653425664),(2029118407*2^60+644546667929812088),(118365240*2^60+508343807939444736),(118365240*2^60+508875729155275896),(17043520*2^60+0),0,(17043520*2^60+0)⟩
abbrev s17: St:= ⟨33521664,(562436193*2^60+603629789341157473),[w12,w1,w0,w3,w4,w5,w6]⟩
abbrev s18: St:= ⟨33521664,(562436193*2^60+603911264317610080),[w12,w2,w0,w3,w4,w5,w6]⟩
abbrev s19: St:= ⟨33521664,(545392673*2^60+603629789340895328),[w12,w1,w2,w0,w3,w4,w5,w6]⟩
abbrev w13: W:= ⟨2064417,(1023*2^60+1152358588744728703),(946921923*2^60+608234179595738168),(572*2^60+544372624017326151),(946922044*2^60+544620838885661767),(262208*2^60+0),0,(262208*2^60+0)⟩
abbrev s20: St:= ⟨2064417,(579217505*2^60+603906866271361120),[w13,w3,w0,w2,w4,w5,w6]⟩
abbrev s21: St:= ⟨2064417,(562173985*2^60+603625391294646368),[w13,w1,w3,w0,w2,w4,w5,w6]⟩
abbrev w14: W:= ⟨3113026,(131071*2^60+1152362918340214656),(405823681*2^60+590077935428701208),(106302*2^60+562390542520955776),(405905214*2^60+562496102130398104),(4160*2^60+4096),0,(4160*2^60+4096)⟩
abbrev s22: St:= ⟨3113026,(562436193*2^60+603629789341157473),[w14,w1,w0,w2,w3,w5,w6]⟩
abbrev w15: W:= ⟨5210244,(16647167*2^60+1152358554655506432),(439642321*2^60+735327888764996890),(13239086*2^60+417145915486846976),(449473326*2^60+417261165083184410),(17043520*2^60+0),0,(17043520*2^60+0)⟩
abbrev s23: St:= ⟨5210244,(545392673*2^60+603629788267415649),[w15,w1,w5,w0,w2,w3,w4,w6]⟩
abbrev w16: W:= ⟨17793552,(2130707455*2^60+1152917106560335872),(422733001*2^60+662702912096849049),(1711276854*2^60+490215060220674048),(1714579254*2^60+490215925977861273),0,0,0⟩
abbrev s24: St:= ⟨17793552,(579479713*2^60+603911264301094945),[w16,w6,w0,w2,w3,w4,w5]⟩
abbrev s25: St:= ⟨17793552,(562436193*2^60+603629789324380193),[w16,w1,w6,w0,w2,w3,w4,w5]⟩
abbrev w17: W:= ⟨32538657,(2147482624*2^60+71494678175809663),(1623294726*2^60+54468732501110880),(524188672*2^60+17451456877559839),(524189446*2^60+17876968080420895),(262208*2^60+1),0,(262208*2^60+1)⟩
abbrev s26: St:= ⟨32538657,(562436193*2^60+603911264317610080),[w17,w2,w0,w1,w4,w5,w6]⟩
abbrev w18: W:= ⟨32571458,(2147482624*2^60+4363686788992),(1758569286*2^60+635468545846293608),(388914176*2^60+790273985408),(388915014*2^60+635465762707475432),(4160*2^60+0),0,(4160*2^60+0)⟩
abbrev s27: St:= ⟨32571458,(579475553*2^60+603911195598391393),[w18,w4,w0,w1,w3,w5,w6]⟩
abbrev s28: St:= ⟨32571458,(562432033*2^60+603911195598129248),[w18,w2,w4,w0,w1,w3,w5,w6]⟩
abbrev w19: W:= ⟨32637060,(2147482631*2^60+1080863910570999808),(1657113366*2^60+199718685837406562),(490370049*2^60+936748722493538304),(490370833*2^60+992352220253483362),(17043520*2^60+0),0,(17043520*2^60+0)⟩
abbrev s29: St:= ⟨32637060,(545392673*2^60+603911263243868256),[w19,w2,w5,w0,w1,w3,w4,w6]⟩
abbrev w20: W:= ⟨33030672,(2147483640*2^60+558551906910208),(1640204046*2^60+127093709169258721),(507279600*2^60+131941395333120),(507279606*2^60+126799040053014753),0,0,0⟩
abbrev s30: St:= ⟨33030672,(579479713*2^60+603911264301094945),[w20,w6,w0,w1,w3,w4,w5]⟩
abbrev s31: St:= ⟨33030672,(562436193*2^60+603911264300832800),[w20,w2,w6,w0,w1,w3,w4,w5]⟩
abbrev w21: W:= ⟨3244131,(130048*2^60+71499041862598655),(676372802*2^60+599156057512219688),(89088*2^60+48979658598788055),(676420930*2^60+625616332847197143),(64*2^60+0),0,(64*2^60+0)⟩
abbrev s32: St:= ⟨3244131,(579217505*2^60+603906866271361120),[w21,w3,w0,w1,w2,w5,w6]⟩
abbrev s33: St:= ⟨3244131,(579475553*2^60+603911195598391393),[w21,w4,w0,w1,w2,w5,w6]⟩
abbrev s34: St:= ⟨3244131,(579213345*2^60+603906797551880288),[w21,w3,w4,w0,w1,w2,w5,w6]⟩
abbrev w22: W:= ⟨5406885,(16646151*2^60+1152358588746809471),(574916882*2^60+163406197503332642),(12189701*2^60+989103093127266397),(582650133*2^60+989253795011055965),(262208*2^60+0),0,(262208*2^60+0)⟩
abbrev s35: St:= ⟨5406885,(579217505*2^60+603906866271361120),[w22,w3,w0,w1,w2,w4,w6]⟩
abbrev s36: St:= ⟨5406885,(562436193*2^60+603911263244130401),[w22,w5,w0,w1,w2,w4,w6]⟩
abbrev s37: St:= ⟨5406885,(562173985*2^60+603906865197619296),[w22,w3,w5,w0,w1,w2,w4,w6]⟩
abbrev w23: W:= ⟨18383409,(2130707448*2^60+72053230082719871),(558007562*2^60+90781220835184801),(1577059056*2^60+53330737226580062),(1581418226*2^60+125389465205625054),0,0,0⟩
abbrev s38: St:= ⟨18383409,(579217505*2^60+603906866271361120),[w23,w3,w0,w1,w2,w4,w5]⟩
abbrev s39: St:= ⟨18383409,(579479713*2^60+603911264301094945),[w23,w6,w0,w1,w2,w4,w5]⟩
abbrev s40: St:= ⟨18383409,(579217505*2^60+603906866254583840),[w23,w3,w6,w0,w1,w2,w4,w5]⟩
abbrev w24: W:= ⟨6488262,(16776199*2^60+1080868274257788800),(169093200*2^60+726249766681478410),(15455239*2^60+360291990280960640),(183227479*2^60+365965472985610890),(4160*2^60+0),0,(4160*2^60+0)⟩
abbrev s41: St:= ⟨6488262,(579475553*2^60+603911195598391393),[w24,w4,w0,w1,w2,w3,w6]⟩
abbrev s42: St:= ⟨6488262,(562436193*2^60+603911263244130401),[w24,w5,w0,w1,w2,w3,w6]⟩
abbrev s43: St:= ⟨6488262,(562432033*2^60+603911194524649569),[w24,w4,w5,w0,w1,w2,w3,w6]⟩
abbrev w25: W:= ⟨19464786,(2130837496*2^60+562915593699200),(152183880*2^60+653624790013330569),(1979833264*2^60+523023937452800),(1981012912*2^60+654107922294536969),0,0,0⟩
abbrev s44: St:= ⟨19464786,(579475553*2^60+603911195598391393),[w25,w4,w0,w1,w2,w3,w5]⟩
abbrev s45: St:= ⟨19464786,(579479713*2^60+603911264301094945),[w25,w6,w0,w1,w2,w3,w5]⟩
abbrev s46: St:= ⟨19464786,(579475553*2^60+603911195581614113),[w25,w4,w6,w0,w1,w2,w3,w5]⟩
abbrev w26: W:= ⟨21627540,(2147353599*2^60+1081422462477910016),(50727960*2^60+217874930004443523),(2096628711*2^60+865236486224543744),(2096631783*2^60+866925439975620995),0,0,0⟩
abbrev s47: St:= ⟨21627540,(562436193*2^60+603911263244130401),[w26,w5,w0,w1,w2,w3,w4]⟩
abbrev s48: St:= ⟨21627540,(579479713*2^60+603911264301094945),[w26,w6,w0,w1,w2,w3,w4]⟩
abbrev s49: St:= ⟨21627540,(562436193*2^60+603911263227353121),[w26,w5,w6,w0,w1,w2,w3,w4]⟩
abbrev w27: W:= ⟨33522656,(2147483647*2^60+1152921504338411520),(2130574327*2^60+1080296527938699134),(16909320*2^60+72624976666034176),(16909320*2^60+72624976932355966),0,18014398509482048,18014398509482048⟩
abbrev s50: St:= ⟨33522656,(579479713*2^60+585896865808390177),[w27,w1,w2,w3,w4,w5,w6]⟩
abbrev w28: W:= ⟨32506879,(2147482624*2^60+562949953421311),(1741659966*2^60+562843569178145767),(405823488*2^60+106384243166232),(405824318*2^60+562493387711056920),0,(17043520*2^60+281474976714752),(17043520*2^60+281474976714752)⟩
abbrev s51: St:= ⟨32506879,(562436193*2^60+603629789341157473),[w28,w0,w2,w3,w4,w5,w6]⟩
abbrev w29: W:= ⟨1016831,(1023*2^60+1152921504606846975),(524188921*2^60+1098452772105736095),(774*2^60+54468732501110880),(524189446*2^60+54468732501110880),0,(17043520*2^60+262145),(17043520*2^60+262145)⟩
abbrev s52: St:= ⟨1016831,(562436193*2^60+603911264317610080),[w29,w0,w1,w3,w4,w5,w6]⟩
abbrev w30: W:= ⟨32441310,(2147483647*2^60+1081426826431037312),(1606385405*2^60+1134765260439810015),(541098242*2^60+141837067620352),(541098242*2^60+53622108144013407),0,(262208*2^60+4398046511105),(262208*2^60+4398046511105)⟩
abbrev s53: St:= ⟨32441310,(579217505*2^60+603906866271361120),[w30,w0,w1,w2,w4,w5,w6]⟩
abbrev w31: W:= ⟨31359933,(2147353599*2^60+1152917140920057983),(2012209087*2^60+571921691261664247),(135266368*2^60+580999538467274760),(135388224*2^60+581003627276155784),0,(4160*2^60+68719480832),(4160*2^60+68719480832)⟩
abbrev s54: St:= ⟨31359933,(579475553*2^60+603911195598391393),[w31,w0,w1,w2,w3,w5,w6]⟩
abbrev w32: W:= ⟨29197179,(2130837496*2^60+72057594035847167),(2113665007*2^60+1007671551270551293),(33556496*2^60+1134765260407042),(49940503*2^60+937883487755518210),0,(17043520*2^60+1073741824),(17043520*2^60+1073741824)⟩
abbrev s55: St:= ⟨29197179,(562436193*2^60+603911263244130401),[w32,w0,w1,w2,w3,w4,w6]⟩
abbrev w33: W:= ⟨16220655,(16776199*2^60+1152362952699936767),(2130574327*2^60+1080296527938699134),(132096*2^60+72620578621636737),(2114062320*2^60+73174732482035841),0,16777280,16777280⟩
abbrev s56: St:= ⟨16220655,(579479713*2^60+603911264301094945),[w33,w0,w1,w2,w3,w4,w5]⟩
abbrev cs: List St:= [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma cs_eq: K 10 s0 = cs:= by rfl
abbrev iw:= Qq32 33522687 23757423 L (inpA 761)
abbrev init: St:= ⟨0,Qq13 11 L - sumC iw,iw⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma exactSeed: init = s0:= by rfl
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Lane761
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
abbrev L0: List (ℕ × ℕ):= []
abbrev R0:= rows 858 8 4 L0 (inpA 761)
abbrev P0:= pass 858 8 4 L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0: R0.all P0 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 858 (inpA 761) 4:= cert 858 8 4 L0 (inpA 761) (by decide +kernel) Qq6 z0
abbrev L1: List (ℕ × ℕ):= []
abbrev R1:= rows 918428 20 5 L1 (inpA 761)
abbrev P1:= pass 918428 20 5 L1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1: R1.all P1 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 918428 (inpA 761) 5:= cert 918428 20 5 L1 (inpA 761) (by decide +kernel) Qq6 z1
abbrev L2: List (ℕ × ℕ):= []
abbrev R2:= rows 196800 4 3 L2 (inpA 761)
abbrev P2:= pass 196800 4 3 L2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2: R2.all P2 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 196800 (inpA 761) 3:= cert 196800 4 3 L2 (inpA 761) (by decide +kernel) Qq6 z2
abbrev L3: List (ℕ × ℕ):= [(858,5),(918428,6),(196800,4)]
abbrev R3:= rows 984030 35 7 L3 (inpA 761)
abbrev P3:= pass 984030 35 7 L3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3: R3.all P3 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 984030 (inpA 761) 7:= cert 984030 35 7 L3 (inpA 761) (by decide +kernel) (Qq2 f0 (Qq2 f1 (Qq2 f2 Qq6))) z3
abbrev L4: List (ℕ × ℕ):= []
abbrev R4:= rows 16220640 36 7 L4 (inpA 761)
abbrev P4:= pass 16220640 36 7 L4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4: R4.all P4 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 16220640 (inpA 761) 7:= cert 16220640 36 7 L4 (inpA 761) (by decide +kernel) Qq6 z4
abbrev L5: List (ℕ × ℕ):= []
abbrev R5:= rows 825 8 4 L5 (inpA 761)
abbrev P5:= pass 825 8 4 L5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z5: R5.all P5 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 825 (inpA 761) 4:= cert 825 8 4 L5 (inpA 761) (by decide +kernel) Qq6 z5
abbrev L6: List (ℕ × ℕ):= []
abbrev R6:= rows 29361052 20 5 L6 (inpA 761)
abbrev P6:= pass 29361052 20 5 L6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z6: R6.all P6 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 29361052 (inpA 761) 5:= cert 29361052 20 5 L6 (inpA 761) (by decide +kernel) Qq6 z6
abbrev L7: List (ℕ × ℕ):= []
abbrev R7:= rows 5243040 4 3 L7 (inpA 761)
abbrev P7:= pass 5243040 4 3 L7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7: R7.all P7 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 5243040 (inpA 761) 3:= cert 5243040 4 3 L7 (inpA 761) (by decide +kernel) Qq6 z7
abbrev L8: List (ℕ × ℕ):= [(825,5),(29361052,6),(5243040,4)]
abbrev R8:= rows 30409661 35 7 L8 (inpA 761)
abbrev P8:= pass 30409661 35 7 L8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8: R8.all P8 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 30409661 (inpA 761) 7:= cert 30409661 35 7 L8 (inpA 761) (by decide +kernel) (Qq2 f5 (Qq2 f6 (Qq2 f7 Qq6))) z8
abbrev L9: List (ℕ × ℕ):= [(984030,8)]
abbrev R9:= rows 1016831 50 8 L9 (inpA 761)
abbrev P9:= pass 1016831 50 8 L9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9: R9.all P9 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f9: Qq0 1016831 (inpA 761) 8:= cert 1016831 50 8 L9 (inpA 761) (by decide +kernel) (Qq2 f3 Qq6) z9
abbrev L10: List (ℕ × ℕ):= [(16220640,8)]
abbrev R10:= rows 16220655 60 8 L10 (inpA 761)
abbrev P10:= pass 16220655 60 8 L10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10: R10.all P10 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f10: Qq0 16220655 (inpA 761) 8:= cert 16220655 60 8 L10 (inpA 761) (by decide +kernel) (Qq2 f4 Qq6) z10
abbrev L11: List (ℕ × ℕ):= []
abbrev R11:= rows 852826 20 5 L11 (inpA 761)
abbrev P11:= pass 852826 20 5 L11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11: R11.all P11 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f11: Qq0 852826 (inpA 761) 5:= cert 852826 20 5 L11 (inpA 761) (by decide +kernel) Qq6 z11
abbrev L12: List (ℕ × ℕ):= []
abbrev R12:= rows 26215225 20 5 L12 (inpA 761)
abbrev P12:= pass 26215225 20 5 L12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12: R12.all P12 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f12: Qq0 26215225 (inpA 761) 5:= cert 26215225 20 5 L12 (inpA 761) (by decide +kernel) Qq6 z12
abbrev L13: List (ℕ × ℕ):= []
abbrev R13:= rows 11895136 20 4 L13 (inpA 761)
abbrev P13:= pass 11895136 20 4 L13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13: R13.all P13 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f13: Qq0 11895136 (inpA 761) 4:= cert 11895136 20 4 L13 (inpA 761) (by decide +kernel) Qq6 z13
abbrev L14: List (ℕ × ℕ):= [(852826,6),(26215225,6),(11895136,5)]
abbrev R14:= rows 29197179 60 8 L14 (inpA 761)
abbrev P14:= pass 29197179 60 8 L14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z14: R14.all P14 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f14: Qq0 29197179 (inpA 761) 8:= cert 29197179 60 8 L14 (inpA 761) (by decide +kernel) (Qq2 f11 (Qq2 f12 (Qq2 f13 Qq6))) z14
abbrev L15: List (ℕ × ℕ):= [(30409661,8)]
abbrev R15:= rows 31359933 60 8 L15 (inpA 761)
abbrev P15:= pass 31359933 60 8 L15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z15: R15.all P15 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f15: Qq0 31359933 (inpA 761) 8:= cert 31359933 60 8 L15 (inpA 761) (by decide +kernel) (Qq2 f8 Qq6) z15
abbrev L16: List (ℕ × ℕ):= [(984030,8)]
abbrev R16:= rows 32441310 60 8 L16 (inpA 761)
abbrev P16:= pass 32441310 60 8 L16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z16: R16.all P16 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f16: Qq0 32441310 (inpA 761) 8:= cert 32441310 60 8 L16 (inpA 761) (by decide +kernel) (Qq2 f3 Qq6) z16
abbrev L17: List (ℕ × ℕ):= [(30409661,8)]
abbrev R17:= rows 32506879 50 8 L17 (inpA 761)
abbrev P17:= pass 32506879 50 8 L17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z17: R17.all P17 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f17: Qq0 32506879 (inpA 761) 8:= cert 32506879 50 8 L17 (inpA 761) (by decide +kernel) (Qq2 f8 Qq6) z17
abbrev L18: List (ℕ × ℕ):= [(16220640,8)]
abbrev R18:= rows 33522656 54 8 L18 (inpA 761)
abbrev P18:= pass 33522656 54 8 L18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z18: R18.all P18 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f18: Qq0 33522656 (inpA 761) 8:= cert 33522656 54 8 L18 (inpA 761) (by decide +kernel) (Qq2 f4 Qq6) z18
abbrev L19: List (ℕ × ℕ):= []
abbrev R19:= rows 660 4 3 L19 (inpA 761)
abbrev P19:= pass 660 4 3 L19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19: R19.all P19 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f19: Qq0 660 (inpA 761) 3:= cert 660 4 3 L19 (inpA 761) (by decide +kernel) Qq6 z19
abbrev L20: List (ℕ × ℕ):= []
abbrev R20:= rows 693 8 4 L20 (inpA 761)
abbrev P20:= pass 693 8 4 L20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20: R20.all P20 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f20: Qq0 693 (inpA 761) 4:= cert 693 8 4 L20 (inpA 761) (by decide +kernel) Qq6 z20
abbrev L21: List (ℕ × ℕ):= []
abbrev R21:= rows 726 8 4 L21 (inpA 761)
abbrev P21:= pass 726 8 4 L21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z21: R21.all P21 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f21: Qq0 726 (inpA 761) 4:= cert 726 8 4 L21 (inpA 761) (by decide +kernel) Qq6 z21
abbrev L22: List (ℕ × ℕ):= []
abbrev R22:= rows 229600 8 4 L22 (inpA 761)
abbrev P22:= pass 229600 8 4 L22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22: R22.all P22 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f22: Qq0 229600 (inpA 761) 4:= cert 229600 8 4 L22 (inpA 761) (by decide +kernel) Qq6 z22
abbrev L23: List (ℕ × ℕ):= []
abbrev R23:= rows 721600 8 4 L23 (inpA 761)
abbrev P23:= pass 721600 8 4 L23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z23: R23.all P23 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f23: Qq0 721600 (inpA 761) 4:= cert 721600 8 4 L23 (inpA 761) (by decide +kernel) Qq6 z23
abbrev L24: List (ℕ × ℕ):= []
abbrev R24:= rows 22020768 8 4 L24 (inpA 761)
abbrev P24:= pass 22020768 8 4 L24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z24: R24.all P24 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f24: Qq0 22020768 (inpA 761) 4:= cert 22020768 8 4 L24 (inpA 761) (by decide +kernel) Qq6 z24
abbrev L25: List (ℕ × ℕ):= []
abbrev R25:= rows 7340256 8 4 L25 (inpA 761)
abbrev P25:= pass 7340256 8 4 L25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z25: R25.all P25 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f25: Qq0 7340256 (inpA 761) 4:= cert 7340256 8 4 L25 (inpA 761) (by decide +kernel) Qq6 z25
abbrev L26: List (ℕ × ℕ):= [(660,4),(196800,4),(5243040,4),(693,5),(726,5),(229600,5),(721600,5),(22020768,5),(7340256,5)]
abbrev R26:= rows 24871671 48 9 L26 (inpA 761)
abbrev P26:= pass 24871671 48 9 L26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z26: R26.all P26 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f26: Qq0 24871671 (inpA 761) 9:= cert 24871671 48 9 L26 (inpA 761) (by decide +kernel) (Qq2 f19 (Qq2 f2 (Qq2 f7 (Qq2 f20 (Qq2 f21 (Qq2 f22 (Qq2 f23 (Qq2 f24 (Qq2 f25 Qq6))))))))) z26
abbrev L27: List (ℕ × ℕ):= []
abbrev R27:= rows 792 4 3 L27 (inpA 761)
abbrev P27:= pass 792 4 3 L27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z27: R27.all P27 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f27: Qq0 792 (inpA 761) 3:= cert 792 4 3 L27 (inpA 761) (by decide +kernel) Qq6 z27
abbrev L28: List (ℕ × ℕ):= []
abbrev R28:= rows 891 12 5 L28 (inpA 761)
abbrev P28:= pass 891 12 5 L28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28: R28.all P28 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f28: Qq0 891 (inpA 761) 5:= cert 891 12 5 L28 (inpA 761) (by decide +kernel) Qq6 z28
lemma selected: ∀ x ∈ Small761.L,Qq0 x.1 (inpA 761) (x.2-1):= (Qq2 f3 (Qq2 f4 (Qq2 f8 (Qq2 f9 (Qq2 f10 (Qq2 f14 (Qq2 f15 (Qq2 f16 (Qq2 f17 (Qq2 f18 (Qq2 f26 (Qq2 f27 (Qq2 f5 (Qq2 f0 (Qq2 f28 Qq6)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_of (hx: Small761.P 11 Small761.init = true): Qq16 33522687 (inpA 761) 11 (inpA 761):= by
  apply prove_rootFreeS (target:= 23757423) (ngoal:= 9765264) (m60:= 2^91-1) (guard:= Qq10 Small761.L.length) (binit:= Qq13 11 Small761.L) (lanes:= Small761.L) (by decide +kernel) selected
  have eqr: ((Qq32 33522687 23757423 Small761.L (inpA 761)).sublists.filter (fun l=> reqIn 33522687 (inpA 761) l && okRoot (2^91-1) (Qq10 Small761.L.length) (Qq13 11 Small761.L) 11 l)).map (fun w=> (⟨0,Nat.sub (Qq13 11 Small761.L) (sumC w),w⟩: St)) = [Small761.init]:= by rfl
  rw [eqr]; change (Small761.P 11 Small761.init && true) = true
  rw [hx]; rfl
end PEqualNP.Outside.V_meta_124005__k12_aux.Lane761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
abbrev k0:= K 9 s1
set_option maxRecDepth 50000 in
lemma v0z0: seg k0 (P 9) 0 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z1: seg k0 (P 9) 6 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z2: seg k0 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z3: seg k0 (P 9) 11 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z4: seg k0 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z5: seg k0 (P 9) 13 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z6: seg k0 (P 9) 18 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z7: seg k0 (P 9) 19 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z8: seg k0 (P 9) 21 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z9: seg k0 (P 9) 22 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z10: seg k0 (P 9) 25 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z11: seg k0 (P 9) 28 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z12: tailB k0 (P 9) 34:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z0: P 10 s1 = true:= E 7 s1 (by decide +kernel) (Qq7 k0 (P 9) 6 v0z0 (Qq1 k0 (P 9) 6 4 v0z1 (Qq1 k0 (P 9) 10 1 v0z2 (Qq1 k0 (P 9) 11 1 v0z3 (Qq1 k0 (P 9) 12 1 v0z4 (Qq1 k0 (P 9) 13 5 v0z5 (Qq1 k0 (P 9) 18 1 v0z6 (Qq1 k0 (P 9) 19 2 v0z7 (Qq1 k0 (P 9) 21 1 v0z8 (Qq1 k0 (P 9) 22 3 v0z9 (Qq1 k0 (P 9) 25 3 v0z10 (Qq1 k0 (P 9) 28 6 v0z11 v0z12))))))))))))
abbrev k1:= K 9 s2
set_option maxRecDepth 50000 in
lemma v1z0: seg k1 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z1: seg k1 (P 9) 5 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z2: seg k1 (P 9) 6 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z3: seg k1 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z4: seg k1 (P 9) 17 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z5: seg k1 (P 9) 22 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z6: tailB k1 (P 9) 27:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z1: P 10 s2 = true:= E 7 s2 (by decide +kernel) (Qq7 k1 (P 9) 5 v1z0 (Qq1 k1 (P 9) 5 1 v1z1 (Qq1 k1 (P 9) 6 5 v1z2 (Qq1 k1 (P 9) 11 6 v1z3 (Qq1 k1 (P 9) 17 5 v1z4 (Qq1 k1 (P 9) 22 5 v1z5 v1z6))))))
abbrev k2:= K 9 s3
set_option maxRecDepth 50000 in
lemma v2z0: seg k2 (P 9) 0 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z1: seg k2 (P 9) 9 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z2: seg k2 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z3: seg k2 (P 9) 13 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z4: tailB k2 (P 9) 20:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z2: P 10 s3 = true:= E 7 s3 (by decide +kernel) (Qq7 k2 (P 9) 9 v2z0 (Qq1 k2 (P 9) 9 2 v2z1 (Qq1 k2 (P 9) 11 2 v2z2 (Qq1 k2 (P 9) 13 7 v2z3 v2z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z3: P 10 s4 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z4: P 10 s5 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z5: P 10 s6 = true:= by decide +kernel
abbrev k6:= K 9 s7
set_option maxRecDepth 50000 in
lemma v6z0: seg k6 (P 9) 0 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z1: seg k6 (P 9) 1 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z2: seg k6 (P 9) 2 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z3: seg k6 (P 9) 4 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z4: seg k6 (P 9) 5 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z5: seg k6 (P 9) 6 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z6: seg k6 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z7: seg k6 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z8: seg k6 (P 9) 9 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z9: seg k6 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z10: seg k6 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z11: seg k6 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z12: seg k6 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z13: seg k6 (P 9) 16 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z14: seg k6 (P 9) 20 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z15: seg k6 (P 9) 22 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z16: seg k6 (P 9) 23 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z17: seg k6 (P 9) 24 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z18: seg k6 (P 9) 26 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z19: seg k6 (P 9) 27 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z20: seg k6 (P 9) 28 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z21: seg k6 (P 9) 29 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z22: seg k6 (P 9) 30 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z23: seg k6 (P 9) 31 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z24: seg k6 (P 9) 32 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z25: tailB k6 (P 9) 35:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z6: P 10 s7 = true:= E 7 s7 (by decide +kernel) (Qq7 k6 (P 9) 1 v6z0 (Qq1 k6 (P 9) 1 1 v6z1 (Qq1 k6 (P 9) 2 2 v6z2 (Qq1 k6 (P 9) 4 1 v6z3 (Qq1 k6 (P 9) 5 1 v6z4 (Qq1 k6 (P 9) 6 1 v6z5 (Qq1 k6 (P 9) 7 1 v6z6 (Qq1 k6 (P 9) 8 1 v6z7 (Qq1 k6 (P 9) 9 2 v6z8 (Qq1 k6 (P 9) 11 2 v6z9 (Qq1 k6 (P 9) 13 1 v6z10 (Qq1 k6 (P 9) 14 1 v6z11 (Qq1 k6 (P 9) 15 1 v6z12 (Qq1 k6 (P 9) 16 4 v6z13 (Qq1 k6 (P 9) 20 2 v6z14 (Qq1 k6 (P 9) 22 1 v6z15 (Qq1 k6 (P 9) 23 1 v6z16 (Qq1 k6 (P 9) 24 2 v6z17 (Qq1 k6 (P 9) 26 1 v6z18 (Qq1 k6 (P 9) 27 1 v6z19 (Qq1 k6 (P 9) 28 1 v6z20 (Qq1 k6 (P 9) 29 1 v6z21 (Qq1 k6 (P 9) 30 1 v6z22 (Qq1 k6 (P 9) 31 1 v6z23 (Qq1 k6 (P 9) 32 3 v6z24 v6z25)))))))))))))))))))))))))
abbrev k7:= K 9 s8
set_option maxRecDepth 50000 in
lemma v7z0: seg k7 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z1: seg k7 (P 9) 4 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z2: seg k7 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z3: seg k7 (P 9) 11 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z4: seg k7 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z5: seg k7 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z6: seg k7 (P 9) 14 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z7: seg k7 (P 9) 19 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z8: tailB k7 (P 9) 25:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z7: P 10 s8 = true:= E 7 s8 (by decide +kernel) (Qq7 k7 (P 9) 4 v7z0 (Qq1 k7 (P 9) 4 6 v7z1 (Qq1 k7 (P 9) 10 1 v7z2 (Qq1 k7 (P 9) 11 1 v7z3 (Qq1 k7 (P 9) 12 1 v7z4 (Qq1 k7 (P 9) 13 1 v7z5 (Qq1 k7 (P 9) 14 5 v7z6 (Qq1 k7 (P 9) 19 6 v7z7 v7z8))))))))
abbrev k8:= K 9 s9
set_option maxRecDepth 50000 in
lemma v8z0: seg k8 (P 9) 0 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z1: seg k8 (P 9) 2 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z2: seg k8 (P 9) 3 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z3: seg k8 (P 9) 4 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z4: seg k8 (P 9) 6 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z5: seg k8 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z6: seg k8 (P 9) 11 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z7: seg k8 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z8: seg k8 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z9: seg k8 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z10: seg k8 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z11: seg k8 (P 9) 16 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z12: seg k8 (P 9) 17 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z13: seg k8 (P 9) 22 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z14: seg k8 (P 9) 26 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z15: tailB k8 (P 9) 31:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z8: P 10 s9 = true:= E 7 s9 (by decide +kernel) (Qq7 k8 (P 9) 2 v8z0 (Qq1 k8 (P 9) 2 1 v8z1 (Qq1 k8 (P 9) 3 1 v8z2 (Qq1 k8 (P 9) 4 2 v8z3 (Qq1 k8 (P 9) 6 4 v8z4 (Qq1 k8 (P 9) 10 1 v8z5 (Qq1 k8 (P 9) 11 1 v8z6 (Qq1 k8 (P 9) 12 1 v8z7 (Qq1 k8 (P 9) 13 1 v8z8 (Qq1 k8 (P 9) 14 1 v8z9 (Qq1 k8 (P 9) 15 1 v8z10 (Qq1 k8 (P 9) 16 1 v8z11 (Qq1 k8 (P 9) 17 5 v8z12 (Qq1 k8 (P 9) 22 4 v8z13 (Qq1 k8 (P 9) 26 5 v8z14 v8z15)))))))))))))))
abbrev k9:= K 9 s10
set_option maxRecDepth 50000 in
lemma v9z0: seg k9 (P 9) 0 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z1: seg k9 (P 9) 9 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z2: seg k9 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z3: seg k9 (P 9) 13 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z4: seg k9 (P 9) 15 11:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z5: tailB k9 (P 9) 26:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z9: P 10 s10 = true:= E 7 s10 (by decide +kernel) (Qq7 k9 (P 9) 9 v9z0 (Qq1 k9 (P 9) 9 2 v9z1 (Qq1 k9 (P 9) 11 2 v9z2 (Qq1 k9 (P 9) 13 2 v9z3 (Qq1 k9 (P 9) 15 11 v9z4 v9z5)))))
abbrev k10:= K 9 s11
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v10z0: seg k10 (P 9) 0 1:= shareSlice ((k1.drop 5).take 1) ((k10.drop 0).take 1) (P 9) (by rfl) v1z1
set_option maxRecDepth 50000 in
lemma v10z1: seg k10 (P 9) 1 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z2: seg k10 (P 9) 2 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z3: seg k10 (P 9) 4 1:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v10z4: seg k10 (P 9) 5 1:= shareSlice ((k8.drop 3).take 1) ((k10.drop 5).take 1) (P 9) (by rfl) v8z2
set_option maxRecDepth 50000 in
lemma v10z5: seg k10 (P 9) 6 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z6: seg k10 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z7: seg k10 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z8: seg k10 (P 9) 9 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z9: seg k10 (P 9) 11 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z10: seg k10 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z11: seg k10 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z12: seg k10 (P 9) 16 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z13: seg k10 (P 9) 19 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z14: seg k10 (P 9) 20 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z15: seg k10 (P 9) 21 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z16: seg k10 (P 9) 22 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z17: seg k10 (P 9) 24 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z18: seg k10 (P 9) 25 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z19: seg k10 (P 9) 26 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z20: seg k10 (P 9) 27 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z21: seg k10 (P 9) 28 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z22: seg k10 (P 9) 29 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z23: seg k10 (P 9) 30 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z24: tailB k10 (P 9) 33:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z10: P 10 s11 = true:= E 7 s11 (by decide +kernel) (Qq7 k10 (P 9) 1 v10z0 (Qq1 k10 (P 9) 1 1 v10z1 (Qq1 k10 (P 9) 2 2 v10z2 (Qq1 k10 (P 9) 4 1 v10z3 (Qq1 k10 (P 9) 5 1 v10z4 (Qq1 k10 (P 9) 6 1 v10z5 (Qq1 k10 (P 9) 7 1 v10z6 (Qq1 k10 (P 9) 8 1 v10z7 (Qq1 k10 (P 9) 9 2 v10z8 (Qq1 k10 (P 9) 11 3 v10z9 (Qq1 k10 (P 9) 14 1 v10z10 (Qq1 k10 (P 9) 15 1 v10z11 (Qq1 k10 (P 9) 16 3 v10z12 (Qq1 k10 (P 9) 19 1 v10z13 (Qq1 k10 (P 9) 20 1 v10z14 (Qq1 k10 (P 9) 21 1 v10z15 (Qq1 k10 (P 9) 22 2 v10z16 (Qq1 k10 (P 9) 24 1 v10z17 (Qq1 k10 (P 9) 25 1 v10z18 (Qq1 k10 (P 9) 26 1 v10z19 (Qq1 k10 (P 9) 27 1 v10z20 (Qq1 k10 (P 9) 28 1 v10z21 (Qq1 k10 (P 9) 29 1 v10z22 (Qq1 k10 (P 9) 30 3 v10z23 v10z24))))))))))))))))))))))))
abbrev k11:= K 9 s12
set_option maxRecDepth 50000 in
lemma v11z0: seg k11 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z1: seg k11 (P 9) 5 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z2: seg k11 (P 9) 9 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z3: seg k11 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z4: seg k11 (P 9) 13 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z5: seg k11 (P 9) 20 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z6: tailB k11 (P 9) 23:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z11: P 10 s12 = true:= E 7 s12 (by decide +kernel) (Qq7 k11 (P 9) 5 v11z0 (Qq1 k11 (P 9) 5 4 v11z1 (Qq1 k11 (P 9) 9 3 v11z2 (Qq1 k11 (P 9) 12 1 v11z3 (Qq1 k11 (P 9) 13 7 v11z4 (Qq1 k11 (P 9) 20 3 v11z5 v11z6))))))
abbrev k12:= K 9 s13
set_option maxRecDepth 50000 in
lemma v12z0: seg k12 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z1: seg k12 (P 9) 4 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z2: seg k12 (P 9) 5 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z3: seg k12 (P 9) 7 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z4: seg k12 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z5: seg k12 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z6: seg k12 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z7: seg k12 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z8: seg k12 (P 9) 16 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z9: seg k12 (P 9) 18 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z10: seg k12 (P 9) 19 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z11: seg k12 (P 9) 23 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z12: seg k12 (P 9) 25 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z13: seg k12 (P 9) 28 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z14: tailB k12 (P 9) 33:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z12: P 10 s13 = true:= E 7 s13 (by decide +kernel) (Qq7 k12 (P 9) 4 v12z0 (Qq1 k12 (P 9) 4 1 v12z1 (Qq1 k12 (P 9) 5 2 v12z2 (Qq1 k12 (P 9) 7 5 v12z3 (Qq1 k12 (P 9) 12 1 v12z4 (Qq1 k12 (P 9) 13 1 v12z5 (Qq1 k12 (P 9) 14 1 v12z6 (Qq1 k12 (P 9) 15 1 v12z7 (Qq1 k12 (P 9) 16 2 v12z8 (Qq1 k12 (P 9) 18 1 v12z9 (Qq1 k12 (P 9) 19 4 v12z10 (Qq1 k12 (P 9) 23 2 v12z11 (Qq1 k12 (P 9) 25 3 v12z12 (Qq1 k12 (P 9) 28 5 v12z13 v12z14))))))))))))))
abbrev k13:= K 9 s14
set_option maxRecDepth 50000 in
lemma v13z0: seg k13 (P 9) 0 11:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z1: seg k13 (P 9) 11 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z2: seg k13 (P 9) 15 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z3: seg k13 (P 9) 17 10:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z4: tailB k13 (P 9) 27:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z13: P 10 s14 = true:= E 7 s14 (by decide +kernel) (Qq7 k13 (P 9) 11 v13z0 (Qq1 k13 (P 9) 11 4 v13z1 (Qq1 k13 (P 9) 15 2 v13z2 (Qq1 k13 (P 9) 17 10 v13z3 v13z4))))
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
abbrev k14:= K 9 s15
set_option maxRecDepth 50000 in
lemma v14z0: seg k14 (P 9) 0 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z1: seg k14 (P 9) 6 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z2: seg k14 (P 9) 9 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z3: tailB k14 (P 9) 17:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z14: P 10 s15 = true:= E 7 s15 (by decide +kernel) (Qq7 k14 (P 9) 6 v14z0 (Qq1 k14 (P 9) 6 3 v14z1 (Qq1 k14 (P 9) 9 8 v14z2 v14z3)))
abbrev k15:= K 9 s16
set_option maxRecDepth 50000 in
lemma v15z0: seg k15 (P 9) 0 12:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v15z1: tailB k15 (P 9) 12:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z15: P 10 s16 = true:= E 7 s16 (by decide +kernel) (Qq7 k15 (P 9) 12 v15z0 v15z1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z16: P 10 s17 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z17: P 10 s18 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z18: P 10 s19 = true:= by decide +kernel
abbrev k19:= K 9 s20
set_option maxRecDepth 50000 in
lemma v19z0: seg k19 (P 9) 0 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z1: seg k19 (P 9) 3 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z2: seg k19 (P 9) 6 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z3: seg k19 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z4: seg k19 (P 9) 8 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z5: seg k19 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z6: seg k19 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z7: seg k19 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z8: seg k19 (P 9) 14 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z9: seg k19 (P 9) 16 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v19z10: tailB k19 (P 9) 21:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z19: P 10 s20 = true:= E 7 s20 (by decide +kernel) (Qq7 k19 (P 9) 3 v19z0 (Qq1 k19 (P 9) 3 3 v19z1 (Qq1 k19 (P 9) 6 1 v19z2 (Qq1 k19 (P 9) 7 1 v19z3 (Qq1 k19 (P 9) 8 2 v19z4 (Qq1 k19 (P 9) 10 2 v19z5 (Qq1 k19 (P 9) 12 1 v19z6 (Qq1 k19 (P 9) 13 1 v19z7 (Qq1 k19 (P 9) 14 2 v19z8 (Qq1 k19 (P 9) 16 5 v19z9 v19z10))))))))))
abbrev k20:= K 9 s21
set_option maxRecDepth 50000 in
lemma v20z0: seg k20 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z1: seg k20 (P 9) 4 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z2: tailB k20 (P 9) 10:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z20: P 10 s21 = true:= E 7 s21 (by decide +kernel) (Qq7 k20 (P 9) 4 v20z0 (Qq1 k20 (P 9) 4 6 v20z1 v20z2))
abbrev k21:= K 9 s22
set_option maxRecDepth 50000 in
abbrev common21 : List St := [⟨3113055,(562436193*2^60+603629789341157473),[⟨3113055,(131071*2^60+1152362918608633855),(422733001*2^60+662702912096849049),(105270*2^60+489769964385448806),(422812470*2^60+489879922259112806),0,0,0⟩,w1,w2,w3,w5,w6]⟩]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma a21 : ((k1.drop 5).take 1) = common21 := by rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma b21 : ((k21.drop 0).take 1) = common21 := by rfl
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v21z0: seg k21 (P 9) 0 1:= shareSlice ((k1.drop 5).take 1) ((k21.drop 0).take 1) (P 9) (a21.trans b21.symm) v1z1
set_option maxRecDepth 50000 in
lemma v21z1: seg k21 (P 9) 1 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z2: seg k21 (P 9) 4 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z3: seg k21 (P 9) 10 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z4: tailB k21 (P 9) 19:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z21: P 10 s22 = true:= E 7 s22 (by decide +kernel) (Qq7 k21 (P 9) 1 v21z0 (Qq1 k21 (P 9) 1 3 v21z1 (Qq1 k21 (P 9) 4 6 v21z2 (Qq1 k21 (P 9) 10 9 v21z3 v21z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z22: P 10 s23 = true:= by decide +kernel
abbrev k23:= K 9 s24
set_option maxRecDepth 50000 in
lemma v23z0: seg k23 (P 9) 0 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z1: seg k23 (P 9) 8 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z2: seg k23 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z3: seg k23 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z4: seg k23 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z5: seg k23 (P 9) 14 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v23z6: tailB k23 (P 9) 20:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z23: P 10 s24 = true:= E 7 s24 (by decide +kernel) (Qq7 k23 (P 9) 8 v23z0 (Qq1 k23 (P 9) 8 2 v23z1 (Qq1 k23 (P 9) 10 1 v23z2 (Qq1 k23 (P 9) 11 2 v23z3 (Qq1 k23 (P 9) 13 1 v23z4 (Qq1 k23 (P 9) 14 6 v23z5 v23z6))))))
abbrev k24:= K 9 s25
set_option maxRecDepth 50000 in
lemma v24z0: seg k24 (P 9) 0 13:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v24z1: tailB k24 (P 9) 13:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z24: P 10 s25 = true:= E 7 s25 (by decide +kernel) (Qq7 k24 (P 9) 13 v24z0 v24z1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z25: P 10 s26 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z26: P 10 s27 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z27: P 10 s28 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z28: P 10 s29 = true:= by decide +kernel
abbrev k29:= K 9 s30
set_option maxRecDepth 50000 in
lemma v29z0: seg k29 (P 9) 0 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v29z1: seg k29 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v29z2: tailB k29 (P 9) 9:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z29: P 10 s30 = true:= E 7 s30 (by decide +kernel) (Qq7 k29 (P 9) 8 v29z0 (Qq1 k29 (P 9) 8 1 v29z1 v29z2))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z30: P 10 s31 = true:= by decide +kernel
abbrev k31:= K 9 s32
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v31z0: seg k31 (P 9) 0 1:= shareSlice ((k8.drop 3).take 1) ((k31.drop 0).take 1) (P 9) (by rfl) v8z2
set_option maxRecDepth 50000 in
lemma v31z1: seg k31 (P 9) 1 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z2: seg k31 (P 9) 5 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z3: seg k31 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z4: seg k31 (P 9) 12 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z5: tailB k31 (P 9) 15:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z31: P 10 s32 = true:= E 7 s32 (by decide +kernel) (Qq7 k31 (P 9) 1 v31z0 (Qq1 k31 (P 9) 1 4 v31z1 (Qq1 k31 (P 9) 5 5 v31z2 (Qq1 k31 (P 9) 10 2 v31z3 (Qq1 k31 (P 9) 12 3 v31z4 v31z5)))))
abbrev k32:= K 9 s33
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v32z0: seg k32 (P 9) 0 1:= shareSlice ((k6.drop 5).take 1) ((k32.drop 0).take 1) (P 9) (by rfl) v6z4
set_option maxRecDepth 50000 in
lemma v32z1: seg k32 (P 9) 1 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v32z2: seg k32 (P 9) 8 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v32z3: seg k32 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v32z4: seg k32 (P 9) 13 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v32z5: tailB k32 (P 9) 20:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z32: P 10 s33 = true:= E 7 s33 (by decide +kernel) (Qq7 k32 (P 9) 1 v32z0 (Qq1 k32 (P 9) 1 7 v32z1 (Qq1 k32 (P 9) 8 3 v32z2 (Qq1 k32 (P 9) 11 2 v32z3 (Qq1 k32 (P 9) 13 7 v32z4 v32z5)))))
abbrev k33:= K 9 s34
set_option maxRecDepth 50000 in
lemma v33z0: seg k33 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v33z1: seg k33 (P 9) 5 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v33z2: tailB k33 (P 9) 14:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z33: P 10 s34 = true:= E 7 s34 (by decide +kernel) (Qq7 k33 (P 9) 5 v33z0 (Qq1 k33 (P 9) 5 9 v33z1 v33z2))
abbrev k34:= K 9 s35
set_option maxRecDepth 50000 in
lemma v34z0: seg k34 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v34z1: seg k34 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v34z2: seg k34 (P 9) 8 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v34z3: seg k34 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v34z4: tailB k34 (P 9) 17:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z34: P 10 s35 = true:= E 7 s35 (by decide +kernel) (Qq7 k34 (P 9) 7 v34z0 (Qq1 k34 (P 9) 7 1 v34z1 (Qq1 k34 (P 9) 8 3 v34z2 (Qq1 k34 (P 9) 11 6 v34z3 v34z4))))
abbrev k35:= K 9 s36
set_option maxRecDepth 50000 in
lemma v35z0: seg k35 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v35z1: seg k35 (P 9) 7 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v35z2: seg k35 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v35z3: seg k35 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v35z4: seg k35 (P 9) 12 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v35z5: tailB k35 (P 9) 19:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z35: P 10 s36 = true:= E 7 s36 (by decide +kernel) (Qq7 k35 (P 9) 7 v35z0 (Qq1 k35 (P 9) 7 2 v35z1 (Qq1 k35 (P 9) 9 1 v35z2 (Qq1 k35 (P 9) 10 2 v35z3 (Qq1 k35 (P 9) 12 7 v35z4 v35z5)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z36: P 10 s37 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z37: P 10 s38 = true:= by decide +kernel
abbrev k38:= K 9 s39
set_option maxRecDepth 50000 in
lemma v38z0: seg k38 (P 9) 0 10:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v38z1: seg k38 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v38z2: seg k38 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v38z3: seg k38 (P 9) 13 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v38z4: tailB k38 (P 9) 22:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z38: P 10 s39 = true:= E 7 s39 (by decide +kernel) (Qq7 k38 (P 9) 10 v38z0 (Qq1 k38 (P 9) 10 1 v38z1 (Qq1 k38 (P 9) 11 2 v38z2 (Qq1 k38 (P 9) 13 9 v38z3 v38z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z39: P 10 s40 = true:= by decide +kernel
abbrev k40:= K 9 s41
set_option maxRecDepth 50000 in
lemma v40z0: seg k40 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z1: seg k40 (P 9) 4 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z2: seg k40 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z3: seg k40 (P 9) 10 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z4: seg k40 (P 9) 15 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z5: seg k40 (P 9) 17 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z6: tailB k40 (P 9) 25:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z40: P 10 s41 = true:= E 7 s41 (by decide +kernel) (Qq7 k40 (P 9) 4 v40z0 (Qq1 k40 (P 9) 4 5 v40z1 (Qq1 k40 (P 9) 9 1 v40z2 (Qq1 k40 (P 9) 10 5 v40z3 (Qq1 k40 (P 9) 15 2 v40z4 (Qq1 k40 (P 9) 17 8 v40z5 v40z6))))))
abbrev k41:= K 9 s42
set_option maxRecDepth 50000 in
lemma v41z0: seg k41 (P 9) 0 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z1: seg k41 (P 9) 2 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z2: seg k41 (P 9) 5 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z3: seg k41 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z4: seg k41 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z5: seg k41 (P 9) 17 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z6: tailB k41 (P 9) 23:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z41: P 10 s42 = true:= E 7 s42 (by decide +kernel) (Qq7 k41 (P 9) 2 v41z0 (Qq1 k41 (P 9) 2 3 v41z1 (Qq1 k41 (P 9) 5 5 v41z2 (Qq1 k41 (P 9) 10 1 v41z3 (Qq1 k41 (P 9) 11 6 v41z4 (Qq1 k41 (P 9) 17 6 v41z5 v41z6))))))
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z42: P 10 s43 = true:= by decide +kernel
abbrev k43:= K 9 s44
set_option maxRecDepth 50000 in
lemma v43z0: seg k43 (P 9) 0 12:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v43z1: tailB k43 (P 9) 12:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z43: P 10 s44 = true:= E 7 s44 (by decide +kernel) (Qq7 k43 (P 9) 12 v43z0 v43z1)
abbrev k44:= K 9 s45
set_option maxRecDepth 50000 in
lemma v44z0: seg k44 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v44z1: seg k44 (P 9) 7 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v44z2: seg k44 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v44z3: seg k44 (P 9) 12 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v44z4: seg k44 (P 9) 14 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v44z5: tailB k44 (P 9) 21:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z44: P 10 s45 = true:= E 7 s45 (by decide +kernel) (Qq7 k44 (P 9) 7 v44z0 (Qq1 k44 (P 9) 7 3 v44z1 (Qq1 k44 (P 9) 10 2 v44z2 (Qq1 k44 (P 9) 12 2 v44z3 (Qq1 k44 (P 9) 14 7 v44z4 v44z5)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z45: P 10 s46 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z46: P 10 s47 = true:= by decide +kernel
abbrev k47:= K 9 s48
set_option maxRecDepth 50000 in
lemma v47z0: seg k47 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z1: seg k47 (P 9) 5 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z2: seg k47 (P 9) 8 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z3: seg k47 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z4: tailB k47 (P 9) 17:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z47: P 10 s48 = true:= E 7 s48 (by decide +kernel) (Qq7 k47 (P 9) 5 v47z0 (Qq1 k47 (P 9) 5 3 v47z1 (Qq1 k47 (P 9) 8 3 v47z2 (Qq1 k47 (P 9) 11 6 v47z3 v47z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z48: P 10 s49 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z49: P 10 s50 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z50: P 10 s51 = true:= by decide +kernel
abbrev k51:= K 9 s52
set_option maxRecDepth 50000 in
lemma v51z0: seg k51 (P 9) 0 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v51z1: seg k51 (P 9) 1 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v51z2: seg k51 (P 9) 2 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v51z3: seg k51 (P 9) 4 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v51z4: seg k51 (P 9) 11 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v51z5: tailB k51 (P 9) 15:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z51: P 10 s52 = true:= E 7 s52 (by decide +kernel) (Qq7 k51 (P 9) 1 v51z0 (Qq1 k51 (P 9) 1 1 v51z1 (Qq1 k51 (P 9) 2 2 v51z2 (Qq1 k51 (P 9) 4 7 v51z3 (Qq1 k51 (P 9) 11 4 v51z4 v51z5)))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z52: P 10 s53 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z53: P 10 s54 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z54: P 10 s55 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z55: P 10 s56 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small761
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma join_checked (z0: P 10 s1 = true) (z1: P 10 s2 = true) (z2: P 10 s3 = true) (z3: P 10 s4 = true) (z4: P 10 s5 = true) (z5: P 10 s6 = true) (z6: P 10 s7 = true) (z7: P 10 s8 = true) (z8: P 10 s9 = true) (z9: P 10 s10 = true) (z10: P 10 s11 = true) (z11: P 10 s12 = true) (z12: P 10 s13 = true) (z13: P 10 s14 = true) (z14: P 10 s15 = true) (z15: P 10 s16 = true) (z16: P 10 s17 = true) (z17: P 10 s18 = true) (z18: P 10 s19 = true) (z19: P 10 s20 = true) (z20: P 10 s21 = true) (z21: P 10 s22 = true) (z22: P 10 s23 = true) (z23: P 10 s24 = true) (z24: P 10 s25 = true) (z25: P 10 s26 = true) (z26: P 10 s27 = true) (z27: P 10 s28 = true) (z28: P 10 s29 = true) (z29: P 10 s30 = true) (z30: P 10 s31 = true) (z31: P 10 s32 = true) (z32: P 10 s33 = true) (z33: P 10 s34 = true) (z34: P 10 s35 = true) (z35: P 10 s36 = true) (z36: P 10 s37 = true) (z37: P 10 s38 = true) (z38: P 10 s39 = true) (z39: P 10 s40 = true) (z40: P 10 s41 = true) (z41: P 10 s42 = true) (z42: P 10 s43 = true) (z43: P 10 s44 = true) (z44: P 10 s45 = true) (z45: P 10 s46 = true) (z46: P 10 s47 = true) (z47: P 10 s48 = true) (z48: P 10 s49 = true) (z49: P 10 s50 = true) (z50: P 10 s51 = true) (z51: P 10 s52 = true) (z52: P 10 s53 = true) (z53: P 10 s54 = true) (z54: P 10 s55 = true) (z55: P 10 s56 = true): P 11 init = true:= by
  rw [exactSeed]
  apply E 8 s0 (by decide +kernel)
  rw [cs_eq]
  simp only [cs,List.all_cons,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,List.all_nil,Bool.and_self]
lemma root_checked: P 11 init = true:= join_checked z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45 z46 z47 z48 z49 z50 z51 z52 z53 z54 z55
end PEqualNP.Outside.V_meta_124005__k12_aux.Small761
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
theorem shareSlice (x y : List St) (p : St → Bool) (h : x = y) (hp : x.all p = true) : y.all p = true := h ▸ hp
abbrev L: List (Nat × Nat):= [(24871671,10),(31359933,9),(32441310,9),(660,4),(196800,4),(5243040,4)]
abbrev gd:= Qq10 L.length
abbrev K (k: Nat):= kidsL 33522687 (2^91-1) gd k
abbrev P (k: Nat) (st: St):= !noptF 33522687 23757423 9765264 (2^91-1) gd k st.ls st.pz st.ws
lemma E (k: Nat) (st: St) (hn: isGoalW 23757423 st.ws = false) (hc: (K (k+2) st).all (P (k+2)) = true): P (k+3) st = true:= by
  have h:= Qq23 33522687 23757423 9765264 (2^91-1) gd k [st] (by simp [hn]) (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using hc)
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using h
abbrev seg (l: List St) (p: St → Bool) (start count: Nat):= ((l.drop start).take count).all p = true
abbrev tailB (l: List St) (p: St → Bool) (start: Nat):= (l.drop start).all p = true
abbrev w0: W:= ⟨31,268435455,(16909320*2^60+72624976668147841),266321790,(16909320*2^60+72624976932355966),1090519040,0,1090519040⟩
abbrev w1: W:= ⟨1015808,(1023*2^60+1152358554653425664),(405823681*2^60+590077935428701208),(830*2^60+562387003467890688),(405824318*2^60+562493387711056920),1074003968,0,1074003968⟩
abbrev w2: W:= ⟨32505856,(2147482624*2^60+0),(1623294726*2^60+54468732501110880),(524188672*2^60+0),(524189446*2^60+54468732501110880),17039360,0,17039360⟩
abbrev w3: W:= ⟨1081377,71494678175809663,(541098242*2^60+18156244167036960),53480271076393055,(541098242*2^60+53622108144013407),17043456,0,17043456⟩
abbrev w4: W:= ⟨2162754,(130048*2^60+4363686788992),(135274560*2^60+580999813345182728),(121856*2^60+4088808881024),(135388224*2^60+581003627276155784),1074004032,0,1074004032⟩
abbrev w5: W:= ⟨8651016,266338304,(1420382885*2^60+335890517090183764),90177536,(1420382885*2^60+335890517004200532),1090781185,0,1090781185⟩
abbrev w6: W:= ⟨17302032,(2130707448*2^60+558551906910208),(16909320*2^60+72624976668147841),(2113930224*2^60+554153860399104),(2114062320*2^60+73174732482035841),1090519040,0,1090519040⟩
abbrev s0: St:= ⟨0,37086697568,[w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w7: W:= ⟨1015839,(1023*2^60+1152358554921861119),(422733001*2^60+662702912096849049),(822*2^60+489766459692135270),(422733622*2^60+489877276559258470),1073741824,0,1073741824⟩
abbrev s1: St:= ⟨1015839,35996178528,[w7,w0,w2,w3,w4,w5,w6]⟩
abbrev s2: St:= ⟨1015839,36012693600,[w7,w1,w2,w3,w4,w5,w6]⟩
abbrev s3: St:= ⟨1015839,34922174560,[w7,w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w8: W:= ⟨32505887,(2147482624*2^60+268435455),(1640204046*2^60+127093709169258721),(507279360*2^60+63409950),(507280142*2^60+127093709027643166),16777216,0,16777216⟩
abbrev s4: St:= ⟨32505887,35996178528,[w8,w0,w1,w3,w4,w5,w6]⟩
abbrev s5: St:= ⟨32505887,37069658208,[w8,w2,w1,w3,w4,w5,w6]⟩
abbrev s6: St:= ⟨32505887,35979139168,[w8,w0,w2,w1,w3,w4,w5,w6]⟩
abbrev w9: W:= ⟨1081407,71494678444244991,(558007562*2^60+90781220835184801),52917321053220702,(558007562*2^60+125121184497381214),16777216,0,16777216⟩
abbrev s7: St:= ⟨1081407,37086697568,[w9,w1,w2,w4,w5,w6]⟩
abbrev s8: St:= ⟨1081407,35996178528,[w9,w0,w1,w2,w4,w5,w6]⟩
abbrev s9: St:= ⟨1081407,37069654112,[w9,w3,w1,w2,w4,w5,w6]⟩
abbrev s10: St:= ⟨1081407,35979135072,[w9,w0,w3,w1,w2,w4,w5,w6]⟩
abbrev w10: W:= ⟨2162783,(130048*2^60+4363955208191),(152183880*2^60+653624790013330569),(120832*2^60+4054698539894),(152295496*2^60+653628535455202166),1073741824,0,1073741824⟩
abbrev s11: St:= ⟨2162783,37086697568,[w10,w1,w2,w3,w5,w6]⟩
abbrev s12: St:= ⟨2162783,35996178528,[w10,w0,w1,w2,w3,w5,w6]⟩
abbrev s13: St:= ⟨2162783,36012693536,[w10,w4,w1,w2,w3,w5,w6]⟩
abbrev s14: St:= ⟨2162783,34922174496,[w10,w0,w4,w1,w2,w3,w5,w6]⟩
abbrev w11: W:= ⟨8651039,268435455,(1437292205*2^60+408515493758331605),88773930,(1437292205*2^60+408515493667444010),1090519040,0,1090519040⟩
abbrev s15: St:= ⟨8651039,35996178528,[w11,w0,w1,w2,w3,w4,w6]⟩
abbrev w12: W:= ⟨16,0,(16909320*2^60+72624976668147841),0,(16909320*2^60+72624976668147841),1090519040,0,1090519040⟩
abbrev s16: St:= ⟨16,34905659488,[w12,w0,w6,w1,w2,w3,w4,w5]⟩
abbrev w13: W:= ⟨17302047,(2130707448*2^60+558552175345663),(16909320*2^60+72624976668147841),(2113930224*2^60+554154126720894),(2114062320*2^60+73174732746243966),1090519040,0,1090519040⟩
abbrev s17: St:= ⟨17302047,34905659488,[w13,w0,w6,w1,w2,w3,w4,w5]⟩
abbrev w14: W:= ⟨33521664,(2147483647*2^60+1152358554653425664),(2029118407*2^60+644546667929812088),(118365240*2^60+508343807939444736),(118365240*2^60+508875729155275896),262144,0,262144⟩
abbrev s18: St:= ⟨33521664,36012693600,[w14,w1,w0,w3,w4,w5,w6]⟩
abbrev s19: St:= ⟨33521664,37069658208,[w14,w2,w0,w3,w4,w5,w6]⟩
abbrev s20: St:= ⟨33521664,35995654240,[w14,w1,w2,w0,w3,w4,w5,w6]⟩
abbrev w15: W:= ⟨2064417,(1023*2^60+1152358588744728703),(946921923*2^60+608234179595738168),(572*2^60+544372624017326151),(946922044*2^60+544620838885661767),262144,0,262144⟩
abbrev s21: St:= ⟨2064417,37086697568,[w15,w0,w2,w4,w5,w6]⟩
abbrev s22: St:= ⟨2064417,36012693600,[w15,w1,w0,w2,w4,w5,w6]⟩
abbrev s23: St:= ⟨2064417,37069654112,[w15,w3,w0,w2,w4,w5,w6]⟩
abbrev s24: St:= ⟨2064417,35995650144,[w15,w1,w3,w0,w2,w4,w5,w6]⟩
abbrev w16: W:= ⟨3113026,(131071*2^60+1152362918340214656),(405823681*2^60+590077935428701208),(106302*2^60+562390542520955776),(405905214*2^60+562496102130398104),1074003968,0,1074003968⟩
abbrev s25: St:= ⟨3113026,34938689568,[w16,w1,w4,w0,w2,w3,w5,w6]⟩
abbrev w17: W:= ⟨524288,(1016*2^60+0),0,(1016*2^60+0),(1016*2^60+0),1090781184,0,1090781184⟩
abbrev s26: St:= ⟨524288,34905135200,[w17,w1,w6,w0,w2,w3,w4,w5]⟩
abbrev w18: W:= ⟨17793552,(2130707455*2^60+1152917106560335872),(422733001*2^60+662702912096849049),(1711276854*2^60+490215060220674048),(1714579254*2^60+490215925977861273),1073741824,0,1073741824⟩
abbrev s27: St:= ⟨17793552,37086697568,[w18,w0,w2,w3,w4,w5]⟩
abbrev s28: St:= ⟨17793552,36012693600,[w18,w1,w0,w2,w3,w4,w5]⟩
abbrev s29: St:= ⟨17793552,35996178528,[w18,w6,w0,w2,w3,w4,w5]⟩
abbrev s30: St:= ⟨17793552,34922174560,[w18,w1,w6,w0,w2,w3,w4,w5]⟩
abbrev w19: W:= ⟨32538657,(2147482624*2^60+71494678175809663),(1623294726*2^60+54468732501110880),(524188672*2^60+17451456877559839),(524189446*2^60+17876968080420895),17039360,0,17039360⟩
abbrev s31: St:= ⟨32538657,37052614752,[w19,w2,w3,w0,w1,w4,w5,w6]⟩
abbrev w20: W:= ⟨32571458,(2147482624*2^60+4363686788992),(1758569286*2^60+635468545846293608),(388914176*2^60+790273985408),(388915014*2^60+635465762707475432),262144,0,262144⟩
abbrev s32: St:= ⟨32571458,37086697568,[w20,w0,w1,w3,w5,w6]⟩
abbrev s33: St:= ⟨32571458,37069658208,[w20,w2,w0,w1,w3,w5,w6]⟩
abbrev s34: St:= ⟨32571458,36012693536,[w20,w4,w0,w1,w3,w5,w6]⟩
abbrev s35: St:= ⟨32571458,35995654176,[w20,w2,w4,w0,w1,w3,w5,w6]⟩
abbrev w21: W:= ⟨16777216,(2130706432*2^60+0),0,(2130706432*2^60+0),(2130706432*2^60+0),1090781184,0,1090781184⟩
abbrev s36: St:= ⟨16777216,34905135200,[w21,w2,w6,w0,w1,w3,w4,w5]⟩
abbrev w22: W:= ⟨33030672,(2147483640*2^60+558551906910208),(1640204046*2^60+127093709169258721),(507279600*2^60+131941395333120),(507279606*2^60+126799040053014753),16777216,0,16777216⟩
abbrev s37: St:= ⟨33030672,37086697568,[w22,w0,w1,w3,w4,w5]⟩
abbrev s38: St:= ⟨33030672,37069658208,[w22,w2,w0,w1,w3,w4,w5]⟩
abbrev s39: St:= ⟨33030672,35996178528,[w22,w6,w0,w1,w3,w4,w5]⟩
abbrev s40: St:= ⟨33030672,35979139168,[w22,w2,w6,w0,w1,w3,w4,w5]⟩
abbrev w23: W:= ⟨3244131,(130048*2^60+71499041862598655),(676372802*2^60+599156057512219688),(89088*2^60+48979658598788055),(676420930*2^60+625616332847197143),262144,0,262144⟩
abbrev s41: St:= ⟨3244131,37069654112,[w23,w3,w0,w1,w2,w5,w6]⟩
abbrev s42: St:= ⟨3244131,36012693536,[w23,w4,w0,w1,w2,w5,w6]⟩
abbrev s43: St:= ⟨3244131,35995650080,[w23,w3,w4,w0,w1,w2,w5,w6]⟩
abbrev w24: W:= ⟨9732393,71494678442147967,(1961481127*2^60+354046761257220724),6192452463493131,(1961481127*2^60+294936987742059019),17039360,0,17039360⟩
abbrev s44: St:= ⟨9732393,37069654112,[w24,w3,w0,w1,w2,w4,w6]⟩
abbrev w25: W:= ⟨18383409,(2130707448*2^60+72053230082719871),(558007562*2^60+90781220835184801),(1577059056*2^60+53330737226580062),(1581418226*2^60+125389465205625054),16777216,0,16777216⟩
abbrev s45: St:= ⟨18383409,37069654112,[w25,w3,w0,w1,w2,w4,w5]⟩
abbrev s46: St:= ⟨18383409,35996178528,[w25,w6,w0,w1,w2,w4,w5]⟩
abbrev s47: St:= ⟨18383409,35979135072,[w25,w3,w6,w0,w1,w2,w4,w5]⟩
abbrev w26: W:= ⟨10813770,(130048*2^60+4363953127296),(1555657445*2^60+916890330435366492),(35840*2^60+1202664247680),(1555599077*2^60+916888371810734556),1074003968,0,1074003968⟩
abbrev s48: St:= ⟨10813770,36012693536,[w26,w4,w0,w1,w2,w3,w6]⟩
abbrev w27: W:= ⟨19464786,(2130837496*2^60+562915593699200),(152183880*2^60+653624790013330569),(1979833264*2^60+523023937452800),(1981012912*2^60+654107922294536969),1073741824,0,1073741824⟩
abbrev s49: St:= ⟨19464786,36012693536,[w27,w4,w0,w1,w2,w3,w5]⟩
abbrev s50: St:= ⟨19464786,35996178528,[w27,w6,w0,w1,w2,w3,w5]⟩
abbrev s51: St:= ⟨19464786,34922174496,[w27,w4,w6,w0,w1,w2,w3,w5]⟩
abbrev w28: W:= ⟨25953048,(2130707448*2^60+558552173248512),(1437292205*2^60+408515493758331605),(704643408*2^60+184718041546752),(715871573*2^60+408326377668176597),1090519040,0,1090519040⟩
abbrev s52: St:= ⟨25953048,35996178528,[w28,w6,w0,w1,w2,w3,w4]⟩
abbrev w29: W:= ⟨33522656,(2147483647*2^60+1152921504338411520),(2130574327*2^60+1080296527938699134),(16909320*2^60+72624976666034176),(16909320*2^60+72624976932355966),0,1090519040,1090519040⟩
abbrev s53: St:= ⟨33522656,35996178528,[w29,w1,w2,w3,w4,w5,w6]⟩
abbrev s54: St:= ⟨33522656,34905659488,[w29,w0,w1,w2,w3,w4,w5,w6]⟩
abbrev w30: W:= ⟨32506879,(2147482624*2^60+562949953421311),(1741659966*2^60+562843569178145767),(405823488*2^60+106384243166232),(405824318*2^60+562493387711056920),0,1074003968,1074003968⟩
abbrev s55: St:= ⟨32506879,36012693600,[w30,w0,w2,w3,w4,w5,w6]⟩
abbrev s56: St:= ⟨32506879,34938689632,[w30,w1,w0,w2,w3,w4,w5,w6]⟩
abbrev w31: W:= ⟨1016831,(1023*2^60+1152921504606846975),(524188921*2^60+1098452772105736095),(774*2^60+54468732501110880),(524189446*2^60+54468732501110880),0,17039360,17039360⟩
abbrev s57: St:= ⟨1016831,37069658208,[w31,w0,w1,w3,w4,w5,w6]⟩
abbrev s58: St:= ⟨1016831,37052618848,[w31,w2,w0,w1,w3,w4,w5,w6]⟩
abbrev w32: W:= ⟨32441310,(2147483647*2^60+1081426826431037312),(1606385405*2^60+1134765260439810015),(541098242*2^60+141837067620352),(541098242*2^60+53622108144013407),0,17043456,17043456⟩
abbrev s59: St:= ⟨32441310,37069654112,[w32,w0,w1,w2,w4,w5,w6]⟩
abbrev w33: W:= ⟨31359933,(2147353599*2^60+1152917140920057983),(2012209087*2^60+571921691261664247),(135266368*2^60+580999538467274760),(135388224*2^60+581003627276155784),0,1074004032,1074004032⟩
abbrev s60: St:= ⟨31359933,36012693536,[w33,w0,w1,w2,w3,w5,w6]⟩
abbrev w34: W:= ⟨16220655,(16776199*2^60+1152362952699936767),(2130574327*2^60+1080296527938699134),(132096*2^60+72620578621636737),(2114062320*2^60+73174732482035841),0,1090519040,1090519040⟩
abbrev s61: St:= ⟨16220655,35996178528,[w34,w0,w1,w2,w3,w4,w5]⟩
abbrev s62: St:= ⟨16220655,34905659488,[w34,w6,w0,w1,w2,w3,w4,w5]⟩
abbrev cs: List St:= [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma cs_eq: K 10 s0 = cs:= by rfl
abbrev iw:= Qq32 33522687 23757423 L (inpA 889)
abbrev init: St:= ⟨0,Qq13 11 L - sumC iw,iw⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma exactSeed: init = s0:= by rfl
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Lane889
abbrev rows (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ): List St:=
  let g:= Qq10 L.length
  let b:= Qq13 k L
  (((Qq32 M (Qq5 &&& M) L A).sublists.filter (okRoot (2^n-1) g b k)).map (fun w=> (⟨0,b-sumC w,w⟩: St)))
abbrev pass (M n k: ℕ) (L: List (ℕ × ℕ)) (s: St): Bool:=
  !noptF M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) k s.ls s.pz s.ws
lemma cert (M n k: ℕ) (L: List (ℕ × ℕ)) (A: List ℕ)
    (hc: checkNodeS M (Qq5 &&& M) (M ^^^ (Qq5 &&& M)) (2^n-1) (Qq10 L.length) (Qq13 k L) k L = true)
    (hp: ∀ p ∈ L,Qq0 p.1 A (p.2-1)) (hv: (rows M n k L A).all (pass M n k L) = true): Qq0 M A k:= prove_submatAS hc hp hv
abbrev L0: List (ℕ × ℕ):= []
abbrev R0:= rows 660 4 3 L0 (inpA 889)
abbrev P0:= pass 660 4 3 L0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0: R0.all P0 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f0: Qq0 660 (inpA 889) 3:= cert 660 4 3 L0 (inpA 889) (by decide +kernel) Qq6 z0
abbrev L1: List (ℕ × ℕ):= []
abbrev R1:= rows 196800 4 3 L1 (inpA 889)
abbrev P1:= pass 196800 4 3 L1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1: R1.all P1 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f1: Qq0 196800 (inpA 889) 3:= cert 196800 4 3 L1 (inpA 889) (by decide +kernel) Qq6 z1
abbrev L2: List (ℕ × ℕ):= []
abbrev R2:= rows 5243040 4 3 L2 (inpA 889)
abbrev P2:= pass 5243040 4 3 L2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2: R2.all P2 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f2: Qq0 5243040 (inpA 889) 3:= cert 5243040 4 3 L2 (inpA 889) (by decide +kernel) Qq6 z2
abbrev L3: List (ℕ × ℕ):= [(660,4),(196800,4),(5243040,4)]
abbrev R3:= rows 24871671 48 9 L3 (inpA 889)
abbrev P3:= pass 24871671 48 9 L3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3: R3.all P3 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f3: Qq0 24871671 (inpA 889) 9:= cert 24871671 48 9 L3 (inpA 889) (by decide +kernel) (Qq2 f0 (Qq2 f1 (Qq2 f2 Qq6))) z3
abbrev L4: List (ℕ × ℕ):= []
abbrev R4:= rows 13631904 8 4 L4 (inpA 889)
abbrev P4:= pass 13631904 8 4 L4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4: R4.all P4 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f4: Qq0 13631904 (inpA 889) 4:= cert 13631904 8 4 L4 (inpA 889) (by decide +kernel) Qq6 z4
abbrev L5: List (ℕ × ℕ):= []
abbrev R5:= rows 5406880 8 4 L5 (inpA 889)
abbrev P5:= pass 5406880 8 4 L5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z5: R5.all P5 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f5: Qq0 5406880 (inpA 889) 4:= cert 5406880 8 4 L5 (inpA 889) (by decide +kernel) Qq6 z5
abbrev L6: List (ℕ × ℕ):= [(660,4),(13631904,5),(5406880,5)]
abbrev R6:= rows 31359933 60 8 L6 (inpA 889)
abbrev P6:= pass 31359933 60 8 L6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z6: R6.all P6 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f6: Qq0 31359933 (inpA 889) 8:= cert 31359933 60 8 L6 (inpA 889) (by decide +kernel) (Qq2 f0 (Qq2 f4 (Qq2 f5 Qq6))) z6
abbrev L7: List (ℕ × ℕ):= []
abbrev R7:= rows 459200 8 4 L7 (inpA 889)
abbrev P7:= pass 459200 8 4 L7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z7: R7.all P7 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f7: Qq0 459200 (inpA 889) 4:= cert 459200 8 4 L7 (inpA 889) (by decide +kernel) Qq6 z7
abbrev L8: List (ℕ × ℕ):= [(660,4),(459200,5)]
abbrev R8:= rows 32441310 60 8 L8 (inpA 889)
abbrev P8:= pass 32441310 60 8 L8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z8: R8.all P8 = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma f8: Qq0 32441310 (inpA 889) 8:= cert 32441310 60 8 L8 (inpA 889) (by decide +kernel) (Qq2 f0 (Qq2 f7 Qq6)) z8
lemma selected: ∀ x ∈ Small889.L,Qq0 x.1 (inpA 889) (x.2-1):= (Qq2 f3 (Qq2 f6 (Qq2 f8 (Qq2 f0 (Qq2 f1 (Qq2 f2 Qq6))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cover_of (hx: Small889.P 11 Small889.init = true): Qq16 33522687 (inpA 889) 11 (inpA 889):= by
  apply prove_rootFreeS (target:= 23757423) (ngoal:= 9765264) (m60:= 2^91-1) (guard:= Qq10 Small889.L.length) (binit:= Qq13 11 Small889.L) (lanes:= Small889.L) (by decide +kernel) selected
  have eqr: ((Qq32 33522687 23757423 Small889.L (inpA 889)).sublists.filter (fun l=> reqIn 33522687 (inpA 889) l && okRoot (2^91-1) (Qq10 Small889.L.length) (Qq13 11 Small889.L) 11 l)).map (fun w=> (⟨0,Nat.sub (Qq13 11 Small889.L) (sumC w),w⟩: St)) = [Small889.init]:= by rfl
  rw [eqr]; change (Small889.P 11 Small889.init && true) = true
  rw [hx]; rfl
end PEqualNP.Outside.V_meta_124005__k12_aux.Lane889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
abbrev k0:= K 9 s1
set_option maxRecDepth 50000 in
lemma v0z0: seg k0 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z1: seg k0 (P 9) 5 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z2: seg k0 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z3: seg k0 (P 9) 13 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z4: seg k0 (P 9) 22 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v0z5: tailB k0 (P 9) 28:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z0: P 10 s1 = true:= E 7 s1 (by decide +kernel) (Qq7 k0 (P 9) 5 v0z0 (Qq1 k0 (P 9) 5 6 v0z1 (Qq1 k0 (P 9) 11 2 v0z2 (Qq1 k0 (P 9) 13 9 v0z3 (Qq1 k0 (P 9) 22 6 v0z4 v0z5)))))
abbrev k1:= K 9 s2
set_option maxRecDepth 50000 in
lemma v1z0: seg k1 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z1: seg k1 (P 9) 5 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z2: seg k1 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z3: seg k1 (P 9) 13 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z4: seg k1 (P 9) 22 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v1z5: tailB k1 (P 9) 27:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z1: P 10 s2 = true:= E 7 s2 (by decide +kernel) (Qq7 k1 (P 9) 5 v1z0 (Qq1 k1 (P 9) 5 6 v1z1 (Qq1 k1 (P 9) 11 2 v1z2 (Qq1 k1 (P 9) 13 9 v1z3 (Qq1 k1 (P 9) 22 5 v1z4 v1z5)))))
abbrev k2:= K 9 s3
set_option maxRecDepth 50000 in
lemma v2z0: seg k2 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z1: seg k2 (P 9) 7 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z2: seg k2 (P 9) 9 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v2z3: tailB k2 (P 9) 14:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z2: P 10 s3 = true:= E 7 s3 (by decide +kernel) (Qq7 k2 (P 9) 7 v2z0 (Qq1 k2 (P 9) 7 2 v2z1 (Qq1 k2 (P 9) 9 5 v2z2 v2z3)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z3: P 10 s4 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z4: P 10 s5 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z5: P 10 s6 = true:= by decide +kernel
abbrev k6:= K 9 s7
set_option maxRecDepth 50000 in
lemma v6z0: seg k6 (P 9) 0 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z1: seg k6 (P 9) 1 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z2: seg k6 (P 9) 2 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z3: seg k6 (P 9) 3 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z4: seg k6 (P 9) 6 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z5: seg k6 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z6: seg k6 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z7: seg k6 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z8: seg k6 (P 9) 10 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z9: seg k6 (P 9) 15 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z10: seg k6 (P 9) 17 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z11: seg k6 (P 9) 20 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z12: seg k6 (P 9) 23 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z13: seg k6 (P 9) 24 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z14: seg k6 (P 9) 27 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z15: seg k6 (P 9) 28 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z16: seg k6 (P 9) 30 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z17: seg k6 (P 9) 32 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z18: seg k6 (P 9) 33 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v6z19: tailB k6 (P 9) 36:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z6: P 10 s7 = true:= E 7 s7 (by decide +kernel) (Qq7 k6 (P 9) 1 v6z0 (Qq1 k6 (P 9) 1 1 v6z1 (Qq1 k6 (P 9) 2 1 v6z2 (Qq1 k6 (P 9) 3 3 v6z3 (Qq1 k6 (P 9) 6 1 v6z4 (Qq1 k6 (P 9) 7 1 v6z5 (Qq1 k6 (P 9) 8 1 v6z6 (Qq1 k6 (P 9) 9 1 v6z7 (Qq1 k6 (P 9) 10 5 v6z8 (Qq1 k6 (P 9) 15 2 v6z9 (Qq1 k6 (P 9) 17 3 v6z10 (Qq1 k6 (P 9) 20 3 v6z11 (Qq1 k6 (P 9) 23 1 v6z12 (Qq1 k6 (P 9) 24 3 v6z13 (Qq1 k6 (P 9) 27 1 v6z14 (Qq1 k6 (P 9) 28 2 v6z15 (Qq1 k6 (P 9) 30 2 v6z16 (Qq1 k6 (P 9) 32 1 v6z17 (Qq1 k6 (P 9) 33 3 v6z18 v6z19)))))))))))))))))))
abbrev k7:= K 9 s8
set_option maxRecDepth 50000 in
lemma v7z0: seg k7 (P 9) 0 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z1: seg k7 (P 9) 1 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z2: seg k7 (P 9) 5 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z3: seg k7 (P 9) 11 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z4: seg k7 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z5: seg k7 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z6: seg k7 (P 9) 15 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z7: seg k7 (P 9) 23 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v7z8: tailB k7 (P 9) 28:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z7: P 10 s8 = true:= E 7 s8 (by decide +kernel) (Qq7 k7 (P 9) 1 v7z0 (Qq1 k7 (P 9) 1 4 v7z1 (Qq1 k7 (P 9) 5 6 v7z2 (Qq1 k7 (P 9) 11 2 v7z3 (Qq1 k7 (P 9) 13 1 v7z4 (Qq1 k7 (P 9) 14 1 v7z5 (Qq1 k7 (P 9) 15 8 v7z6 (Qq1 k7 (P 9) 23 5 v7z7 v7z8))))))))
abbrev k8:= K 9 s9
set_option maxRecDepth 50000 in
lemma v8z0: seg k8 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z1: seg k8 (P 9) 4 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z2: seg k8 (P 9) 5 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z3: seg k8 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z4: seg k8 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z5: seg k8 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z6: seg k8 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z7: seg k8 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z8: seg k8 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z9: seg k8 (P 9) 15 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z10: seg k8 (P 9) 20 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z11: seg k8 (P 9) 28 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v8z12: tailB k8 (P 9) 34:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z8: P 10 s9 = true:= E 7 s9 (by decide +kernel) (Qq7 k8 (P 9) 4 v8z0 (Qq1 k8 (P 9) 4 1 v8z1 (Qq1 k8 (P 9) 5 3 v8z2 (Qq1 k8 (P 9) 8 1 v8z3 (Qq1 k8 (P 9) 9 1 v8z4 (Qq1 k8 (P 9) 10 2 v8z5 (Qq1 k8 (P 9) 12 1 v8z6 (Qq1 k8 (P 9) 13 1 v8z7 (Qq1 k8 (P 9) 14 1 v8z8 (Qq1 k8 (P 9) 15 5 v8z9 (Qq1 k8 (P 9) 20 8 v8z10 (Qq1 k8 (P 9) 28 6 v8z11 v8z12))))))))))))
abbrev k9:= K 9 s10
set_option maxRecDepth 50000 in
lemma v9z0: seg k9 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z1: seg k9 (P 9) 5 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z2: seg k9 (P 9) 7 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z3: seg k9 (P 9) 10 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v9z4: tailB k9 (P 9) 12:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z9: P 10 s10 = true:= E 7 s10 (by decide +kernel) (Qq7 k9 (P 9) 5 v9z0 (Qq1 k9 (P 9) 5 2 v9z1 (Qq1 k9 (P 9) 7 3 v9z2 (Qq1 k9 (P 9) 10 2 v9z3 v9z4))))
abbrev k10:= K 9 s11
set_option maxRecDepth 50000 in
lemma v10z0: seg k10 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z1: seg k10 (P 9) 4 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z2: seg k10 (P 9) 6 1:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v10z3: seg k10 (P 9) 7 1:= shareSlice ((k8.drop 4).take 1) ((k10.drop 7).take 1) (P 9) (by rfl) v8z1
set_option maxRecDepth 50000 in
lemma v10z4: seg k10 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z5: seg k10 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z6: seg k10 (P 9) 10 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z7: seg k10 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z8: seg k10 (P 9) 16 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z9: seg k10 (P 9) 17 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z10: seg k10 (P 9) 18 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z11: seg k10 (P 9) 24 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z12: seg k10 (P 9) 25 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z13: seg k10 (P 9) 27 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z14: seg k10 (P 9) 29 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v10z15: tailB k10 (P 9) 34:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z10: P 10 s11 = true:= E 7 s11 (by decide +kernel) (Qq7 k10 (P 9) 4 v10z0 (Qq1 k10 (P 9) 4 2 v10z1 (Qq1 k10 (P 9) 6 1 v10z2 (Qq1 k10 (P 9) 7 1 v10z3 (Qq1 k10 (P 9) 8 1 v10z4 (Qq1 k10 (P 9) 9 1 v10z5 (Qq1 k10 (P 9) 10 5 v10z6 (Qq1 k10 (P 9) 15 1 v10z7 (Qq1 k10 (P 9) 16 1 v10z8 (Qq1 k10 (P 9) 17 1 v10z9 (Qq1 k10 (P 9) 18 6 v10z10 (Qq1 k10 (P 9) 24 1 v10z11 (Qq1 k10 (P 9) 25 2 v10z12 (Qq1 k10 (P 9) 27 2 v10z13 (Qq1 k10 (P 9) 29 5 v10z14 v10z15)))))))))))))))
abbrev k11:= K 9 s12
set_option maxRecDepth 50000 in
lemma v11z0: seg k11 (P 9) 0 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z1: seg k11 (P 9) 6 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z2: seg k11 (P 9) 12 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z3: seg k11 (P 9) 16 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z4: seg k11 (P 9) 21 10:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v11z5: tailB k11 (P 9) 31:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z11: P 10 s12 = true:= E 7 s12 (by decide +kernel) (Qq7 k11 (P 9) 6 v11z0 (Qq1 k11 (P 9) 6 6 v11z1 (Qq1 k11 (P 9) 12 4 v11z2 (Qq1 k11 (P 9) 16 5 v11z3 (Qq1 k11 (P 9) 21 10 v11z4 v11z5)))))
abbrev k12:= K 9 s13
set_option maxRecDepth 50000 in
lemma v12z0: seg k12 (P 9) 0 4:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v12z1: seg k12 (P 9) 4 1:= shareSlice ((k6.drop 7).take 1) ((k12.drop 4).take 1) (P 9) (by rfl) v6z5
set_option maxRecDepth 50000 in
lemma v12z2: seg k12 (P 9) 5 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z3: seg k12 (P 9) 7 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z4: seg k12 (P 9) 12 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z5: seg k12 (P 9) 13 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z6: seg k12 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z7: seg k12 (P 9) 15 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z8: seg k12 (P 9) 20 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z9: seg k12 (P 9) 25 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v12z10: tailB k12 (P 9) 28:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z12: P 10 s13 = true:= E 7 s13 (by decide +kernel) (Qq7 k12 (P 9) 4 v12z0 (Qq1 k12 (P 9) 4 1 v12z1 (Qq1 k12 (P 9) 5 2 v12z2 (Qq1 k12 (P 9) 7 5 v12z3 (Qq1 k12 (P 9) 12 1 v12z4 (Qq1 k12 (P 9) 13 1 v12z5 (Qq1 k12 (P 9) 14 1 v12z6 (Qq1 k12 (P 9) 15 5 v12z7 (Qq1 k12 (P 9) 20 5 v12z8 (Qq1 k12 (P 9) 25 3 v12z9 v12z10))))))))))
abbrev k13:= K 9 s14
set_option maxRecDepth 50000 in
lemma v13z0: seg k13 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z1: seg k13 (P 9) 7 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z2: seg k13 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v13z3: tailB k13 (P 9) 17:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z13: P 10 s14 = true:= E 7 s14 (by decide +kernel) (Qq7 k13 (P 9) 7 v13z0 (Qq1 k13 (P 9) 7 4 v13z1 (Qq1 k13 (P 9) 11 6 v13z2 v13z3)))
abbrev k14:= K 9 s15
set_option maxRecDepth 50000 in
lemma v14z0: seg k14 (P 9) 0 11:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z1: seg k14 (P 9) 11 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z2: seg k14 (P 9) 16 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v14z3: tailB k14 (P 9) 23:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z14: P 10 s15 = true:= E 7 s15 (by decide +kernel) (Qq7 k14 (P 9) 11 v14z0 (Qq1 k14 (P 9) 11 5 v14z1 (Qq1 k14 (P 9) 16 7 v14z2 v14z3)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z15: P 10 s16 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z16: P 10 s17 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z17: P 10 s18 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z18: P 10 s19 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z19: P 10 s20 = true:= by decide +kernel
abbrev k20:= K 9 s21
set_option maxRecDepth 50000 in
lemma v20z0: seg k20 (P 9) 0 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z1: seg k20 (P 9) 1 1:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v20z2: seg k20 (P 9) 2 1:= shareSlice ((k7.drop 0).take 1) ((k20.drop 2).take 1) (P 9) (by rfl) v7z0
set_option maxRecDepth 50000 in
lemma v20z3: seg k20 (P 9) 3 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z4: seg k20 (P 9) 6 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z5: seg k20 (P 9) 8 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z6: seg k20 (P 9) 9 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z7: seg k20 (P 9) 12 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z8: seg k20 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z9: seg k20 (P 9) 15 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z10: seg k20 (P 9) 16 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z11: seg k20 (P 9) 17 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z12: seg k20 (P 9) 18 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z13: seg k20 (P 9) 19 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z14: seg k20 (P 9) 20 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z15: seg k20 (P 9) 27 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z16: seg k20 (P 9) 29 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z17: seg k20 (P 9) 31 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z18: seg k20 (P 9) 32 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z19: seg k20 (P 9) 33 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v20z20: tailB k20 (P 9) 37:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z20: P 10 s21 = true:= E 7 s21 (by decide +kernel) (Qq7 k20 (P 9) 1 v20z0 (Qq1 k20 (P 9) 1 1 v20z1 (Qq1 k20 (P 9) 2 1 v20z2 (Qq1 k20 (P 9) 3 3 v20z3 (Qq1 k20 (P 9) 6 2 v20z4 (Qq1 k20 (P 9) 8 1 v20z5 (Qq1 k20 (P 9) 9 3 v20z6 (Qq1 k20 (P 9) 12 2 v20z7 (Qq1 k20 (P 9) 14 1 v20z8 (Qq1 k20 (P 9) 15 1 v20z9 (Qq1 k20 (P 9) 16 1 v20z10 (Qq1 k20 (P 9) 17 1 v20z11 (Qq1 k20 (P 9) 18 1 v20z12 (Qq1 k20 (P 9) 19 1 v20z13 (Qq1 k20 (P 9) 20 7 v20z14 (Qq1 k20 (P 9) 27 2 v20z15 (Qq1 k20 (P 9) 29 2 v20z16 (Qq1 k20 (P 9) 31 1 v20z17 (Qq1 k20 (P 9) 32 1 v20z18 (Qq1 k20 (P 9) 33 4 v20z19 v20z20))))))))))))))))))))
abbrev k21:= K 9 s22
set_option maxRecDepth 50000 in
lemma v21z0: seg k21 (P 9) 0 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z1: seg k21 (P 9) 2 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z2: seg k21 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z3: seg k21 (P 9) 17 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z4: seg k21 (P 9) 19 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z5: seg k21 (P 9) 24 12:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v21z6: tailB k21 (P 9) 36:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z21: P 10 s22 = true:= E 7 s22 (by decide +kernel) (Qq7 k21 (P 9) 2 v21z0 (Qq1 k21 (P 9) 2 9 v21z1 (Qq1 k21 (P 9) 11 6 v21z2 (Qq1 k21 (P 9) 17 2 v21z3 (Qq1 k21 (P 9) 19 5 v21z4 (Qq1 k21 (P 9) 24 12 v21z5 v21z6))))))
abbrev k22:= K 9 s23
set_option maxRecDepth 50000 in
lemma v22z0: seg k22 (P 9) 0 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z1: seg k22 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z2: seg k22 (P 9) 10 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z3: seg k22 (P 9) 14 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z4: seg k22 (P 9) 15 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z5: seg k22 (P 9) 17 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v22z6: tailB k22 (P 9) 22:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z22: P 10 s23 = true:= E 7 s23 (by decide +kernel) (Qq7 k22 (P 9) 9 v22z0 (Qq1 k22 (P 9) 9 1 v22z1 (Qq1 k22 (P 9) 10 4 v22z2 (Qq1 k22 (P 9) 14 1 v22z3 (Qq1 k22 (P 9) 15 2 v22z4 (Qq1 k22 (P 9) 17 5 v22z5 v22z6))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z23: P 10 s24 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z24: P 10 s25 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z25: P 10 s26 = true:= by decide +kernel
abbrev k26:= K 9 s27
set_option maxRecDepth 50000 in
lemma v26z0: seg k26 (P 9) 0 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v26z1: seg k26 (P 9) 6 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v26z2: seg k26 (P 9) 11 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v26z3: seg k26 (P 9) 17 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v26z4: tailB k26 (P 9) 22:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z26: P 10 s27 = true:= E 7 s27 (by decide +kernel) (Qq7 k26 (P 9) 6 v26z0 (Qq1 k26 (P 9) 6 5 v26z1 (Qq1 k26 (P 9) 11 6 v26z2 (Qq1 k26 (P 9) 17 5 v26z3 v26z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z27: P 10 s28 = true:= by decide +kernel
abbrev k28:= K 9 s29
set_option maxRecDepth 50000 in
lemma v28z0: seg k28 (P 9) 0 11:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v28z1: seg k28 (P 9) 11 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v28z2: tailB k28 (P 9) 19:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z28: P 10 s29 = true:= E 7 s29 (by decide +kernel) (Qq7 k28 (P 9) 11 v28z0 (Qq1 k28 (P 9) 11 8 v28z1 v28z2))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z29: P 10 s30 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z30: P 10 s31 = true:= by decide +kernel
abbrev k31:= K 9 s32
set_option maxRecDepth 50000 in
lemma v31z0: seg k31 (P 9) 0 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z1: seg k31 (P 9) 8 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z2: seg k31 (P 9) 11 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v31z3: tailB k31 (P 9) 12:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z31: P 10 s32 = true:= E 7 s32 (by decide +kernel) (Qq7 k31 (P 9) 8 v31z0 (Qq1 k31 (P 9) 8 3 v31z1 (Qq1 k31 (P 9) 11 1 v31z2 v31z3)))
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z32: P 10 s33 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z33: P 10 s34 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z34: P 10 s35 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z35: P 10 s36 = true:= by decide +kernel
abbrev k36:= K 9 s37
set_option maxRecDepth 50000 in
lemma v36z0: seg k36 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v36z1: seg k36 (P 9) 7 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v36z2: seg k36 (P 9) 10 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v36z3: tailB k36 (P 9) 11:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z36: P 10 s37 = true:= E 7 s37 (by decide +kernel) (Qq7 k36 (P 9) 7 v36z0 (Qq1 k36 (P 9) 7 3 v36z1 (Qq1 k36 (P 9) 10 1 v36z2 v36z3)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z37: P 10 s38 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z38: P 10 s39 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z39: P 10 s40 = true:= by decide +kernel
abbrev k40:= K 9 s41
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v40z0: seg k40 (P 9) 0 1:= shareSlice ((k8.drop 4).take 1) ((k40.drop 0).take 1) (P 9) (by rfl) v8z1
set_option maxRecDepth 50000 in
lemma v40z1: seg k40 (P 9) 1 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z2: seg k40 (P 9) 5 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z3: seg k40 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z4: seg k40 (P 9) 10 11:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v40z5: tailB k40 (P 9) 21:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z40: P 10 s41 = true:= E 7 s41 (by decide +kernel) (Qq7 k40 (P 9) 1 v40z0 (Qq1 k40 (P 9) 1 4 v40z1 (Qq1 k40 (P 9) 5 4 v40z2 (Qq1 k40 (P 9) 9 1 v40z3 (Qq1 k40 (P 9) 10 11 v40z4 v40z5)))))
abbrev k41:= K 9 s42
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma v41z0: seg k41 (P 9) 0 1:= shareSlice ((k6.drop 7).take 1) ((k41.drop 0).take 1) (P 9) (by rfl) v6z5
set_option maxRecDepth 50000 in
lemma v41z1: seg k41 (P 9) 1 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z2: seg k41 (P 9) 5 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z3: seg k41 (P 9) 9 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z4: seg k41 (P 9) 10 10:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v41z5: tailB k41 (P 9) 20:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z41: P 10 s42 = true:= E 7 s42 (by decide +kernel) (Qq7 k41 (P 9) 1 v41z0 (Qq1 k41 (P 9) 1 4 v41z1 (Qq1 k41 (P 9) 5 4 v41z2 (Qq1 k41 (P 9) 9 1 v41z3 (Qq1 k41 (P 9) 10 10 v41z4 v41z5)))))
abbrev k42:= K 9 s43
set_option maxRecDepth 50000 in
lemma v42z0: seg k42 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v42z1: seg k42 (P 9) 5 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v42z2: tailB k42 (P 9) 9:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z42: P 10 s43 = true:= E 7 s43 (by decide +kernel) (Qq7 k42 (P 9) 5 v42z0 (Qq1 k42 (P 9) 5 4 v42z1 v42z2))
abbrev k43:= K 9 s44
set_option maxRecDepth 50000 in
lemma v43z0: seg k43 (P 9) 0 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v43z1: seg k43 (P 9) 7 6:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v43z2: seg k43 (P 9) 13 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v43z3: seg k43 (P 9) 17 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v43z4: tailB k43 (P 9) 25:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z43: P 10 s44 = true:= E 7 s44 (by decide +kernel) (Qq7 k43 (P 9) 7 v43z0 (Qq1 k43 (P 9) 7 6 v43z1 (Qq1 k43 (P 9) 13 4 v43z2 (Qq1 k43 (P 9) 17 8 v43z3 v43z4))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z44: P 10 s45 = true:= by decide +kernel
abbrev k45:= K 9 s46
set_option maxRecDepth 50000 in
lemma v45z0: seg k45 (P 9) 0 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v45z1: seg k45 (P 9) 8 8:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v45z2: tailB k45 (P 9) 16:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z45: P 10 s46 = true:= E 7 s46 (by decide +kernel) (Qq7 k45 (P 9) 8 v45z0 (Qq1 k45 (P 9) 8 8 v45z1 v45z2))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z46: P 10 s47 = true:= by decide +kernel
abbrev k47:= K 9 s48
set_option maxRecDepth 50000 in
lemma v47z0: seg k47 (P 9) 0 10:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z1: seg k47 (P 9) 10 7:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v47z2: tailB k47 (P 9) 17:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z47: P 10 s48 = true:= E 7 s48 (by decide +kernel) (Qq7 k47 (P 9) 10 v47z0 (Qq1 k47 (P 9) 10 7 v47z1 v47z2))
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z48: P 10 s49 = true:= by decide +kernel
abbrev k49:= K 9 s50
set_option maxRecDepth 50000 in
lemma v49z0: seg k49 (P 9) 0 15:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v49z1: tailB k49 (P 9) 15:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z49: P 10 s50 = true:= E 7 s50 (by decide +kernel) (Qq7 k49 (P 9) 15 v49z0 v49z1)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z50: P 10 s51 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z51: P 10 s52 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z52: P 10 s53 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z53: P 10 s54 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z54: P 10 s55 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z55: P 10 s56 = true:= by decide +kernel
abbrev k56:= K 9 s57
set_option maxRecDepth 50000 in
lemma v56z0: seg k56 (P 9) 0 5:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z1: seg k56 (P 9) 5 2:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z2: seg k56 (P 9) 7 1:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z3: seg k56 (P 9) 8 4:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z4: seg k56 (P 9) 12 3:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z5: seg k56 (P 9) 15 9:= by decide +kernel
set_option maxRecDepth 50000 in
lemma v56z6: tailB k56 (P 9) 24:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z56: P 10 s57 = true:= E 7 s57 (by decide +kernel) (Qq7 k56 (P 9) 5 v56z0 (Qq1 k56 (P 9) 5 2 v56z1 (Qq1 k56 (P 9) 7 1 v56z2 (Qq1 k56 (P 9) 8 4 v56z3 (Qq1 k56 (P 9) 12 3 v56z4 (Qq1 k56 (P 9) 15 9 v56z5 v56z6))))))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z57: P 10 s58 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z58: P 10 s59 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z59: P 10 s60 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z60: P 10 s61 = true:= by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma z61: P 10 s62 = true:= by decide +kernel
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux.Small889
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma join_checked (z0: P 10 s1 = true) (z1: P 10 s2 = true) (z2: P 10 s3 = true) (z3: P 10 s4 = true) (z4: P 10 s5 = true) (z5: P 10 s6 = true) (z6: P 10 s7 = true) (z7: P 10 s8 = true) (z8: P 10 s9 = true) (z9: P 10 s10 = true) (z10: P 10 s11 = true) (z11: P 10 s12 = true) (z12: P 10 s13 = true) (z13: P 10 s14 = true) (z14: P 10 s15 = true) (z15: P 10 s16 = true) (z16: P 10 s17 = true) (z17: P 10 s18 = true) (z18: P 10 s19 = true) (z19: P 10 s20 = true) (z20: P 10 s21 = true) (z21: P 10 s22 = true) (z22: P 10 s23 = true) (z23: P 10 s24 = true) (z24: P 10 s25 = true) (z25: P 10 s26 = true) (z26: P 10 s27 = true) (z27: P 10 s28 = true) (z28: P 10 s29 = true) (z29: P 10 s30 = true) (z30: P 10 s31 = true) (z31: P 10 s32 = true) (z32: P 10 s33 = true) (z33: P 10 s34 = true) (z34: P 10 s35 = true) (z35: P 10 s36 = true) (z36: P 10 s37 = true) (z37: P 10 s38 = true) (z38: P 10 s39 = true) (z39: P 10 s40 = true) (z40: P 10 s41 = true) (z41: P 10 s42 = true) (z42: P 10 s43 = true) (z43: P 10 s44 = true) (z44: P 10 s45 = true) (z45: P 10 s46 = true) (z46: P 10 s47 = true) (z47: P 10 s48 = true) (z48: P 10 s49 = true) (z49: P 10 s50 = true) (z50: P 10 s51 = true) (z51: P 10 s52 = true) (z52: P 10 s53 = true) (z53: P 10 s54 = true) (z54: P 10 s55 = true) (z55: P 10 s56 = true) (z56: P 10 s57 = true) (z57: P 10 s58 = true) (z58: P 10 s59 = true) (z59: P 10 s60 = true) (z60: P 10 s61 = true) (z61: P 10 s62 = true): P 11 init = true:= by
  rw [exactSeed]
  apply E 8 s0 (by decide +kernel)
  rw [cs_eq]
  simp only [cs,List.all_cons,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,List.all_nil,Bool.and_self]
lemma root_checked: P 11 init = true:= join_checked z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27 z28 z29 z30 z31 z32 z33 z34 z35 z36 z37 z38 z39 z40 z41 z42 z43 z44 z45 z46 z47 z48 z49 z50 z51 z52 z53 z54 z55 z56 z57 z58 z59 z60 z61
end PEqualNP.Outside.V_meta_124005__k12_aux.Small889
namespace PEqualNP.Outside.V_meta_124005__k12_aux
lemma finalResidual: Qq0 33522687 (inpA 1017) 11:= SupportCombine.assemble OmitFour.r505 (Lane761.cover_of Small761.root_checked) (Lane889.cover_of Small889.root_checked) OmitFour.r953 OmitFour.r985 liveAllEight
end PEqualNP.Outside.V_meta_124005__k12_aux

theorem PEqualNP.Outside.V_meta_124005__k12: (∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i: Fin 5) (j: Fin 5)=> Nat.testBit 23776879 (5 * i.val + j.val)) C) ∧
(∀ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i: Fin 5) (j: Fin 5)=> Nat.testBit 23776879 (5 * i.val + j.val)) C →
  12 ≤ C.size):= by
  refine ⟨PEqualNP.Outside.V_meta_124005__k12_aux.upper12,?_⟩
  intro C hf _ hr
  exact PEqualNP.Outside.V_meta_124005__k12_aux.circuitLB (PEqualNP.Outside.V_meta_124005__k12_aux.finish12 PEqualNP.Outside.V_meta_124005__k12_aux.finalResidual) C hf hr
