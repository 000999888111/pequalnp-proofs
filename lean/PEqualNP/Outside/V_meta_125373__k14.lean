import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_125373__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def build : ℕ → Finset α → Prop
  | 0,av => goal ∈ av
  | k + 1,av => build k av ∨
      (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ ∃ z ∈ bop a b,build k (insert z av)) ∨
      (∃ a ∈ av,∃ z ∈ uop a,build k (insert z av))
def reachAv : ℕ → Finset α → Finset α → Prop
  | 0,av0,av => av ⊆ av0
  | u + 1,av0,av => reachAv u av0 av ∨
      (∃ a ∈ av0,∃ b ∈ av0,a ≠ b ∧ ∃ z ∈ bop a b,reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0,∃ z ∈ uop a,reachAv u (insert z av0) av)
def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b,a ≠ b ∧ A = {a,b} ∧ z ∈ bop a b) ∨ (∃ a,A = {a} ∧ z ∈ uop a)
def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α,stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTrace : List α → Finset α → Prop
  | [],s => s = {goal}
  | z :: zs,s => ∃ s',liveStep bop uop s z s' ∧ liveTrace zs s'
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
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a,hsub ha,z,hz,ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
    · exact Or.inr (Or.inr ⟨a,ha,z,hz,ih tail⟩)
theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h
theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a,h ha,b,h hb,hab,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a,h ha,z,hz,Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
    · exact Or.inr (Or.inr ⟨x,hx,w,hw,ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A,rest,hok,_,hseq,rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α,zs.length ≤ k ∧ ∃ s ⊆ av,liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
    · obtain ⟨zs,hlen,s,hs,htr⟩ := ih skip
      exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
    · obtain ⟨zs,hlen,t,ht,htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        let s : Finset α := ({a,b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a,b},rest,Or.inl ⟨a,b,hab,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
    · obtain ⟨zs,hlen,t,ht,htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs,Nat.le_succ_of_le hlen,t,sub,htr⟩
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
        refine ⟨z :: zs,Nat.succ_le_succ hlen,s,hs,insert z rest,
          ⟨{a},rest,Or.inr ⟨a,rfl,hz⟩,fun hm => hzout (hs hm),rfl,rfl⟩,?_⟩
        simpa [rest,Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hseq,rfl⟩,htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · exact Or.inr (Or.inl ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),
        b,hseq ▸ Finset.mem_union_left _ (by simp),hab,z,hz,build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a,hseq ▸ Finset.mem_union_left _ (by simp),z,hz,build_subset hb hsub⟩)
theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton,List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    (huop : ∀ a,∀ z ∈ uop a,D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s,D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,rfl,rfl⟩,htl⟩
    obtain ⟨w,hw,hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨a,Finset.mem_union_left _ (by simp),huop a w hz hD⟩
    · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b,∀ z ∈ bop a b,D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s,D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal,by simp [h],hd⟩
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,hout,rfl,rfl⟩,htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w,hw,hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a,Finset.mem_union_left _ (by simp),ha⟩
        · exact ⟨b,Finset.mem_union_left _ (by simp),hb⟩
      · exact ⟨w,Finset.mem_union_right _ hw,hD⟩
    · simp only [Finset.card_singleton,List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ,stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _,[],s => s = {goal}
  | ls,z :: zs,s => ∃ s',liveStepPor bop uop ls s z s' ∧ livePor z zs s'
variable {bop uop goal}
theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s',⟨A,rest,hok,_,hz,hs,hs'⟩,htl⟩
    exact ⟨s',⟨A,rest,hok,hz,hs,hs'⟩,ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0,liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm,liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
  rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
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
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1,hs1',← hr2_eq]
      rw [this,Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
    · simpa [Finset.mem_insert,hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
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
def listLex : List ℕ → List ℕ → Prop
  | [],[] => False
  | a :: xs,b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _,_ => False
lemma listLex_irrefl : ∀ xs,¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_,htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl,ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs,xs.length = t ∧ P xs) →
    ∃ xs,xs.length = t ∧ P xs ∧ ∀ ys,ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs,hlen,hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[],rfl,hP,fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ,∃ tl : List ℕ,tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs,hlen,hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a,tl,Nat.succ.inj hlen,hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ,tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0,htl_len,htl_P,htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl,hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt,Nat.succ.inj hly,hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [],s0,s => s = s0
  | z :: zs,s0,s => ∃ sm,liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2,h2,rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm,hs,htr⟩
    exact ⟨sm,hs,ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm,hst,htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys,ys.length = t → (∃ s' ⊆ av0,liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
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
    rcases htr with ⟨s_next,hst2,htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A,rest,hok,hz,hs,hs'⟩
        exact ⟨A,rest,hok,Or.inl rfl,hz,hs,hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev,traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur,traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev,traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm,hs1,hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur,rfl,hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm,liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm,hsu,htr_u⟩
              obtain ⟨s_prev,htr_p,hst1⟩ := ihp sm htr_u
              exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev,hr_prev,hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next,hst_short,htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full,hp] at hlen; simp only [List.length_append,List.length_cons,List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm,hst_a,⟨s_next,hst_b,htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,List.length_cons,List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full,hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next,hpor2,htl_por⟩
theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ,zs.length ≤ k ∧ ∃ s ⊆ av0,livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0,hle0,s0,hs0,htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ,∃ zs : List ℕ,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal zs s :=
    ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ,zs.length = t ∧ ∃ s ⊆ av0,liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs,zs.length < t → ∀ s ⊆ av0,¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
  obtain ⟨zs,hzs_len,⟨s,hs,htr⟩,hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0,liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs,hzs_len ▸ ht_le,s,hs,?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem af {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl
theorem an {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl
theorem bn {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α),P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a,ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w,rfl,by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1,post,rfl⟩ := List.append_of_mem hb'
        exact ⟨[],l1,post,Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1,post,rfl⟩ := List.append_of_mem ha'
        exact ⟨[],l1,post,Or.inr rfl⟩
      · obtain ⟨l0,l1,post,h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0,l1,post,Or.inl (by simp [h])⟩
        · exact ⟨x :: l0,l1,post,Or.inr (by simp [h])⟩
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
    rw [this,← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq,laneVal_eq,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L,laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L,laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_,fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ,Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
      | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ),x < 64 ^ L → y < 64 ^ L →
    (∀ l < L,laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L,laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide,fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L,laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt',hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ),a < 64 ^ k → b < 64 ^ k → (∀ l < k,laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero,laneVal_zero,laneVal_zero,hmod]
    | succ l => rw [laneVal_succ,laneVal_succ,laneVal_succ,hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_,lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma laneVal_guard_iff : ∀ (L x : ℕ),x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L,32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ,(a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr,decide_true,Bool.true_and]; rw [← Nat.testBit_land,h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,← Nat.testBit_land,h]
      · rintro ⟨hlo,hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land,h64,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at h1
          simp only [hr,decide_true,Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land,h64,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow] at h1
          rw [hr',Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm,hd,ih (x / 64) hx']
    have hbit32 : ∀ v < 64,(v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0,htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes,1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length,laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0,0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt,hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; omega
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
    rw [this,← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b,a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM,Nat.and_comm,Nat.or_comm,Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land,Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land,Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land,Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av,∃ b' ∈ av,a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1,Nat.and_comm,restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1,Nat.and_assoc,Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he,Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0,Nat.zero_or]; exact hb
        · rw [ha1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0,Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he,Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M',ham,b &&& M',hbm,he,
                Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av,(z &&& M') ∈ uopM M' a') := by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M',ham,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,h0,h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s,inAvailM M' av (w &&& M')) →
      ∃ m,m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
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
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest,inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs,Finset.filter_union]
        have hu := Finset.card_union_le (({a,b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a,b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert,Finset.filter_singleton]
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
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1,h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h0]; left; simp
              · rw [restrict_or,h0,Nat.zero_or]; exact hb_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hb_inv
              · rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h0]; left; simp
              · rw [restrict_or,h0,Nat.or_zero]; exact ha_inv
            · simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and,h1,Nat.and_assoc,Nat.and_self]; exact ha_inv
              · rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest,inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m',?_,hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa,hfb,Bool.false_eq_true,↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa,hfb,hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa',hfb',hfz',Bool.false_eq_true,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
        · have hinv' : ∀ w ∈ insert z rest,inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest,inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a',ha',b',hb',hab',z &&& M',hz',hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq,Bool.eq_iff_iff,isFlatOn_iff,isFlatOn_iff,restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs,Finset.filter_union,Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton,Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert,hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest,inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m',hm',hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
        · have hinv' : ∀ w ∈ insert z rest,inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m',hm',hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m',by simp only [List.length_cons]; omega,hb'⟩
        · have hinv' : ∀ w ∈ insert z rest,inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m',hm',hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1,by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a',ha',z &&& M',hz',hb'⟩)⟩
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
    | zero => simp only [enc,Nat.testBit_zero,List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one,List.getD_cons_succ,← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf,testBit_enc,getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf,testBit_enc,getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,testBit_loOf,testBit_loOf,testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,testBit_loOf,testBit_loOf,testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land,testBit_hiOf,testBit_hiOf,testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor,testBit_hiOf,testBit_hiOf,testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs,M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs,M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_hiOf,testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr,Nat.testBit_xor,hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p,q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
  exact ⟨hMp,htp,hMq,htq⟩
end Encoding
abbrev W := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev W.tt (w : W) : ℕ := w.1
abbrev W.lo (w : W) : ℕ := w.2.1
abbrev W.hi (w : W) : ℕ := w.2.2.1
abbrev W.s0 (w : W) : ℕ := w.2.2.2.1
abbrev W.s1 (w : W) : ℕ := w.2.2.2.2.1
abbrev W.a (w : W) : ℕ := w.2.2.2.2.2.1
abbrev W.b (w : W) : ℕ := w.2.2.2.2.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2.2.2.2.2
abbrev St := ℕ × ℕ × List W
abbrev St.ls (w : St) : ℕ := w.1
abbrev St.pz (w : St) : ℕ := w.2.1
abbrev St.ws (w : St) : List W := w.2.2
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
  | cons x xs ih => simp [ncuts_cons,ih,Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons,ih]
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
    rw [brec,ih,List.map_cons,List.contains_cons]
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
  unfold isFreshW; simp only [brec,memW_eq]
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
  simp only [b0,b1,bm,Bool.false_eq_true,↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k,revK xs acc k = k (xs.reverse ++ acc) := by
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
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩ :: a :: b :: r))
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
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩ :: a :: r))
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
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls,pz,c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls,pz,c⟩] else [])
  else [⟨ls,pz,c⟩]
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
  let nw : W := ⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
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
  | [],_,_ => []
  | b :: post,mid,pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: rest,pre,preCut =>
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
  let nw : W := ⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [],_,_ => []
  | a :: post,pre,preCut =>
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
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool),(if b1 = true then c else false) = (b1 && c) := by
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
    rw [st_eq,brec,brec,ih,bOne_eq,bOne_eq]
    simp only [kidsBInner,List.any_append]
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
    rw [st_eq,brec,ih,bInner_eq]
    simp only [kidsBOuter,List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq,brec,revK_eq,orB_eq,callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool),(if b1 = true then c else false) = (b1 && c) := by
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
    rw [brec,ih,uOne_eq]
    simp only [kidsU,List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq,orB_eq,brec,bOuter_eq,uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem splitStep (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun (s : St) => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun (s : St) => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng,Bool.false_or,Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c,hc,hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s,hs,hc⟩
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
  x < 64 ^ L ∧ ∀ l < L,laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧
  (w.lo = loOf pairs w.tt) ∧
  (w.hi = hiOf pairs w.tt) ∧
  (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  (bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0,0)).1 = 0)) ∧
  (bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1)) ∧
  (w.c = w.a ||| w.b)
lemma WWF.sub {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
lemma WWF.hlo {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
lemma WWF.hhi {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
lemma WWF.hs1 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
lemma WWF.hs0 {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
lemma WWF.ha {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0,0)).1 = 0) := h.2.2.2.2.2.1
lemma WWF.hb {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1) := h.2.2.2.2.2.2.1
lemma WWF.hc {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W} (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0,0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1,fun l hl => ?_⟩
  rw [hw.hc,laneVal_lor]
  have ⟨ha1,haP⟩ := hw.ha.2 l hl
  have ⟨hb1,hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1,h2⟩ := bit01_or ha1 hb1
  refine ⟨h1,fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_land,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1,hw.hlo,hw.hhi,Nat.testBit_xor,testBit_loOf,testBit_hiOf]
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
    WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩ := by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [restrict_and,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_and]
  · rw [ha.hhi,hb.hhi,hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1,fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩ := ha.ha.2 l hl; have ⟨v1,vP⟩ := hb.ha.2 l hl
    obtain ⟨h1,h2⟩ := bit01_or u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h,Nat.zero_and]
    · rw [vP h,Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1,fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩ := ha.hb.2 l hl; have ⟨v1,vP⟩ := hb.hb.2 l hl
    obtain ⟨h1,h2⟩ := bit01_and u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_and,uP (h2 he).1,vP (h2 he).2,Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt,lo,hi,s0,s1,xa,xb,xa ||| xb⟩ := by
  refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
  · rw [restrict_or,ha.sub,hb.sub]
  · rw [ha.hlo,hb.hlo,loOf_or]
  · rw [ha.hhi,hb.hhi,hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1,fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1,uP⟩ := ha.ha.2 l hl; have ⟨v1,vP⟩ := hb.ha.2 l hl
    obtain ⟨h1,h2⟩ := bit01_and u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_or,uP (h2 he).1,vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1,fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1,uP⟩ := ha.hb.2 l hl; have ⟨v1,vP⟩ := hb.hb.2 l hl
    obtain ⟨h1,h2⟩ := bit01_or u1 v1
    refine ⟨h1,fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
    · rw [vP h,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes,p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt,lo,hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩ := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (M ^^^ a.tt) &&& M = M ^^^ a.tt
    apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land,Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo,loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi,hiOf_xor (fun pq h => (hM_p pq h).2)]
  · change a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) ^^^ ((2 ^ pairs.length - 1) ^^^ a.hi)
    rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · change a.hi &&& a.s1 = ((2 ^ pairs.length - 1) ^^^ a.lo) &&& a.s1
    rw [ha.hs1,ha.hlo,ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,testBit_loOf,testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr,↓reduceDIte,decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩ := ha.hb.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem : lanes.getD l (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_self]
  · refine ⟨ha.ha.1,fun l hl => ?_⟩
    obtain ⟨h1,hP⟩ := ha.ha.2 l hl
    refine ⟨h1,fun he => ?_⟩
    have hmem : lanes.getD l (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem),hP he,Nat.xor_zero]
  · rw [ha.hc,Nat.or_comm]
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
  rw [ha.hc,hb.hc]
  cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
  rcases hz with ⟨rfl,_⟩
  revert hd; simp only [Nat.testBit_xor,hp,hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land,Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1,hpr.2.2.2]
    obtain ⟨t,ht,hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hd]
  · simp only [hr,decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr,decide_true,List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1,hpr.2.2.2⟩
    obtain ⟨t,ht,hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w,hw,?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr,hd.1,hd.2]
  · simp only [hr,decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w,hw,hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ),liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ,R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R,w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S,w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm,Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w,hw,hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a,hs' ▸ by simp,h1⟩
          · exact Or.inl ⟨b,hs' ▸ by simp,h2⟩
        · exact Or.inl ⟨w,hs' ▸ by simp [hw'],hd⟩
      · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs',Finset.card_insert_of_notMem (by simp [hab,ha_nr]),Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R',S',hR',hS',hdisj,hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)),S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]),?_,fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a,by simp,h1⟩
                · exact Or.inl ⟨b,by simp,h2⟩
              · exact Or.inl ⟨w,by simp [hwz,hw],hw0⟩
            · exact Or.inr ⟨w,hw,hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R',insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS),?_,fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
              · exact Or.inl ⟨w,hw,hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a,by simp,h1⟩
                  · exact Or.inr ⟨b,by simp,h2⟩
                · exact Or.inr ⟨w,by simp [hwz,hw],hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R',S',hRrest.trans (fun u hu => hs' ▸ by simp [hu]),hSrest.trans (fun u hu => hs' ▸ by simp [hu]),hdisj,hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs',Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs',Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest,{a},fun u hu => hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr,fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w,hw,hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1,hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a,Finset.mem_singleton_self _,?_⟩
        rw [hzeq,Nat.testBit_xor,Nat.testBit_xor,hpr.1,hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w,hw',hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest,WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length),r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r,pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq,lor_eq,lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,Nat.testBit_lor,testBit_ncuts,Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr,decide_true,Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w,hw,?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr,hu1,hu2]
  · simp only [hr,decide_false]
    have ⟨h1,h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w,hw,hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1,h2,h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W),(ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length),r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r,pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq,lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor,Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr,decide_true,Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr,decide_false]
      have ⟨h1,h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1,h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest,WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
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
    simp only [stT_eq,st_eq,brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone,↓reduceIte]
    · simp only [hdone,Bool.false_eq_true,↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ),A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r,pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1,h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [h1,h2,hlt]
      have hhi_s1 : ∀ r,pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1,h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [h1,h2,hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
          · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        · right; right; right; exact ⟨u,hu,hu1,hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
        · right; right; left; exact ⟨u,hu,hu1,hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
          · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1,↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length),r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq,Nat.testBit_lor,h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r,lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
            · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
            · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf,↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1,Bool.false_eq_true,↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1,↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length),(Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt,u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt,u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
            · left; rw [lor_eq,Nat.testBit_lor,h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq,Nat.testBit_lor,WWF_testBit_s0 hwf_w]; simp [hr,hu1,hu2]
              · right; right; left; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s,lor_eq,Nat.testBit_lor,land_eq,WWF_testBit_sA hwf_w]; simp [hr,hu1,hu2]
              · right; right; right; exact ⟨u,Finset.mem_erase.mpr ⟨huw,hu⟩,hu1,hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf,↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1,Bool.false_eq_true,↓reduceIte,orB_eq,Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf,↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0,↓reduceIte]
  · simp only [h0,Bool.false_eq_true,↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R,S,hR,hS,hdisj,hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd,List.length_map,hc,hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp,by simp⟩)
lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a,rfl,ha⟩ := singleton_list_map hnd h
    simp [reach1W,orB_eq,ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s',⟨A,rest,hok,hout,hs,rfl⟩,htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr,Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a,b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs',Finset.card_pair hab]
      match ws,hlen,hs' with
      | [x,y],_,hs' =>
        have hxy_fs : ({x.tt,y.tt} : Finset ℕ) = {a,b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a,b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a,b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1,h2⟩ | exact Or.inr ⟨h1,h2⟩
        simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W,orB_eq,h1,h2,← he]
        · rcases hz.1 with he | he
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq]; left; rw [h1,h2,Nat.and_comm,← he]
          · simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq,lor_eq]; right; rw [h1,h2,Nat.or_comm,← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x,rfl,hx⟩ := singleton_list_map hnd hs'
      simp only [uopM,Finset.mem_filter,Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W,orB_eq,hx,hae]
lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws,w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ,a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_xor,Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W,reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W,orB_eq,Bool.or_eq_true,Nat.beq_eq] at hr1
          simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd,List.length_map,hlen2] at hcard_ws
    match zs,hlen2 with
    | [z1,z2],_ =>
      rcases h with ⟨s1,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨s2,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2,Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
        rcases hok1 with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws,hcard_ws,hws_ne with
      | [x],_,_ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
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
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · exfalso
            have hsub2 : ({u,v} : Finset ℕ) ⊆ {z1,a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
            have hxt : x.tt = target := by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,hxa]
            simp [reach2W,orB_eq,hxt]
      | [x,y],_,_ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt,y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq,xor_eq]
        have hmem_xy : ∀ u,u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert,Finset.mem_singleton] using hu
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h,Nat.and_comm]
              · right; rw [h,Nat.or_comm]
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u,v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1,v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u,z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩ := hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            have habsorb : ∀ p q : ℕ,(p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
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
          rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u,v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w,(w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1,v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v,hmem_xy v (Finset.mem_union_right _ hv),Or.inl ⟨rfl,rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u,z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u,hmem_xy u (Finset.mem_union_right _ hu),Or.inr ⟨rfl,rfl⟩⟩
            obtain ⟨w,hw,hpair⟩ := hother
            simp only [bopM,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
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
            have hat : a = target := by rw [hz2_eq,hz1_eq,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x,y,w],_,_ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]),fun he => h1.1 (by simp [he]),fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt,y.tt,w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs,Finset.card_insert_of_notMem (by simp [hnd3.1,hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]),Finset.card_singleton]
        rcases hok1 with ⟨a,b,hab,rfl,hz1⟩ | ⟨a,rfl,_⟩
        · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩ | ⟨u,rfl,_⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c,hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1,c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1,c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert,Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
            have habc : ({a,b,c} : Finset ℕ) = {x.tt,y.tt,w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a,b} : Finset ℕ) ∪ {a} = {a,b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a,b} : Finset ℕ) ∪ {b} = {a,b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt,y.tt,w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt,y.tt,w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt,y.tt,w.tt} : Finset ℕ) := habc ▸ by simp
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
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h,Nat.and_comm]
                · right; rw [h,Nat.or_comm]
            simp only [reach2W,st_eq,orB_eq,Bool.or_eq_true,Nat.beq_eq,land_eq,lor_eq]
            have hl3 : ∀ p q r : ℕ,(p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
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
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1',Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a,b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u,v,huv,rfl,_⟩ | ⟨u,rfl,_⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1',Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1',Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _,hc,_ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0,0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest,WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1,hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC,List.map_cons,List.sum_cons,List.toFinset_cons,Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0,0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0,0)).1 w.tt = true
    · simp only [hf,↓reduceIte,Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf,hc0,Nat.zero_add]; exact iht
def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0,0)).1
    let lb_l := (lanes.getD l (0,0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ,∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws,inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0,0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩ := hL_ok _ hmem
  obtain ⟨_,u,av,hr_av,hav_ws,heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset,inAvailM (lanes.getD l (0,0)).1 av (t &&& (lanes.getD l (0,0)).1) := by
    intro t ht; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m,hm_le,hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0,0)).2 ≤ u + m := by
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
    simp only [List.nil_append,kidsBInner,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append,kidsBInner,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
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
    simp only [List.nil_append,kidsBOuter,List.mem_append,List.reverse_nil,ncuts_nil,lor_eq,Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append,kidsBOuter,List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons,List.append_assoc,ncuts_cons,lor_eq,Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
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
    (hge32 : ∀ l < lanes.length,32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA,keepB with
      | false,false => pz0
      | true,false => pz0 - a.c
      | false,true => pz0 - b.c
      | true,true => (pz0 - a.c) - b.c
    let cws := match keepA,keepB with
      | false,false => nw :: r
      | true,false => nw :: a :: r
      | false,true => nw :: b :: r
      | true,true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length,laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length,laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true,laneVal_land,laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length,laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length,laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl,hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0,0)).1
      let lb_l := (lanes.getD l (0,0)).2
      ∃ u' : ℕ,∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r),inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r,x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons]
    have ⟨_,_,hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
      · refine ⟨u + 1,av,reachAv_snoc_noop hr_av,?_,?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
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
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land,hboth0.1,hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0,0)).1 av (nw.tt &&& (lanes.getD l (0,0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h0]; left; simp
            · rw [restrict_or,h0,Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h1,Nat.and_comm,Nat.and_assoc,Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or,h1,Nat.or_comm,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h0]; left; simp
            · rw [restrict_or,h0,Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true]
            · rw [restrict_and,h1,Nat.and_assoc,Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or,h1,lor_M_of_sub (by rw [Nat.and_assoc,Nat.and_self])]; right; left; rfl
      refine ⟨u,av,hr_av,?_,?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_,hsub0.1,fun l hl => ⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega,u',av',hr',fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl,hsa.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes,p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length,32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length,laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0,0)).1
      let lb_l := (lanes.getD l (0,0)).2
      ∃ u' : ℕ,∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r),inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_,u,av,hr_av,hav_ws,heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r,x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC,List.map_cons,List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons,hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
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
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0,0)).1 av (nw.tt &&& (lanes.getD l (0,0)).1) := by
        rw [hnw_tt,restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0,Nat.xor_zero]
        · left; rw [h1,Nat.xor_self]
      refine ⟨u,av,hr_av,?_,by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_,hsub0.1,fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega,hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte,Bool.false_eq_true]
  · refine ⟨hsub0.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega,u',av',hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto),heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1,fun l hl => ?_⟩
    obtain ⟨u',av',hr',hav',heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl,hsub0.2 l hl]
    refine ⟨by omega,u',av',hr',hav',?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC,List.map_cons,List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws,WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls,pz,ws⟩,
      ∃ zs',zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x,rfl,hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s',⟨A,rest,hok,hpor_c,hout,hs,rfl⟩,htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length,32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls,cpz,cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true,↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd,m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0,m60]
    rcases hok with ⟨a_tt,b_tt,hab_tt,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa,hwa_in,rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb,hwb_in,rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt,b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W,(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs',zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws,WWF M pairs lanes w) ∧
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
        have hwf_r : ∀ w ∈ r,WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool,z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert,Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false,h⟩
          · exact ⟨true,h⟩
        obtain ⟨isOr,hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt,b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase,← hset]
          simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr,h1,h2⟩
          · rintro ⟨hv,h1,h2⟩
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
            cws = (match keepA,keepB with | false,false => nw :: r | true,false => nw :: a :: r | false,true => nw :: b :: r | true,true => nw :: a :: b :: r) ∧
            cpz = (match keepA,keepB with | false,false => pz0 | true,false => pz0 - a.c | false,true => pz0 - b.c | true,true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws,WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv,fun h => ha' (h ▸ hv),fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r,pz0,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw,hz_nb,hz_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv,fun h => ha' (h ▸ hv),h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv,h1,fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],List.nodup_cons.mpr ⟨by simp [hab',ha_nr],List.nodup_cons.mpr ⟨hb_nr,hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv,h1,h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfs_c,Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
        obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq,hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length,31 ≤ laneVal pz0 j := by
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
              rw [hsab.2 l hl,hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r,ncuts_append,Nat.or_assoc]
        have hbin : ⟨z,cpz,cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq,land_eq,lor_eq,pz0,nw,zc,za,zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte,Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq,lor_eq,← hz_eq] using hfr
          simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut,lor_eq,Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if,hcond_pz0,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo,zhi,zs1,zs0,land_eq,lor_eq,xor_eq] using hbase_eq
          rw [hnw_eq,hz_if,hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka,hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq,ncuts_cons] using hcut
            simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq,lor_eq,← hcut,ncuts_cons,ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b,hgd_b,hcut_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z,cpz,cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z,cpz,cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW,r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z,cpz,cws⟩,hmem_out,zs',hle',hnc,hwfc,hstep_inv',hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W),(cws.map W.tt).Nodup → (∀ w ∈ cws,WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
            have h1 := Finset.card_union_le ({wa.tt,wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnc,hfc,Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0,l1,post,hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c,hc,rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
        · obtain ⟨c,hc,rest_ex⟩ := go hws (by rw [hs,Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c,List.mem_append_left _ hc,rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a,ha_in,rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd,hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0,post,hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r,WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z,m60 ^^^ a.lo,m60 ^^^ a.hi,a.hi &&& a.s1,a.s1,a.b,a.a,a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v,v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase,← hs]
        simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr,hne⟩
        · rintro ⟨hv,hne⟩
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
        cases hka : keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr,hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw,hz_na,hz_nr],List.nodup_cons.mpr ⟨ha_nr,hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws,WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws,hka,↓reduceIte,Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv,fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,henne,nw]
          constructor
          · rintro (rfl | rfl | ⟨hv,_⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv,h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt,← List.toFinset_card_of_nodup hnd_c,hfc,Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz,hka,↓reduceIte,Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r,ncuts_append]
      have hun : ⟨z,cpz,cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq,← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq,← hzeq] using hfr
        simp only [hpor',Bool.not_true,Bool.false_eq_true,↓reduceIte,hpz0',hfr',List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt,Nat.xor m60 a.lo,Nat.xor m60 a.hi,Nat.land a.hi a.s1,a.s1,a.b,a.a,a.c⟩ : W) = nw := by
          simp [nw,hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut,lor_eq,Nat.or_comm]; rfl
        rw [hnw_eq,hbase_eq,show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws,cpz,hka,↓reduceIte,Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq,ncuts_cons] using hcut
          simp only [hle_b,hcut_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b,hgd_b,Bool.and_self,↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z,cpz,cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z,cpz,cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap,Bool.false_eq_true,↓reduceIte]
      exact ⟨⟨z,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',hle',hnd_c,hwfc,hstep_inv,hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws,WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x,rfl,hx⟩ := singleton_list_map hnd hpor
    simp [noptF,isGoalW_eq,hx]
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
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls,pz,ws⟩
        rw [hst,Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq,hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c,hc,zs',hle',hnc,hwfc,hinvc,hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m,_) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0,0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0,0)).1 = (lanes.getD l (0,0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB],fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_,fun l hl => ?_⟩
    · simp only [List.length_cons,Nat.pow_succ,Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit,fun he => ?_⟩
        simpa [Nat.beq_eq,land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws,WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length,laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pow_pos (by decide : 0 < 64),fun l _ => ⟨by simp [sumC,sumLaneC,laneVal_eq],by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest,WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r,hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1,fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl,(hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl,by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 8959695723
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def,Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INPUTS : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def avM (M : ℕ) : Finset ℕ := (INPUTS.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def Bound (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)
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
  ⟨w,lo,hi,s0,s1,a,b,Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [],acc => acc.reverse
  | x :: xs,acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INPUTS.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INPUTS.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INPUTS.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,land_eq,lor_eq,xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩ := h
  refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh,testBit_enc,getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step,List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step,List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W,w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,beh_testBit,mapstep_row]
  by_cases h : r < W.length
  · simp only [h,↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h,↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W,w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit,row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r,NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land,testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r,NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor,testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W,w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r,(r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit,mapstep_row]
  by_cases h : r < W.length
  · simp only [h,↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this,(hz r).1 (hN ▸ h)]
  · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W,w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i,inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z,(inAvailM CELL_FULL av z ∨ (∃ a ∈ av,∃ b ∈ av,a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av,z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op,inputs⟩ := g
  obtain ⟨hop,hlen⟩ := hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r,NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r,r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs,hlen with
  | [],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
    · refine ⟨0,Or.inl (Or.inl rfl),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval],fun _ => by simp⟩
    · refine ⟨CELL_FULL,Or.inl (Or.inr (Or.inl rfl)),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr,GateOp.eval],hmk r⟩
  | [i],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨beh W i,Or.inl (hinv i),beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | [i,j],_ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1,Nat.and_comm,land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1,land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he,Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j,?_,beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0,Nat.zero_or]; exact hinv j
            · rw [hi1,Nat.or_comm,lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0,Nat.or_zero]; exact hinv i
              · rw [hj1,lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he,Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_,him,_,hjm,he,Finset.mem_filter.mpr ⟨by simp,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit,GateOp.eval],fun hr => by simp [hi i r hr,hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i,?_,beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i,hmem,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,hz0,hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor,hmk' r hr,beh_testBit,GateOp.eval],
          fun hr => by simp [Nat.testBit_xor,hmk r hr,hi i r hr]⟩
  | _ :: _ :: _ :: _,h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W,stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih,List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs,okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ),(∀ w ∈ W,w.length = L) → W.length = NM →
      (∀ i,inAvailM CELL_FULL av (beh W i)) → ∀ o,beh (stepAll gs W) o = TARGET_FULL →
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
    obtain ⟨z,hz,hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g),w.length = L + 1 := by
      intro w hw; obtain ⟨w0,hw0,rfl⟩ := List.mem_map.mp hw; simp [step,hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨a,ha,hz⟩
    · have hinv' : ∀ i,inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a,ha,b,hb,hab,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i,inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a,ha,z,hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL,w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INPUTS.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (8959695723 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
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
    · simpa only [swapGateWord,if_pos h] using h
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord,if_pos h] using h.symm
    · simp only [swapGateWord,if_neg h,Nat.testBit_xor,Nat.testBit_lor,
        Nat.testBit_two_pow_self,Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [],w => w
  | (i,j)::xs,w => swapGateWord i j (permGateWord xs w)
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
  simp only [permGateWord_bit,Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit,Nat.testBit_xor]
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
      refine Or.inr (Or.inl ⟨f a,Finset.mem_image_of_mem f ha,f b,Finset.mem_image_of_mem f hb,
        fun e => ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a,Finset.mem_image_of_mem f ha,f z,Finset.mem_filter.mpr
        ⟨?_,proper pr⟩,?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def StockBound (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [],_ => []
  | x :: xs,am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ),zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req,r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    StockBound M A K := by
  intro hb
  obtain ⟨zs,hle,S,hS,hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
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
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes,StockBound p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0,Nat.sub binit (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes,1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l,WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1,by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0,0)).1 = u &&& (lanes.getD idx (0,0)).1 := by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0,0)).1 = (lanes.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM,M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg : ∃ b < NM,M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩ := hpos
        obtain ⟨q,hq1,hq2,hq3⟩ := hneg
        have hmem : (p,q) ∈ pairs := by
          simp only [pairs,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal,← hm60,← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0,Nat.sub binit (sumC l),l⟩ (List.mem_map.mpr ⟨l,hl_root,rfl⟩)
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
    (hL : ∀ p ∈ lanes,StockBound p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0,Nat.sub binit (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    StockBound M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes,Bound p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0,Nat.sub binit (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    Bound M K :=
  prove_submatA (A := INPUTS) hchk hL hRoots
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ),y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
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
theorem dedupNat_nodup : ∀ (xs acc : List ℕ),acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat,if_pos hc]; exact ih acc h
    · rw [dedupNat,if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx),h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ,(L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons,ih,mkW_tt]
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
  rw [e,hy,h0,h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A,w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA,List.mem_map] at hw
  obtain ⟨y,hy,rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil,or_false,List.mem_filter,List.mem_map,Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩ := h
  exact ⟨x,hx,rfl,h0,h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS,h,Bool.true_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x,_,rfl,h0,h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq,land_eq,Nat.and_assoc,Nat.and_self]) h0 h1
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
        simp only [List.mem_filter,List.mem_map,Bool.and_eq_true,Bool.not_eq_true']
        exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x,hx,rfl,_,_⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes,StockBound p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0,Nat.sub binit (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    StockBound M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes,StockBound p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0,Nat.sub binit (sumC l),l⟩ : St))).all
      (fun (s : St) => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l,P x) :
    ∀ x ∈ a :: l,P x := ball_cons ha hl
end CircP
def countedFlat (M D : Nat) (req : List Nat) : Finset Nat :=
  (req.map (· &&& M)).toFinset.filter (fun w => isFlatOn D w = true)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem projectRoot {M D k q : Nat} {A req : List Nat}
    (hdom : D &&& M = D) (h0 : TARGET_FULL &&& D ≠ 0) (h1 : TARGET_FULL &&& D ≠ D)
    (hn : k ≤ q + (countedFlat M D req).card)
    (hd : StockBound D A q) : RootFree M A k req := by
  intro zs S hlen hS hreq hp
  have ht : (TARGET_FULL &&& M) &&& D = TARGET_FULL &&& D := by
    rw [Nat.and_assoc,Nat.and_comm M D,hdom]
  have ht0 : (TARGET_FULL &&& M) &&& D ≠ 0 := by simpa only [ht] using h0
  have ht1 : (TARGET_FULL &&& M) &&& D ≠ D := by simpa only [ht] using h1
  have hav : ∀ w ∈ S,inAvailM D (avMA D A) (w &&& D) := by
    intro w hw
    obtain ⟨hm,_,_⟩ := Finset.mem_filter.mp (hS hw)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    rw [Nat.and_assoc,Nat.and_comm M D,hdom]
    by_cases hzero : a &&& D = 0
    · exact Or.inl hzero
    by_cases hone : a &&& D = D
    · exact Or.inr (Or.inl hone)
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),hzero,hone⟩))
  obtain ⟨m,hm,hb⟩ := liveTrace_proj_submat hdom ht0 ht1 zs S (avMA D A) (livePor_to_trace hp) hav
  have hs : countedFlat M D req ⊆ S.filter (fun w => isFlatOn D w = true) := by
    intro w hw
    obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_filter.mpr ⟨hreq a ha,hf⟩
  have hcard := Finset.card_le_card hs
  rw [ht] at hb
  exact hd (build_mono hb (by omega))
structure SearchData where
  dom : ℕ
  target : ℕ
  other : ℕ
  pairs : ℕ
  guard : ℕ
  start : ℕ
  budget : ℕ
  lanes : List (ℕ × ℕ)
  inputs : List ℕ
def searchDataSound (d : SearchData) : Bool :=
  checkNodeS d.dom d.target d.other d.pairs d.guard d.start d.budget d.lanes
def checkSearch (d : SearchData) (root : Bool) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  let roots := if root then input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)
    else input.sublists.filter good
  let starts := roots.map (fun l => (⟨0,d.start - sumC l,l⟩ : St))
  starts.all (fun (s : St) => !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert {d : SearchData}
    (hs : ∀ l ∈ d.lanes,StockBound l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && checkSearch d false) = true) :
    StockBound d.dom d.inputs d.budget := by
  have h := Bool.and_eq_true_iff.mp ok
  exact prove_submatAS h.1 hs h.2
def searchStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let good := okRoot d.pairs d.guard d.start d.budget
  (input.sublists.filter (fun l => reqIn d.dom d.inputs l && good l)).map
    (fun l => (⟨0,d.start - sumC l,l⟩ : St))
def singleStarts (d : SearchData) : List St :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  if okRoot d.pairs d.guard d.start d.budget input then
    [⟨0,d.start - sumC input,input⟩]
  else []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem starts_single_subset (d : SearchData) : searchStarts d ⊆ singleStarts d := by
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  intro s hs
  change s ∈ ((input.sublists.filter (fun l => reqIn d.dom d.inputs l &&
    okRoot d.pairs d.guard d.start d.budget l)).map
    (fun l => (⟨0,d.start - sumC l,l⟩ : St))) at hs
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hl,hgood⟩ := List.mem_filter.mp hl
  obtain ⟨hreq,hok⟩ := Bool.and_eq_true_iff.mp hgood
  have sub : l.Sublist input := List.mem_sublists.mp hl
  have hn : (input.map W.tt).Nodup := by
    dsimp only [input]
    rw [mkInpwA_tt]
    exact dedupNat_nodup _ _ List.nodup_nil
  have covered : input.map W.tt ⊆ l.map W.tt := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl,_,_⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hreq x hx)
  have same : l = input := sub.eq_of_length_le (by
    simpa only [List.length_map] using hn.length_le_of_subset covered)
  subst l
  change _ ∈ (if okRoot d.pairs d.guard d.start d.budget input then [_] else [])
  simp [hok] <;> exact ⟨rfl,rfl⟩
def singleCheck (d : SearchData) : Bool :=
  (singleStarts d).all (fun (s : St) =>
    !noptF d.dom d.target d.other d.pairs d.guard d.budget s.ls s.pz s.ws)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleRoot {d : SearchData}
    (hs : ∀ l ∈ d.lanes,StockBound l.1 d.inputs (l.2 - 1))
    (hc : searchDataSound d = true) (h : singleCheck d = true) :
    RootFree d.dom d.inputs d.budget d.inputs := by
  apply prove_rootFreeS hc hs
  change (searchStarts d).all _ = true
  exact List.all_eq_true.mpr (fun s hs => List.all_eq_true.mp h s (starts_single_subset d hs))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem singleCompact {d : SearchData}
    (hs : ∀ l ∈ d.lanes,StockBound l.1 d.inputs (l.2 - 1))
    (ok : (searchDataSound d && singleCheck d) = true) :
    RootFree d.dom d.inputs d.budget d.inputs :=
  singleRoot hs (Bool.and_eq_true_iff.mp ok).1 (Bool.and_eq_true_iff.mp ok).2
theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes,StockBound p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ,zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.ble_eq,land_eq,xor_eq,
    decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK13⟩,hL_chk⟩,
    hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs,M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes,p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq,Nat.and_assoc,Nat.and_comm M p.1,hp_sub]
    refine ⟨hp_sub,?_,?_,hp1,?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes,1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2,hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l,WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w,hw_in,hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd,List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1,by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1,fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0,0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega,0,avMA (lanes.getD idx (0,0)).1 A,Finset.Subset.refl _,?_,by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u,hu_in,hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0,0)).1 = u &&& (lanes.getD idx (0,0)).1 := by
      rw [← hu_eq,Nat.and_assoc,Nat.and_comm M _,hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0,0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0,0)).1 = (lanes.getD idx (0,0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl,ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM,M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        have hneg : ∃ b < NM,M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb,hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq,Nat.testBit_land,hm0,Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land,testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq,Nat.testBit_land,hMb,Bool.and_false]
        obtain ⟨p,hp1,hp2,hp3⟩ := hpos
        obtain ⟨q,hq1,hq2,hq3⟩ := hneg
        have hmem : (p,q) ∈ pairs := by
          simp only [pairs,mkPairs,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
            Bool.and_eq_true,Bool.not_eq_true']
          exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne,Bool.not_false,Bool.true_and,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,land_eq]
    refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn,List.all_eq_true,land_eq,List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub,by simp [hreq_l,hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'
theorem carry {M k : Nat} {A B : List Nat}
    (h : (A.map (fun x => x &&& M)).all (fun x => (B.map (fun y => y &&& M)).contains x) = true)
    (hb : StockBound M B k) : StockBound M A k := by
  intro h0
  apply hb
  apply build_subset h0
  intro x hx
  simp only [avMA,Finset.mem_filter,List.mem_toFinset] at hx ⊢
  exact ⟨List.contains_iff_mem.mp (List.all_eq_true.mp h x hx.1),hx.2⟩
def goodStock (M : Nat) (A : List Nat) : Bool :=
  A.all (fun x => (x &&& M == x) && (x != 0) && (x != M))
def stockCover (d : SearchData) (R : List (List Nat)) : Bool :=
  let input := mkInpwA d.dom d.target d.lanes d.inputs
  let ok := input.sublists.filter (fun s => reqIn d.dom [] s && okRoot d.pairs d.guard d.start d.budget s)
  ok.all (fun s => R.contains (s.map W.tt)) && R.all (goodStock d.dom)
theorem closeStocks {d : SearchData} {R : List (List Nat)}
    (ht : d.target = TARGET_FULL &&& d.dom)
    (hs : searchDataSound d = true)
    (hc : stockCover d R = true)
    (hL : ∀ x ∈ d.lanes,StockBound x.1 d.inputs (x.2-1))
    (ha : ∀ a ∈ R,RootFree d.dom a d.budget a) : StockBound d.dom d.inputs d.budget := by
  apply subRefuteFrom_of_rootFree
  apply coverByRoots (checkNodeA_mk hs) hL
  intro l hl zs hk hp
  have checks := Bool.and_eq_true_iff.mp hc
  let a := l.map W.tt
  have hmem : a ∈ R := List.contains_iff_mem.mp (List.all_eq_true.mp checks.1 l hl)
  have proper {x : Nat} (hx : x ∈ a) : x &&& d.dom = x ∧ x ≠ 0 ∧ x ≠ d.dom := by
    have g := List.all_eq_true.mp (List.all_eq_true.mp checks.2 a hmem) x hx
    simpa [Bool.and_eq_true,and_assoc] using g
  apply ha a hmem zs a.toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hh := proper hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hh.1⟩),hh.2⟩
  · intro x hx
    rw [(proper hx).1]
    exact List.mem_toFinset.mpr hx
  · rw [← ht]
    exact hp
theorem oneCert {d: SearchData} {state: St}
    (hL: ∀ v ∈ d.lanes,StockBound v.1 d.inputs (v.2 - 1))
    (hc: searchDataSound d = true) (he: singleStarts d = [state])
    (hs: (!noptF d.dom d.target d.other d.pairs d.guard d.budget state.ls state.pz state.ws) = true) :
    RootFree d.dom d.inputs d.budget d.inputs:= by
  apply singleRoot hL hc
  unfold singleCheck
  rw [he]
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using hs
def mkD (M k: Nat) (L: List (Nat × Nat)) (A: List Nat): SearchData:=
  let t:= TARGET_FULL &&& M
  ⟨M,t,M ^^^ t,2^(mkPairs M t (List.range NM)).length-1,packedGuard L.length,packedBInit k L,k,L,A⟩
def transfers (L: List (Nat × Nat)) (A: List Nat): Bool:= L.all fun t =>
  (A.map (fun x => x &&& t.1)).all (fun x => (INPUTS.map (fun y => y &&& t.1)).contains x)
theorem liftL {L: List (Nat × Nat)} {A: List Nat}
    (orig: ∀ t ∈ L,StockBound t.1 INPUTS (t.2-1)) (ok: transfers L A = true) :
    ∀ t ∈ L,StockBound t.1 A (t.2-1):= by
  intro t ht
  exact carry (List.all_eq_true.mp ok t ht) (orig t ht)
theorem permSubRefuteBy (xs: List (ℕ × ℕ)) {src dst k: ℕ}
    (maskOK: permGateWord xs dst = src)
    (goalOK: permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK: (avM dst).image (permGateWord xs) = avM src)
    (lower: Bound src k): Bound dst k:= by
  intro witness
  have transferred:= permGateWord_build xs _ _ _ _ witness
  rw [maskOK,goalOK,inputsOK] at transferred
  exact lower transferred
theorem moveLB (xs: List (ℕ × ℕ)) {src dst k: ℕ}
    (lower: Bound src k)
    (check: permGateWord xs dst = src ∧ permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src ∧ (avM dst).image (permGateWord xs) = avM src): Bound dst k:=
  permSubRefuteBy xs check.1 check.2.1 check.2.2 lower
theorem Yz {M K : Nat} {A : List Nat} (L : List (Nat × Nat))
    (hs : ∀ l ∈ L, StockBound l.1 A (l.2-1))
    (ok : (searchDataSound (mkD M K L A) && checkSearch (mkD M K L A) false) = true) :
    StockBound M A K := cert (d := mkD M K L A) hs ok
theorem Yb {M K : Nat} {A : List Nat}
    (ok : (searchDataSound (mkD M K [] A) && checkSearch (mkD M K [] A) false) = true) :
    StockBound M A K := Yz [] bn ok
abbrev YN0:Nat:=16110121935
abbrev YN1:Nat:=1040445374
abbrev YN2:Nat:=68719476735
abbrev YN3:Nat:=8590463819
abbrev YN4:Nat:=7519658116
abbrev YN5:Nat:=0x7ffffffffffffffffffffffff
abbrev YN6:Nat:=16106127360
abbrev YN7:Nat:=1074008129
abbrev YN8:Nat:=2148016258
abbrev YN9:Nat:=4296032516
abbrev YN10:Nat:=8592065032
abbrev YN11:Nat:=1040187392
abbrev YN12:Nat:=134251016
abbrev YN13:Nat:=268502032
abbrev YN14:Nat:=537004064
abbrev YN15:Nat:=33562754
abbrev YN16:Nat:=67125508
abbrev YN17:Nat:=0xfffffffffffffffffffffffff
abbrev YN18:Nat:=11814088715
abbrev YN19:Nat:=369232682
abbrev YN20:Nat:=671212692
abbrev YN21:Nat:=3932160
abbrev YN22:Nat:=11814088704
abbrev YN23:Nat:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev YN24:Nat:=0x3e03efbe
abbrev YN25:Nat:=0x1000000040040000001000040000000001000
abbrev YN26:Nat:=0x1040000000000000001041001001000000000040000000000
abbrev YN27:Nat:=0x1000041000040000040000000000000000000000040000000
abbrev YN28:Nat:=0x1041040041001041000000000000000000000000000000001
abbrev YN29:Nat:=0x1000000040000000000000000000000000000000000000000
abbrev YN30:Nat:=0x1000000001040000001001000001040001000000000040000
abbrev YN31:Nat:=0x40000000001040000040001000000000040
abbrev YN32:Nat:=0x41040000000000001040001000001001000001040000000000000001000000000000041
abbrev YN33:Nat:=11814044352
abbrev YN34:Nat:=16110120975
abbrev YN35:Nat:=253952
abbrev YN36:Nat:=11814089408
abbrev YN37:Nat:=16106188815
abbrev YN38:Nat:=0x3c03cf3cf
abbrev YN39:Nat:=234939278
abbrev YN40:Nat:=234881934
abbrev YN41:Nat:=9663713289
abbrev YN42:Nat:=16110060495
abbrev YN43:Nat:=16110059535
abbrev YN44:Nat:=10740039690
abbrev YN45:Nat:=1864128
abbrev YN46:Nat:=16106189775
abbrev YN47:Nat:=15036056448
abbrev YN48:Nat:=402653208
abbrev YN49:Nat:=2929344
abbrev YN50:Nat:=3993615
abbrev YN51:Nat:=0x1001000000000001040040040041040000001000000000
abbrev YN52:Nat:=3994575
abbrev YN53:Nat:=59759781012
abbrev YN54:Nat:=771943342
abbrev YN55:Nat:=637692326
abbrev YN56:Nat:=637689894
abbrev YN57:Nat:=738377772
abbrev YN58:Nat:=939753528
abbrev YN59:Nat:=704817792
abbrev YN60:Nat:=604127232
abbrev YN61:Nat:=402654720
abbrev YN62:Nat:=0x1008848044240221201109008848044240221201109008848044240221201109008848044240221
abbrev YN63:Nat:=0x10088480443bfdde201109008848044240221201109008877fbbc40221201109008848044240221
abbrev YN64:Nat:=0x7ffffc0000000000000000000000000000000000007ffffc0000000000000007ffffc0000000000
abbrev YN65:Nat:=0x7eeefc0000000000000000000000000000000000007eeefc0000000000000007eeefc0000000000
abbrev YN66:Nat:=0x7eeefc0888004440022200111000888004440022207eeefc0888004440022207eeefc0888004440
abbrev YN67:Nat:=0x202229011148088a40445202229011148088a40445202229011148088a40445202229011148088a
abbrev YN68:Nat:=0x20222afeeea8088a40445202229011148088a40445202229011148088a40445202229011148088a
abbrev YN69:Nat:=0x7ffffc0000000000000000000000000000000000000000000000000000000000000000000000000
abbrev YN70:Nat:=0x7c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000
abbrev YN71:Nat:=0x1001001000000041000000001000000000040000041000041040000000040001040040001000000
abbrev YN72:Nat:=0x1040000001041000040000000041001001000041040040000000001041000000001000040000000
abbrev YN73:Nat:=0x1041041000001041040001041001040040040040041001000000040000040040000001041001000
abbrev YN74:Nat:=0x1040040040000041041041000041041001000041040000041041040041041000041000000041000
abbrev YN75:Nat:=0x1001001000001001001040041000000040000040040001001040040040000000001001000000000
abbrev YN76:Nat:=0x1001040041001001041000041041040001041000000041041001000001040000040040001000000
abbrev YN77:Nat:=0x1040000000041040040040000041000040040041041000040000040001040000041000000040000
abbrev YN78:Nat:=0x16020b2a
abbrev YN79:Nat:=0x2801e494
abbrev YN80:Nat:=0x380001c0000e000070000380001c0000e000070000380001c0000e000070000380001c0000e000
abbrev YN81:Nat:=0x38003e3ffff1ffff8fff8380001c0000e000070000380001c0000e000070000380001c0000e000
abbrev YN82:Nat:=0x8005040028200141000a08005040028200141000a08005040028200141000a0800504002820014
abbrev YN83:Nat:=0x800504002820014efff5f7ffac40028200141000a08005040028200141000a080053bffd620014
abbrev YN84:Nat:=0x111000888004440022200111000888004440022200111000888004440022200111000888004440
abbrev YN85:Nat:=0x3fffc0000000000000000000000000000000000000000000000000000000000000000000000000
abbrev YN86:Nat:=0x3ffffe0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000
abbrev YN87:Nat:=8959695723
abbrev YN88:Nat:=0x7c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f0000f80007c0003e0001f00
abbrev YN89:Nat:=0x7c0003e0001f0000f807f83fc03e0001f0000f80007c0003e0001f0000f80007c0003e0001f00
abbrev YN90:Nat:=0x40041041040040040001001040040000000040001001040040000000001041000000000000041
abbrev YN91:Nat:=0x3c0001e0000f0000780003c0001e0000f0000780003c0001e0000f0000780003c0001e0000f0
abbrev YN92:Nat:=0x3c0001e0000f0000780003c3ffe1ffff0f000780003c0001e0000f0000780003c0001e0000f0
abbrev YN93:Nat:=16110121920
abbrev YN94:Nat:=13958696960
abbrev YN95:Nat:=16110120960
abbrev YN96:Nat:=0x30000180000c00006000030000180000c00006000030000180000c00006000030000180000c
abbrev YN97:Nat:=0x30000180000c00006000030000180000cffff9ffffcffffe7ffff300006000030000180000c
abbrev YN98:Nat:=0xc00006000030000180000c00006000030000180000c00006000030000180000c0000600003
abbrev YN99:Nat:=0xc00006000030000180000c00006000030000180000c0000600003ffffe7ffff3ffff9ffffc
abbrev YN100:Nat:=0x3fffffffffffffff8000000000000000000000000000000000000000000000000000000000
abbrev YN101:Nat:=0x3e3ffff1ffff8fff8000000000000000000000000000000000000000000000000000000000
abbrev YN102:Nat:=0x3ffffe00000000000000000000000000000000000000000000000000000000000000000000
abbrev YN103:Nat:=0x2feeea00000000000000000000000000000000000000000000000000000000000000000000
abbrev YN104:Nat:=0x1040001041040000001041000001000000
abbrev YN105:Nat:=637692288
abbrev YN106:Nat:=0x1fffff00000000000000000000000000000003ffffe00000000000000000000000000
abbrev YN107:Nat:=0x1bfdde000000000000000000000000000000037fbbc00000000000000000000000000
abbrev YN108:Nat:=7518028231
abbrev YN109:Nat:=2181570690
abbrev YN110:Nat:=4363141380
abbrev YN111:Nat:=8726282760
abbrev YN112:Nat:=9663713280
abbrev YN113:Nat:=0x40000040
abbrev YN114:Nat:=17452565520
abbrev YN115:Nat:=67645734912
abbrev YN116:Nat:=15036056462
abbrev YN117:Nat:=11814044363
abbrev YN118:Nat:=0x3c000f3cf
abbrev YN119:Nat:=10740039680
abbrev YN120:Nat:=15036055552
abbrev YN121:Nat:=0x20008134b
abbrev YN122:Nat:=0x1c034e084
abbrev YN123:Nat:=0xfffffffff
abbrev YN124:Nat:=0xffffffffffc000000000000000000000000000000000000000003ffffe00000
abbrev YN125:Nat:=0xefff5f7ffac000000000000000000000000000000000000000003bffd600000
abbrev YN126:Nat:=184595136
abbrev YN127:Nat:=939757056
abbrev YN128:Nat:=637536678
abbrev YN129:Nat:=603979812
abbrev YN130:Nat:=570564608
abbrev YN131:Nat:=1056964608
abbrev YN132:Nat:=0x7ffffc0000000000000000000000000000000000000000000000000000
abbrev YN133:Nat:=0x7f83fc0000000000000000000000000000000000000000000000000000
abbrev YN134:Nat:=0x820820820820820820820820820820820820820820820820820820
abbrev YN135:Nat:=11814089419
abbrev YN136:Nat:=11811205835
abbrev YN137:Nat:=0x41001000041000040000040000000000000000000000040000000
abbrev YN138:Nat:=0x40001001001000000000001040040040041040000001000000000
abbrev YN139:Nat:=0x40000000000000001000000040040000001000040000000001000
abbrev YN140:Nat:=0x41000000000001040000001001000001040001000000000040000
abbrev YN141:Nat:=0x3ffffffffff000000000000000000000000000000000000000000
abbrev YN142:Nat:=0x3ffe1ffff0f000000000000000000000000000000000000000000
abbrev YN143:Nat:=0x1040041040041001041000000000000000000000000000000001
abbrev YN144:Nat:=0x1000000000040000000000000000000000000000000000000000
abbrev YN145:Nat:=0x40040000000000000001041001001000000000040000000000
abbrev YN146:Nat:=0x901202404809012024048090
abbrev YN147:Nat:=0x269249249249249249249249249238e38e38e38a28a28a28a1
abbrev YN148:Nat:=0x20820820820820820820820820820820820820820820820820
abbrev YN149:Nat:=0xffe0000000000000000000
abbrev YN150:Nat:=0x40001000000000001040000001001000000001000000
abbrev YN151:Nat:=0x40000040041041000001040000041000000000000000
abbrev YN152:Nat:=0x40000040000040000000000000000000000000000000
abbrev YN153:Nat:=0x40001041000000000000000041000040000000001001
abbrev YN154:Nat:=0x1000040000000000000000000040040040040000001
abbrev YN155:Nat:=0x1ffc0000000000000000
abbrev YN156:Nat:=0xfffffffffffffffffffff000000000000000000000
abbrev YN157:Nat:=0xffff9ffffcffffe7ffff3000000000000000000000
abbrev YN158:Nat:=0x41001000000040001000000000041040001000040
abbrev YN159:Nat:=0x41040000000000001000000000000000000040041
abbrev YN160:Nat:=0x41000001001001000000001040000001000000000
abbrev YN161:Nat:=0x1000001000000000001000000001040000040000
abbrev YN162:Nat:=0x1040000000041000000000001040000001000001
abbrev YN163:Nat:=0x1000000001000000041000000000001000000000
abbrev YN164:Nat:=0x1000000001040001040041000000000001040000
abbrev YN165:Nat:=0x1041001001040041041001001040040041000000
abbrev YN166:Nat:=0x1001001001040001001001001000041001000000
abbrev YN167:Nat:=0x41001000000040040040001001000000041000
abbrev YN168:Nat:=0x40000000000000000000000001000000000000
abbrev YN169:Nat:=0x40040001000040001000001000040040041001
abbrev YN170:Nat:=0x40041001040040001000000001000040040041
abbrev YN171:Nat:=0x1040000041040000000000040040000000000
abbrev YN172:Nat:=0x1040040041000040001040001000040040001
abbrev YN173:Nat:=0x1040040041040000000040041001041040001
abbrev YN174:Nat:=0x40000001000000000000000001040041041
abbrev YN175:Nat:=0x41000000000001000040001001000000040
abbrev qhp: SearchData:= mkD YN2 13 [(49404373934,11),(YN0,11),(YN1,11),(937393600,10),(64340865083,10),(33806092255,11),(66521915200,10),(29451202587,10),(903089525,8),(869216256,7),(50478379055,9),(51254590447,11),(801045440,10),(855846963,7),(869010624,7),(477103900,7),(32723437440,9),(889412928,7),(460175067,10),(766955565,7),(971477049,7),(9318435,5),(44023585344,5),(29451093723,10),(42530402343,8),(889192501,5),(6030807,7),(620759397,5),(63366479611,10),(55616679987,8),(443025024,6),(57797729600,8),(7866270,7),(YN126,6),(855641331,7),(9177315,5),(44023582761,5),(27263080025,8),(788724719,10),(903306560,8),(971480640,7),(587204835,5),(419532825,6),(654471207,7),(53435436145,5),(YN108,7),(YN33,6),(YN49,6)] INPUTS
abbrev qab: List Nat:= [63,4032,258048,16515072,YN131,YN109,YN110,YN111,YN114]
abbrev qad: List Nat:= [63,4032,258048,16515072,YN115,YN109,YN110,YN111,YN114]
abbrev qaf: List Nat:= [63,4032,258048,YN131,YN115,YN109,YN110,YN111,YN114]
abbrev qah: List Nat:= [63,4032,16515072,YN131,YN115,YN109,YN110,YN111,YN114]
abbrev qaj: List Nat:= [63,258048,16515072,YN131,YN115,YN109,YN110,YN111,YN114]
abbrev qal: List Nat:= [4032,258048,16515072,YN131,YN115,YN109,YN110,YN111,YN114]
abbrev qan: List Nat:= [63,4032,258048,16515072,YN131,YN115,YN109,YN110,YN111,YN114]
abbrev qap: List Nat:= [63,4032,258048,YN131,YN115,1090785345,YN109,YN110,YN111,34905131040]
abbrev mw560R: List (List Nat):= [qab,qad,qaf,qah,qaj,qal,qan,qap]
def xs97: List (ℕ × ℕ):= [(30,35),(30,34),(24,29),(24,28),(18,23),(18,22),(12,17),(12,16),(6,11),(6,10),(0,5),(0,4)]
abbrev qho: SearchData:= mkD YN0 10 [(YN46,9),(7518056903,8),(15036113806,8),(YN135,8),(YN52,8),(YN34,8),(YN42,8),(YN93,8),(1864135,7),(3728270,7),(2929355,7),(YN108,7),(YN116,7),(YN117,7),(YN36,7),(1835463,6),(YN45,6),(3670926,6),(YN49,6),(YN47,6),(YN33,6),(YN50,6),(62415,6),(7516221895,6),(15032443790,6),(YN18,6),(YN136,6),(13958697805,6),(YN43,6),(YN37,6),(16106128335,6),(16106189760,6)] INPUTS
abbrev qbv: List Nat:= [15,960,61440,YN21,YN7,YN8,YN9]
abbrev qbx: List Nat:= [15,960,61440,YN6,YN7,YN8,YN9]
abbrev qbz: List Nat:= [15,960,YN21,YN6,YN7,YN8,YN9]
abbrev qbB: List Nat:= [15,61440,YN21,YN6,YN7,YN8,YN9]
abbrev qbC: List Nat:= [960,61440,YN21,YN6,YN7,YN8,YN9]
abbrev qbD: List Nat:= [15,960,61440,YN21,YN6,YN7,YN8,YN9]
abbrev qbF: List Nat:= [15,960,61440,YN21,YN7,YN8,YN10]
abbrev qbH: List Nat:= [15,960,61440,YN6,YN7,YN8,YN10]
abbrev qbJ: List Nat:= [15,960,YN21,YN6,YN7,YN8,YN10]
abbrev qbL: List Nat:= [15,61440,YN21,YN6,YN7,YN8,YN10]
abbrev qbM: List Nat:= [960,61440,YN21,YN6,YN7,YN8,YN10]
abbrev qbO: List Nat:= [15,960,61440,YN21,YN6,YN7,YN8,YN10]
abbrev qbQ: List Nat:= [15,960,61440,YN21,YN7,YN9,YN10]
abbrev qbS: List Nat:= [15,960,61440,YN6,YN7,YN9,YN10]
abbrev qbT: List Nat:= [15,960,YN21,YN6,YN7,YN9,YN10]
abbrev qbV: List Nat:= [15,61440,YN21,YN6,YN7,YN9,YN10]
abbrev qbW: List Nat:= [960,61440,YN21,YN6,YN7,YN9,YN10]
abbrev qbX: List Nat:= [15,960,61440,YN21,YN6,YN7,YN9,YN10]
abbrev qbY: List Nat:= [15,960,61440,YN21,YN8,YN9,YN10]
abbrev qc0: List Nat:= [15,960,61440,YN6,YN8,YN9,YN10]
abbrev qc2: List Nat:= [15,960,YN21,YN6,YN8,YN9,YN10]
abbrev qc4: List Nat:= [15,61440,YN21,YN6,YN8,YN9,YN10]
abbrev qc5: List Nat:= [960,61440,YN21,YN6,YN8,YN9,YN10]
abbrev qc6: List Nat:= [15,960,61440,YN21,YN6,YN8,YN9,YN10]
abbrev qc8: List Nat:= [15,960,61440,YN21,YN7,YN8,YN9,YN10]
abbrev qca: List Nat:= [15,960,61440,YN6,YN7,YN8,YN9,YN10]
abbrev qcb: List Nat:= [15,960,YN21,YN6,YN7,YN8,YN9,YN10]
abbrev qcd: List Nat:= [15,61440,YN21,YN6,YN7,YN8,YN9,YN10]
abbrev qcf: List Nat:= [960,61440,YN21,YN6,YN7,YN8,YN9,YN10]
abbrev qch: List Nat:= [15,960,61440,YN21,YN6,YN7,YN8,YN9,YN10]
abbrev mw542R: List (List Nat):= [qbv,qbx,qbz,qbB,qbC,qbD,qbF,qbH,qbJ,qbL,qbM,qbO,qbQ,qbS,qbT,qbV,qbW,qbX,qbY,qc0,qc2,qc4,qc5,qc6,qc8,qca,qcb,qcd,qcf,qch]
abbrev b3: Nat:= 0xffffffffffffffff
def ln493: List (ℕ × ℕ):= [(62415,6),(7516221895,6),(15032443790,6),(YN136,6)]
def pW0:W:=⟨15,0xffffff,0x101010101010101,0xfefefe,0x101010101fefefe,0,0,0⟩
def pW1:W:=⟨960,0xffffff000000,0x202020202020202,0xfdfdfd000000,0x202fdfdfd020202,0,0,0⟩
def pW2:W:=⟨0xf000,0xff000000000000,0x1c1c1c1c1c1c1c1c,0xe3000000000000,0x1ce31c1c1c1c1c1c,0,0,0⟩
def pW3:W:=⟨0x3c0000000,0xff00000000000000,0xe0e0e0e0e0e0e0e0,0x1f00000000000000,0x1fe0e0e0e0e0e0e0,1,0,1⟩
def pW4:W:=⟨0x40001041,0xff0000ff0000ff,0x2020202020202020,0xdf0000df0000df,0x20df2020df2020df,4096,0,4096⟩
def pW5:W:=⟨0x80002082,0xff00,0x4646464646464646,0xb900,0x464646464646b946,0,0,0⟩
def pW6:W:=⟨0x100004104,0xff00000000,0x8989898989898989,0x7600000000,0x8989897689898989,0x40000,0,0x40000⟩
def pW7:W:=⟨0x200008208,0xff00ff0000ff0000,0x1010101010101010,0xef00ef0000ef0000,0xef10ef1010ef1010,64,0,64⟩
def qhu: List W:= [pW0,pW1,pW2,pW3,pW4,pW5,pW6,pW7]
set_option maxRecDepth 100000 in
lemma qh5: checkNode YN118 0x20000134b 0x1c000e084 b3 0x820820 0x8a28a2 8 ln493 qhu = true:= by decide +kernel
abbrev qfN: SearchData:= mkD 62415 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb195: Bound 62415 5:= cert (d:= qfN) (bn) (by decide +kernel)
abbrev qfR: SearchData:= mkD YN50 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb200: Bound YN50 5:= cert (d:= qfR) (bn) (by decide +kernel)
lemma lb302: Bound 0x1c00071c7 5:=
  moveLB [(23,26),(23,34),(20,32),(20,35),(20,29),(20,28),(20,22),(8,33),(8,17),(8,25),(8,10),(8,21),(8,14),(8,31),(8,11),(8,27),(8,16),(8,19),(7,9),(7,15),(7,13),(2,30),(2,5),(2,24),(2,4),(2,18),(1,6),(1,3),(1,12)] lb200 (by decide +kernel)
lemma lb318: Bound 0x38000e38e 5:=
  moveLB [(2,15),(2,31),(2,11),(2,24),(2,4),(2,21),(2,32),(2,17),(2,25),(2,10),(2,18),(1,9),(1,30),(1,5),(1,27),(1,34),(1,23),(1,26),(1,16),(1,19),(1,8),(1,12),(0,3),(0,33),(0,35),(0,29),(0,28),(0,22),(0,20),(0,14),(0,13),(0,7),(0,6)] lb200 (by decide +kernel)
def xs78: List (ℕ × ℕ):= [(23,26),(23,34),(20,32),(20,35),(20,29),(20,28),(20,22),(14,31),(14,17),(14,25),(14,16),(14,19),(8,33),(8,11),(8,27),(8,10),(8,21),(7,15),(3,6),(2,30),(2,5),(2,24),(2,4),(2,18),(1,12)]
lemma lb306: Bound 0x2c000b2cb 5:=
  moveLB xs78 lb195 (by decide +kernel)
abbrev rs493: List St:= (qhu.sublists.filter (okRoot b3 0x820820 0x8a28a2 8)).map (fun l => ⟨0,Nat.sub 0x8a28a2 (sumC l),l⟩)
abbrev qhg (k: ℕ) (s: St): Bool:= !noptF YN118 0x20000134b 0x1c000e084 b3 0x820820 k s.ls s.pz s.ws
def qeM: St:= ⟨0,0x8618a2,[pW0,pW1,pW2,pW4,pW5,pW6]⟩
def qeN: St:= ⟨0,0x8618a1,[pW0,pW1,pW3,pW4,pW5,pW6]⟩
def qeO: St:= ⟨0,0x8618a1,[pW0,pW2,pW3,pW4,pW5,pW6]⟩
def qeP: St:= ⟨0,0x8618a1,[pW1,pW2,pW3,pW4,pW5,pW6]⟩
def qeQ: St:= ⟨0,0x8618a1,[pW0,pW1,pW2,pW3,pW4,pW5,pW6]⟩
def qeR: St:= ⟨0,0x8a1862,[pW0,pW1,pW2,pW4,pW5,pW7]⟩
def qeS: St:= ⟨0,0x8a1861,[pW0,pW1,pW3,pW4,pW5,pW7]⟩
def qeT: St:= ⟨0,0x8a1861,[pW0,pW2,pW3,pW4,pW5,pW7]⟩
def qeU: St:= ⟨0,0x8a1861,[pW1,pW2,pW3,pW4,pW5,pW7]⟩
def qeV: St:= ⟨0,0x8a1861,[pW0,pW1,pW2,pW3,pW4,pW5,pW7]⟩
def qeW: St:= ⟨0,0x861862,[pW0,pW1,pW2,pW4,pW6,pW7]⟩
abbrev pv30:Nat:=0x861861
def qeX: St:= ⟨0,pv30,[pW0,pW1,pW3,pW4,pW6,pW7]⟩
def qeY: St:= ⟨0,pv30,[pW0,pW2,pW3,pW4,pW6,pW7]⟩
def qeZ: St:= ⟨0,pv30,[pW1,pW2,pW3,pW4,pW6,pW7]⟩
def qf0: St:= ⟨0,pv30,[pW0,pW1,pW2,pW3,pW4,pW6,pW7]⟩
def qf1: St:= ⟨0,0x862862,[pW0,pW1,pW2,pW5,pW6,pW7]⟩
def qf2: St:= ⟨0,0x862861,[pW0,pW1,pW3,pW5,pW6,pW7]⟩
def qf3: St:= ⟨0,0x862861,[pW0,pW2,pW3,pW5,pW6,pW7]⟩
def qf4: St:= ⟨0,0x862861,[pW1,pW2,pW3,pW5,pW6,pW7]⟩
def qf5: St:= ⟨0,0x862861,[pW0,pW1,pW2,pW3,pW5,pW6,pW7]⟩
def qf6: St:= ⟨0,0x861862,[pW0,pW1,pW2,pW4,pW5,pW6,pW7]⟩
def qf7: St:= ⟨0,pv30,[pW0,pW1,pW3,pW4,pW5,pW6,pW7]⟩
def qf8: St:= ⟨0,pv30,[pW0,pW2,pW3,pW4,pW5,pW6,pW7]⟩
def qf9: St:= ⟨0,pv30,[pW1,pW2,pW3,pW4,pW5,pW6,pW7]⟩
def qfa: St:= ⟨0,pv30,[pW0,pW1,pW2,pW3,pW4,pW5,pW6,pW7]⟩
set_option maxRecDepth 100000 in
lemma rt493: rs493 = [qeM,qeN,qeO,qeP,qeQ,qeR,qeS,qeT,qeU,qeV,qeW,qeX,qeY,qeZ,qf0,qf1,qf2,qf3,qf4,qf5,qf6,qf7,qf8,qf9,qfa]:= rfl
set_option maxRecDepth 100000 in
lemma qdP: qhg 8 qeM = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdQ: qhg 8 qeN = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdR: qhg 8 qeO = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdS: qhg 8 qeP = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdT: qhg 8 qeQ = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdU: qhg 8 qeR = true:= by decide +kernel
theorem foldK (cell target ngoal m60 guard k: Nat) (s: St)
    (a: (!isGoalW target s.ws) = true)
    (h: (kidsL cell m60 guard (k + 2) s).all
      (fun z => !noptF cell target ngoal m60 guard (k + 2) z.ls z.pz z.ws) = true) :
    (!noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true:= by
  have hr:= splitStep cell target ngoal m60 guard k [s]
    (by simpa only [List.all_cons,List.all_nil,Bool.and_true] using a)
    (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using h)
  simpa only [List.all_cons,List.all_nil,Bool.and_true] using hr
abbrev h0:= kidsL YN118 b3 0x820820 7 qeS
set_option maxRecDepth 100000 in
lemma h0p0: (h0.take 21).all (qhg 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h0p1: (h0.drop 21).all (qhg 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdV: qhg 8 qeS = true:= foldK YN118 0x20000134b 0x1c000e084 b3 0x820820 5 qeS (by decide +kernel) (af h0 (qhg 7) 21 h0p0 (h0p1))
set_option maxRecDepth 100000 in
lemma qdW: qhg 8 qeT = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdX: qhg 8 qeU = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdY: qhg 8 qeV = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qdZ: qhg 8 qeW = true:= by decide +kernel
abbrev h1:= kidsL YN118 b3 0x820820 7 qeX
set_option maxRecDepth 100000 in
lemma h1p0: (h1.take 21).all (qhg 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h1p1: (h1.drop 21).all (qhg 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe0: qhg 8 qeX = true:= foldK YN118 0x20000134b 0x1c000e084 b3 0x820820 5 qeX (by decide +kernel) (af h1 (qhg 7) 21 h1p0 (h1p1))
set_option maxRecDepth 100000 in
lemma qe1: qhg 8 qeY = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe2: qhg 8 qeZ = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe3: qhg 8 qf0 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe4: qhg 8 qf1 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe5: qhg 8 qf2 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe6: qhg 8 qf3 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe7: qhg 8 qf4 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe8: qhg 8 qf5 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qe9: qhg 8 qf6 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qea: qhg 8 qf7 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeb: qhg 8 qf8 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qec: qhg 8 qf9 = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qed: qhg 8 qfa = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qhq: rs493.all (qhg 8) = true:= by
  rw [rt493]
  simp only [List.all_cons,List.all_nil,qdP,qdQ,qdR,qdS,qdT,qdU,qdV,qdW,qdX,qdY,qdZ,qe0,qe1,qe2,qe3,qe4,qe5,qe6,qe7,qe8,qe9,qea,qeb,qec,qed,Bool.and_self]
lemma lb493: Bound YN118 8:= prove_submat qh5 (bc lb195 (bc lb302 (bc lb318 (bc lb306 (bn))))) qhq
abbrev qgf: SearchData:= mkD 443131546 7 [(436315802,7),(443025024,6)] INPUTS
abbrev qfQ: SearchData:= mkD 3728270 6 [(3670926,6)] INPUTS
def xs32: List (ℕ × ℕ):= [(0,3),(6,9),(12,15),(18,21),(24,27),(30,33)]
abbrev qhd: SearchData:= mkD 1835463 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb80: Bound 1835463 5:= cert (d:= qhd) (bn) (by decide +kernel)
lemma lb86: Bound 0x38038e 5:=
  moveLB xs32 lb80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb199: Bound 3728270 6:= cert (d:= qfQ) (bc lb86 (bn)) (by decide +kernel)
lemma lb247: Bound 0x1a01a69a 6:=
  moveLB [(32,34),(31,33),(14,16),(13,15),(11,29),(11,23),(8,28),(8,20),(8,10),(8,26),(8,22),(7,27),(7,19),(7,9),(7,25),(7,21),(6,24),(6,18),(2,4),(1,3)] lb199 (by decide +kernel)
def xs58: List (ℕ × ℕ):= [(32,34),(30,31),(30,33),(11,29),(11,17),(11,23),(10,26),(10,16),(10,20),(8,28),(8,14),(8,22),(6,25),(6,15),(6,18),(6,7),(6,27),(6,12),(6,19),(6,9),(6,24),(6,13),(6,21),(2,4),(0,1),(0,3)]
abbrev qhe: SearchData:= mkD YN45 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb82: Bound YN45 5:= cert (d:= qhe) (bn) (by decide +kernel)
lemma lb125: Bound 0x1a680680 5:=
  moveLB xs58 lb82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb424: Bound 443131546 7:= cert (d:= qgf) (bc lb247 (bc lb125 (bn))) (by decide +kernel)
lemma lb437: Bound 0x1c01c71c7 7:=
  moveLB [(11,23),(11,17),(11,35),(11,29),(8,22),(8,14),(8,34),(8,26),(8,10),(8,20),(8,16),(8,32),(8,28),(6,21),(6,13),(6,30),(6,27),(6,7),(6,18),(6,15),(6,31),(6,24),(6,9),(6,19),(6,12),(6,33),(6,25),(2,4),(0,3),(0,1)] lb424 (by decide +kernel)
lemma lb441: Bound 0x38038e38e 7:=
  moveLB [(14,16),(13,15),(11,23),(11,35),(11,29),(10,20),(10,34),(10,26),(9,19),(9,33),(9,25),(8,22),(8,32),(8,28),(7,21),(7,31),(7,27),(6,18),(6,30),(6,24),(2,4),(1,3)] lb424 (by decide +kernel)
abbrev qgl: SearchData:= mkD YN135 7 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb438: Bound YN135 7:= cert (d:= qgl) (bn) (by decide +kernel)
abbrev qgs: SearchData:= mkD YN52 7 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb463: Bound YN52 7:= cert (d:= qgs) (bn) (by decide +kernel)
abbrev qgJ: SearchData:= mkD YN34 7 [(YN50,6),(YN18,6),(YN43,6),(YN37,6)] INPUTS
abbrev qg4: SearchData:= mkD YN18 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb308: Bound YN18 5:= cert (d:= qg4) (bn) (by decide +kernel)
lemma lb326: Bound 0x3c03c000f 5:=
  moveLB [(17,23),(17,35),(17,29),(16,22),(16,34),(16,28),(14,20),(14,32),(14,26),(12,19),(12,33),(12,24),(12,13),(12,21),(12,30),(12,25),(12,15),(12,18),(12,31),(12,27),(6,7),(6,9),(0,1),(0,3)] lb200 (by decide +kernel)
def xs150: List (ℕ × ℕ):= [(23,35),(23,29),(22,34),(22,28),(20,32),(20,26),(19,33),(19,25),(19,21),(19,31),(19,27),(18,30),(18,24),(13,15),(7,9),(1,3)]
lemma lb324: Bound 0x3c000f00f 5:=
  moveLB xs150 lb200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb495: Bound YN34 7:= cert (d:= qgJ) (bc lb200 (bc lb308 (bc lb326 (bc lb324 (bn))))) (by decide +kernel)
def xs83: List (ℕ × ℕ):= [(18,21),(17,35),(17,29),(16,34),(16,28),(14,32),(14,26),(13,31),(13,25),(12,33),(12,24),(12,15),(12,30),(12,27),(6,9),(0,3)]
lemma lb494: Bound 0x3c03c03cf 7:=
  moveLB xs83 lb463 (by decide +kernel)
abbrev qgK: SearchData:= mkD YN93 7 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb496: Bound YN93 7:= cert (d:= qgK) (bn) (by decide +kernel)
abbrev qfO: SearchData:= mkD 1864135 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb197: Bound 1864135 6:= cert (d:= qfO) (bn) (by decide +kernel)
abbrev qfP: SearchData:= mkD 2929355 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb198: Bound 2929355 6:= cert (d:= qfP) (bn) (by decide +kernel)
lemma lb303: Bound 0x1c01c01c7 6:=
  moveLB xs83 lb199 (by decide +kernel)
lemma lb319: Bound 0x38038038e 6:=
  moveLB xs83 lb197 (by decide +kernel)
lemma lb307: Bound 0x2c02c02cb 6:=
  moveLB xs83 lb198 (by decide +kernel)
abbrev qg5: SearchData:= mkD YN36 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb309: Bound YN36 6:= cert (d:= qg5) (bn) (by decide +kernel)
def xs31: List (ℕ × ℕ):= [(2,3),(8,9),(14,15),(20,21),(26,27),(32,33)]
lemma lb85: Bound 0x2cb2c0 5:=
  moveLB xs31 lb82 (by decide +kernel)
lemma lb160: Bound 0x380380380 5:=
  moveLB xs83 lb82 (by decide +kernel)
lemma lb153: Bound 0x2c02c02c0 5:=
  moveLB [(18,21),(18,20),(17,35),(17,29),(16,34),(16,28),(15,32),(15,24),(14,30),(14,27),(13,31),(13,25),(12,33),(12,26),(6,9),(6,8),(0,3),(0,2)] lb82 (by decide +kernel)
def xs80: List (ℕ × ℕ):= [(16,20),(16,31),(16,17),(16,26),(16,34),(16,23),(16,25),(13,14),(13,32),(13,35),(13,29),(13,28),(13,22),(13,19),(2,30),(2,11),(2,27),(2,4),(2,18),(2,7),(2,15),(1,12),(1,8),(1,33),(1,5),(1,24),(1,10),(1,21),(0,6),(0,9),(0,3)]
lemma lb314: Bound 0x34000d34d 5:=
  moveLB xs80 lb195 (by decide +kernel)
lemma lb323: Bound 0x3c00003cf 5:=
  moveLB [(17,35),(17,29),(17,23),(16,34),(16,28),(16,22),(15,30),(15,27),(15,18),(14,32),(14,26),(14,20),(13,31),(13,25),(13,19),(12,33),(12,24),(12,21),(6,9),(0,3)] lb195 (by decide +kernel)
lemma lb325: Bound 0x3c000f3c0 5:=
  moveLB [(23,35),(23,29),(22,34),(22,28),(21,32),(21,25),(20,31),(20,27),(19,33),(19,26),(18,30),(18,24),(13,15),(13,14),(5,11),(4,10),(1,9),(1,2),(1,7),(1,3),(1,8),(0,6)] lb200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmw542: ∀ t ∈ qho.lanes,StockBound t.1 INPUTS (t.2-1):= (bc lb493 (bc lb437 (bc lb441 (bc lb438 (bc lb463 (bc lb495 (bc lb494 (bc lb496 (bc lb197 (bc lb199 (bc lb198 (bc lb303 (bc lb319 (bc lb307 (bc lb309 (bc lb80 (bc lb82 (bc lb86 (bc lb85 (bc lb160 (bc lb153 (bc lb200 (bc lb195 (bc lb302 (bc lb318 (bc lb308 (bc lb306 (bc lb314 (bc lb326 (bc lb324 (bc lb323 (bc lb325 (bn)))))))))))))))))))))))))))))))))
abbrev Yl0:List (Nat × Nat):= [(16109010959,8),(16106181568,8),(YN41,5),(YN44,5)]
abbrev Yd0: SearchData:= mkD YN0 10 (qho.lanes++Yl0) qbv
def YK0 (a b c : Nat): W:= ⟨0xf,0x1ffffffff,0x10020040080100200400801,0x1ffbff7fe,0x100200400801003ffbff7fe,a,b,c⟩
def YK1 (a b c : Nat): W:= ⟨0x3c0,0x3fffffffe00000000,0x20040080100200400801002,0x3feffdffa00000000,0x200400bfeffdffa00801002,a,b,c⟩
def YK2 (a b c : Nat): W:= ⟨0xf000,YN155,0x1c0380700e01c0380700e01c,0x1f8c0000000000000000,0x1c039f8c0e01c0380700e01c,a,b,c⟩
def YK3 (a b c : Nat): W:= ⟨0x3c0000,YN149,0xe01c0380700e01c0380700e0,0xe3e0000000000000000000,0xe0e3e380700e01c0380700e0,a,b,c⟩
def YK4 (a b c : Nat): W:= ⟨0x40041041,0x1ffc00000ffe000007ff,0x1202404809012024048090120,0x1b7c00000dbe000006df,0x120241b7c90120dbe480906df,a,b,c⟩
def YK5 (a b c : Nat): W:= ⟨0x80082082,0xffe00000000000003ff800,0x20640c8190320640c81903206,0xbf200000000000002fc800,0x206bf28190320640c81afca06,a,b,c⟩
def YK6 (a b c : Nat): W:= ⟨0x100104104,0x7ff00000000000,0x44989312624c4989312624c49,0x3b600000000000,0x44989312624bb689312624c49,a,b,c⟩
def uwqdl: List W:= [YK0 YN145 0 YN145,YK1 YN137 0 YN137,YK2 YN138 0 YN138,YK3 YN143 0 YN143,YK4 YN139 0 YN139,YK5 YN144 0 YN144,YK6 YN140 0 YN140]
def usqdl : St := ⟨0,0x9658a29249249249249249249249249238e38e38e38a28a28a28a1-sumC uwqdl,uwqdl⟩
theorem Yu {A : List Nat} {L R : List (Nat × Nat)}
    (h : ∀ t ∈ L, StockBound t.1 A (t.2-1))
    (j : ∀ t ∈ R, StockBound t.1 A (t.2-1)) :
    ∀ t ∈ L ++ R, StockBound t.1 A (t.2-1) := by
  intro t ht
  rcases List.mem_append.mp ht with u | u
  · exact h t u
  · exact j t u
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y0n0: StockBound 16109010959 qbv 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y0n1: StockBound 16106181568 qbv 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y0n2: StockBound YN41 qbv 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y0n3: StockBound YN44 qbv 4:= Yb (by decide +kernel)
def upqdl:Nat := YN5
def uqqdl:Nat := YN134
abbrev ufqdl (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdl uqqdl k s.ls s.pz s.ws
abbrev ugqdl := kidsL YN0 upqdl uqqdl 9 usqdl
set_option maxRecDepth 100000 in
lemma ugqdlp0 : (ugqdl.take 6).all (ufqdl 9) = true := by decide +kernel
abbrev ugqdlp1g := (((ugqdl.drop 6).take 1).flatMap (kidsL YN0 upqdl uqqdl 8))
set_option maxRecDepth 100000 in
lemma ugqdlp1gp0 : (ugqdlp1g.take 10).all (ufqdl 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdlp1gp1 : (ugqdlp1g.drop 10).all (ufqdl 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdlp1 : ((ugqdl.drop 6).take 1).all (ufqdl 9) = true := splitStep YN0 YN3 YN4 upqdl uqqdl 6 ((ugqdl.drop 6).take 1) (by decide +kernel) (af ugqdlp1g (ufqdl 8) 10 ugqdlp1gp0 (ugqdlp1gp1))
set_option maxRecDepth 100000 in
lemma ugqdlp2 : (ugqdl.drop 7).all (ufqdl 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdl : ufqdl 10 usqdl = true := foldK YN0 YN3 YN4 upqdl uqqdl 7 usqdl (by decide +kernel) (af ugqdl (ufqdl 9) 6 ugqdlp0 (an ugqdl (ufqdl 9) 6 1 ugqdlp1 (ugqdlp2)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdl : RootFree YN0 qbv 10 qbv := oneCert (d := Yd0) (state := usqdl) (Yu (L:= qho.lanes) (R:= Yl0) (liftL (A:= qbv) cmw542 (by decide +kernel)) (bc Y0n0 (bc Y0n1 (bc Y0n2 (bc Y0n3 (bn)))))) (by decide +kernel) rfl stepqdl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcL: StockBound YN22 qbx 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdm: RootFree YN0 qbx 10 qbx:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcL
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcM: StockBound YN22 qbz 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdn: RootFree YN0 qbz 10 qbz:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcM
abbrev Yl1:List (Nat × Nat):= [(15036055950,8),(11814081216,8),(2679694,8),(13961057088,7)]
abbrev Yd1: SearchData:= mkD YN0 10 (qho.lanes++Yl1) qbB
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y1n0: StockBound 15036055950 qbB 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y1n1: StockBound 11814081216 qbB 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y1n2: StockBound 2679694 qbB 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y1n3: StockBound 13961057088 qbB 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdo: RootFree YN0 qbB 10 qbB:= singleCompact (d:= Yd1) (Yu (L:= qho.lanes) (R:= Yl1) (liftL (A:= qbB) cmw542 (by decide +kernel)) (bc Y1n0 (bc Y1n1 (bc Y1n2 (bc Y1n3 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8F: StockBound YN44 qbC 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8E: StockBound YN41 qbC 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8H: StockBound 10740080650 qbC 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8G: StockBound 9666072585 qbC 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8I: StockBound 11814043659 qbC 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8J: StockBound YN18 qbC 8:= Yz [(YN44,5),(YN41,5),(10740080650,6),(9666072585,6),(11814043659,6)] (bc q8F (bc q8E (bc q8H (bc q8G (bc q8I (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdp: RootFree YN0 qbC 10 qbC:= projectRoot (D:= YN18) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q8J
abbrev Yg2:List (Nat × Nat):= [(YN49,6),(1835463,6),(2929355,7),(3728270,7),(YN43,6),(YN45,6),(YN52,8),(YN47,6),(YN116,7),(YN33,6),(YN37,6),(16106189760,6),(YN18,6),(YN135,8),(15036113806,8),(YN46,9),(16106128335,6),(YN34,8),(YN50,6),(YN108,7),(7516221895,6),(13958697805,6),(15032443790,6),(62415,6),(YN117,7)]
abbrev Yl2:List (Nat × Nat):= [(9663713856,5),(YN44,5),(YN42,9),(YN93,9),(YN41,5)]
abbrev Yd2: SearchData:= mkD YN0 10 (Yg2++Yl2) qbD
def YK7 (a b c : Nat): W:= ⟨0x3c0000000,0x7ff0000000000000000000000,0x700e01c0380700e01c0380700,0xff0000000000000000000000,0xffe01c0380700e01c0380700,a,b,c⟩
def uwqdq: List W:= [YK0 YN154 0 YN154,YK1 YN150 0 YN150,YK2 YN158 0 YN158,YK3 YN151 0 YN151,YK7 YN174 0 YN174,YK4 YN161 0 YN161,YK5 YN152 0 YN152,YK6 YN153 0 YN153]
def usqdq : St := ⟨0,0x9618659639249248e48a48628a49249239229248e3924-sumC uwqdq,uwqdq⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n0: StockBound 9663713856 qbD 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n1: StockBound YN44 qbD 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n2: StockBound YN119 qbD 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n3: StockBound 2622080 qbD 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n4: StockBound YN120 qbD 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n5: StockBound 11814043648 qbD 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n6: StockBound YN42 qbD 8:= Yz [(YN119,4),(2622080,4),(YN120,5),(11814043648,5),(YN44,5)] (bc Y2n2 (bc Y2n3 (bc Y2n4 (bc Y2n5 (bc Y2n1 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n7: StockBound YN112 qbD 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n8: StockBound YN94 qbD 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n9: StockBound YN93 qbD 8:= Yz [(YN119,4),(YN112,4),(2622080,4),(YN120,5),(YN94,5)] (bc Y2n2 (bc Y2n7 (bc Y2n3 (bc Y2n4 (bc Y2n8 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y2n10: StockBound YN41 qbD 4:= Yb (by decide +kernel)
def upqdq:Nat := YN5
def uqqdq:Nat := 0x820820820820820820820820820820820820820820820
abbrev ufqdq (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdq uqqdq k s.ls s.pz s.ws
abbrev ugqdq := kidsL YN0 upqdq uqqdq 9 usqdq
set_option maxRecDepth 100000 in
lemma ugqdqp0 : (ugqdq.take 4).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdqp1 : ((ugqdq.drop 4).take 7).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdqp2 : ((ugqdq.drop 11).take 9).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdqp3 : ((ugqdq.drop 20).take 5).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdqp4 : ((ugqdq.drop 25).take 10).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdqp5 : (ugqdq.drop 35).all (ufqdq 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdq : ufqdq 10 usqdq = true := foldK YN0 YN3 YN4 upqdq uqqdq 7 usqdq (by decide +kernel) (af ugqdq (ufqdq 9) 4 ugqdqp0 (an ugqdq (ufqdq 9) 4 7 ugqdqp1 (an ugqdq (ufqdq 9) 11 9 ugqdqp2 (an ugqdq (ufqdq 9) 20 5 ugqdqp3 (an ugqdq (ufqdq 9) 25 10 ugqdqp4 (ugqdqp5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdq : RootFree YN0 qbD 10 qbD := oneCert (d := Yd2) (state := usqdq) (Yu (L:= Yg2) (R:= Yl2) (liftL (A:= qbD) (bc lb85 (bc lb80 (bc lb198 (bc lb199 (bc lb326 (bc lb82 (bc lb463 (bc lb160 (bc lb319 (bc lb153 (bc lb324 (bc lb325 (bc lb308 (bc lb438 (bc lb441 (bc lb493 (bc lb323 (bc lb495 (bc lb200 (bc lb303 (bc lb302 (bc lb314 (bc lb318 (bc lb195 (bc lb307 (bn)))))))))))))))))))))))))) (by decide +kernel)) (bc Y2n0 (bc Y2n1 (bc Y2n6 (bc Y2n9 (bc Y2n10 (bn))))))) (by decide +kernel) rfl stepqdq
abbrev Yg3:List (Nat × Nat):= [(YN46,9),(YN47,6),(YN108,7)]
abbrev Yl3:List (Nat × Nat):= [(YN34,9),(YN42,9),(YN95,7)]
abbrev Yd3: SearchData:= mkD YN0 10 (Yg3++Yl3) qbF
def YK8 (a b c : Nat): W:= ⟨0x200208208,0x7ff000003ff800001ffc00000,YN146,0x76f000003b7800001dbc00000,0x76f120243b7890121dbc48090,a,b,c⟩
def uwqdr: List W:= [YK0 YN113 0 YN113,YK1 0x40040000 0 0x40040000,YK2 0x1001040 0 0x1001040,YK3 1 0 1,YK4 0x40 0 0x40,YK5 0 0 0,YK8 0x1000 0 0x1000]
def usqdr : St := ⟨0,0x8e1863921-sumC uwqdr,uwqdr⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n0: StockBound YN95 qbF 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n1: StockBound YN43 qbF 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n2: StockBound YN37 qbF 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n3: StockBound YN120 qbF 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n4: StockBound YN94 qbF 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n5: StockBound YN34 qbF 8:= Yz [(YN95,7),(YN43,7),(YN37,7),(YN120,4),(YN94,4)] (bc Y3n0 (bc Y3n1 (bc Y3n2 (bc Y3n3 (bc Y3n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y3n6: StockBound YN42 qbF 8:= Yb (by decide +kernel)
def upqdr:Nat := YN5
def uqqdr:Nat := 0x820820820
abbrev ufqdr (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdr uqqdr k s.ls s.pz s.ws
abbrev ugqdr := kidsL YN0 upqdr uqqdr 9 usqdr
set_option maxRecDepth 100000 in
lemma ugqdrp0 : (ugqdr.take 2).all (ufqdr 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp1 : ((ugqdr.drop 2).take 5).all (ufqdr 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp2 : ((ugqdr.drop 7).take 2).all (ufqdr 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp3 : ((ugqdr.drop 9).take 1).all (ufqdr 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp4 : ((ugqdr.drop 10).take 1).all (ufqdr 9) = true := by decide +kernel
abbrev ugqdrp5g := (((ugqdr.drop 11).take 1).flatMap (kidsL YN0 upqdr uqqdr 8))
set_option maxRecDepth 100000 in
lemma ugqdrp5gp0 : (ugqdrp5g.take 10).all (ufqdr 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp5gp1 : ((ugqdrp5g.drop 10).take 1).all (ufqdr 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp5gp2 : (ugqdrp5g.drop 11).all (ufqdr 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdrp5 : ((ugqdr.drop 11).take 1).all (ufqdr 9) = true := splitStep YN0 YN3 YN4 upqdr uqqdr 6 ((ugqdr.drop 11).take 1) (by decide +kernel) (af ugqdrp5g (ufqdr 8) 10 ugqdrp5gp0 (an ugqdrp5g (ufqdr 8) 10 1 ugqdrp5gp1 (ugqdrp5gp2)))
set_option maxRecDepth 100000 in
lemma ugqdrp6 : (ugqdr.drop 12).all (ufqdr 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdr : ufqdr 10 usqdr = true := foldK YN0 YN3 YN4 upqdr uqqdr 7 usqdr (by decide +kernel) (af ugqdr (ufqdr 9) 2 ugqdrp0 (an ugqdr (ufqdr 9) 2 5 ugqdrp1 (an ugqdr (ufqdr 9) 7 2 ugqdrp2 (an ugqdr (ufqdr 9) 9 1 ugqdrp3 (an ugqdr (ufqdr 9) 10 1 ugqdrp4 (an ugqdr (ufqdr 9) 11 1 ugqdrp5 (ugqdrp6)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdr : RootFree YN0 qbF 10 qbF := oneCert (d := Yd3) (state := usqdr) (Yu (L:= Yg3) (R:= Yl3) (liftL (A:= qbF) (bc lb493 (bc lb160 (bc lb303 (bn)))) (by decide +kernel)) (bc Y3n5 (bc Y3n6 (bc Y3n0 (bn))))) (by decide +kernel) rfl stepqdr
abbrev qbI: SearchData:= mkD YN0 10 [(YN45,7),(YN47,7),(1864135,8),(YN116,8),(YN34,9)] qbH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8W: StockBound YN45 qbH 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8X: StockBound YN47 qbH 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8Y: StockBound 1864135 qbH 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q90: StockBound YN116 qbH 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q92: StockBound YN95 qbH 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q91: StockBound YN43 qbH 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8Z: StockBound YN50 qbH 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8V: StockBound YN120 qbH 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8U: StockBound 1863680 qbH 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q93: StockBound YN34 qbH 8:= Yz [(YN95,7),(YN43,7),(YN50,7),(YN120,4),(1863680,4)] (bc q92 (bc q91 (bc q8Z (bc q8V (bc q8U (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qds: RootFree YN0 qbH 10 qbH:= singleCompact (d:= qbI) (bc q8W (bc q8X (bc q8Y (bc q90 (bc q93 (bn)))))) (by decide +kernel)
abbrev Yg4:List (Nat × Nat):= [(YN46,9),(YN45,6),(3728270,7)]
abbrev Yl4:List (Nat × Nat):= [(YN34,9),(YN52,9),(YN95,7)]
abbrev Yd4: SearchData:= mkD YN0 10 (Yg4++Yl4) qbJ
def uwqdt: List W:= [YK0 YN113 0 YN113,YK1 0x40040000 0 0x40040000,YK3 1 0 1,YK7 0x1001040 0 0x1001040,YK4 0x1000 0 0x1000,YK5 0 0 0,YK8 0x40 0 0x40]
def usqdt : St := ⟨0,0x8e1863921-sumC uwqdt,uwqdt⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n0: StockBound YN95 qbJ 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n1: StockBound YN37 qbJ 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n2: StockBound YN50 qbJ 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n3: StockBound YN94 qbJ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n4: StockBound 1863680 qbJ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n5: StockBound YN34 qbJ 8:= Yz [(YN95,7),(YN37,7),(YN50,7),(YN94,4),(1863680,4)] (bc Y4n0 (bc Y4n1 (bc Y4n2 (bc Y4n3 (bc Y4n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y4n6: StockBound YN52 qbJ 8:= Yb (by decide +kernel)
def upqdt:Nat := YN5
def uqqdt:Nat := 0x820820820
abbrev ufqdt (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdt uqqdt k s.ls s.pz s.ws
abbrev ugqdt := kidsL YN0 upqdt uqqdt 9 usqdt
set_option maxRecDepth 100000 in
lemma ugqdtp0 : (ugqdt.take 3).all (ufqdt 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp1 : ((ugqdt.drop 3).take 3).all (ufqdt 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp2 : ((ugqdt.drop 6).take 1).all (ufqdt 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp3 : ((ugqdt.drop 7).take 2).all (ufqdt 9) = true := by decide +kernel
abbrev ugqdtp4g := (((ugqdt.drop 9).take 1).flatMap (kidsL YN0 upqdt uqqdt 8))
set_option maxRecDepth 100000 in
lemma ugqdtp4gp0 : (ugqdtp4g.take 6).all (ufqdt 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp4gp1 : ((ugqdtp4g.drop 6).take 3).all (ufqdt 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp4gp2 : (ugqdtp4g.drop 9).all (ufqdt 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp4 : ((ugqdt.drop 9).take 1).all (ufqdt 9) = true := splitStep YN0 YN3 YN4 upqdt uqqdt 6 ((ugqdt.drop 9).take 1) (by decide +kernel) (af ugqdtp4g (ufqdt 8) 6 ugqdtp4gp0 (an ugqdtp4g (ufqdt 8) 6 3 ugqdtp4gp1 (ugqdtp4gp2)))
set_option maxRecDepth 100000 in
lemma ugqdtp5 : ((ugqdt.drop 10).take 4).all (ufqdt 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdtp6 : (ugqdt.drop 14).all (ufqdt 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdt : ufqdt 10 usqdt = true := foldK YN0 YN3 YN4 upqdt uqqdt 7 usqdt (by decide +kernel) (af ugqdt (ufqdt 9) 3 ugqdtp0 (an ugqdt (ufqdt 9) 3 3 ugqdtp1 (an ugqdt (ufqdt 9) 6 1 ugqdtp2 (an ugqdt (ufqdt 9) 7 2 ugqdtp3 (an ugqdt (ufqdt 9) 9 1 ugqdtp4 (an ugqdt (ufqdt 9) 10 4 ugqdtp5 (ugqdtp6)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdt : RootFree YN0 qbJ 10 qbJ := oneCert (d := Yd4) (state := usqdt) (Yu (L:= Yg4) (R:= Yl4) (liftL (A:= qbJ) (bc lb493 (bc lb82 (bc lb199 (bn)))) (by decide +kernel)) (bc Y4n5 (bc Y4n6 (bc Y4n0 (bn))))) (by decide +kernel) rfl stepqdt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q98: StockBound 3670926 qbL 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95: StockBound 1573248 qbL 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q94: StockBound 390 qbL 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q96: StockBound 910 qbL 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q97: StockBound 6444024192 qbL 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99: StockBound YN116 qbL 8:= Yz [(3670926,7),(1573248,4),(390,4),(910,5),(6444024192,5)] (bc q98 (bc q95 (bc q94 (bc q96 (bc q97 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdu: RootFree YN0 qbL 10 qbL:= projectRoot (D:= YN116) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q99
abbrev Yg5:List (Nat × Nat):= [(7516221895,6),(YN47,6),(YN36,7),(YN33,6),(1864135,7),(YN46,9),(YN34,8)]
abbrev Yl5:List (Nat × Nat):= [(YN52,9),(7518056455,7),(16109010959,7),(YN42,9),(YN50,7),(390,4),(13962104845,7),(15036112910,7),(YN37,7)]
abbrev Yd5: SearchData:= mkD YN0 10 (Yg5++Yl5) qbM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n0: StockBound 390 qbM 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n1: StockBound 24966 qbM 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n2: StockBound 910 qbM 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n3: StockBound 455 qbM 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n4: StockBound 58254 qbM 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n5: StockBound YN52 qbM 8:= Yz [(390,4),(24966,5),(910,5),(455,5),(58254,6)] (bc Y5n0 (bc Y5n1 (bc Y5n2 (bc Y5n3 (bc Y5n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n6: StockBound 7518056455 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n7: StockBound 16109010959 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n8: StockBound 6442451334 qbM 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n9: StockBound 15032386446 qbM 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n10: StockBound YN42 qbM 8:= Yz [(390,4),(6442451334,5),(910,5),(455,5),(15032386446,6)] (bc Y5n0 (bc Y5n8 (bc Y5n2 (bc Y5n3 (bc Y5n9 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n11: StockBound YN50 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n12: StockBound 13962104845 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n13: StockBound 15036112910 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y5n14: StockBound YN37 qbM 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdv: RootFree YN0 qbM 10 qbM:= singleCompact (d:= Yd5) (Yu (L:= Yg5) (R:= Yl5) (liftL (A:= qbM) (bc lb302 (bc lb160 (bc lb309 (bc lb153 (bc lb197 (bc lb493 (bc lb495 (bn)))))))) (by decide +kernel)) (bc Y5n5 (bc Y5n6 (bc Y5n7 (bc Y5n10 (bc Y5n11 (bc Y5n0 (bc Y5n12 (bc Y5n13 (bc Y5n14 (bn))))))))))) (by decide +kernel)
abbrev Yg6:List (Nat × Nat):= [(YN46,9),(YN45,6),(13958697805,6),(13958696973,5),(YN47,6)]
abbrev Yl6:List (Nat × Nat):= [(390,4),(YN52,9),(YN42,9),(YN43,7),(1573248,4)]
abbrev Yd6: SearchData:= mkD YN0 10 (Yg6++Yl6) qbO
def uwqdw: List W:= [YK0 0x40000001000040 0 0x40000001000040,YK1 0x1000000040000 0 0x1000000040000,YK2 0x41040041000000 0 0x41040041000000,YK3 0x40041001 0 0x40041001,YK7 0x40001040000040 0 0x40001040000040,YK4 0x40000041000000 0 0x40000041000000,YK5 0x41000 0 0x41000,YK8 0x40000040000040 0 0x40000040000040]
def usqdw : St := ⟨0,0x9a38619a4964921-sumC uwqdw,uwqdw⟩
abbrev qhc: SearchData:= mkD 58254 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb78: Bound 58254 4:= cert (d:= qhc) (bn) (by decide +kernel)
lemma lb157: Bound 0x34000d00d 4:=
  moveLB xs80 lb78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n0: StockBound 390 qbO 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n1: StockBound 1573248 qbO 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n2: StockBound 910 qbO 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n3: StockBound 455 qbO 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n4: StockBound 975 qbO 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n5: StockBound YN52 qbO 8:= Yz [(1573248,4),(390,4),(910,5),(455,5),(975,6)] (bc Y6n1 (bc Y6n0 (bc Y6n2 (bc Y6n3 (bc Y6n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n6: StockBound YN42 qbO 8:= Yz [(1573248,4),(390,4),(910,5),(455,5),(975,6)] (bc Y6n1 (bc Y6n0 (bc Y6n2 (bc Y6n3 (bc Y6n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n7: StockBound 15036055566 qbO 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n8: StockBound YN44 qbO 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n9: StockBound 13962051597 qbO 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n10: StockBound 7518027783 qbO 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6n11: StockBound YN43 qbO 6:= Yz [(15036055566,5),(YN44,4),(13962051597,4),(7518027783,4)] (bc Y6n7 (bc Y6n8 (bc Y6n9 (bc Y6n10 (bn))))) (by decide +kernel)
def upqdw:Nat := YN5
def uqqdw:Nat := 0x820820820820820
abbrev ufqdw (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdw uqqdw k s.ls s.pz s.ws
abbrev ugqdw := kidsL YN0 upqdw uqqdw 9 usqdw
set_option maxRecDepth 100000 in
lemma ugqdwp0 : (ugqdw.take 2).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp1 : ((ugqdw.drop 2).take 1).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp2 : ((ugqdw.drop 3).take 5).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp3 : ((ugqdw.drop 8).take 5).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp4 : ((ugqdw.drop 13).take 4).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp5 : ((ugqdw.drop 17).take 2).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp6 : ((ugqdw.drop 19).take 4).all (ufqdw 9) = true := by decide +kernel
abbrev ugqdwp7g := (((ugqdw.drop 23).take 1).flatMap (kidsL YN0 upqdw uqqdw 8))
set_option maxRecDepth 100000 in
lemma ugqdwp7gp0 : (ugqdwp7g.take 23).all (ufqdw 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp7gp1 : (ugqdwp7g.drop 23).all (ufqdw 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp7 : ((ugqdw.drop 23).take 1).all (ufqdw 9) = true := splitStep YN0 YN3 YN4 upqdw uqqdw 6 ((ugqdw.drop 23).take 1) (by decide +kernel) (af ugqdwp7g (ufqdw 8) 23 ugqdwp7gp0 (ugqdwp7gp1))
set_option maxRecDepth 100000 in
lemma ugqdwp8 : ((ugqdw.drop 24).take 2).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp9 : ((ugqdw.drop 26).take 1).all (ufqdw 9) = true := by decide +kernel
abbrev ugqdwp10g := (((ugqdw.drop 27).take 1).flatMap (kidsL YN0 upqdw uqqdw 8))
set_option maxRecDepth 100000 in
lemma ugqdwp10gp0 : (ugqdwp10g.take 16).all (ufqdw 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp10gp1 : (ugqdwp10g.drop 16).all (ufqdw 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp10 : ((ugqdw.drop 27).take 1).all (ufqdw 9) = true := splitStep YN0 YN3 YN4 upqdw uqqdw 6 ((ugqdw.drop 27).take 1) (by decide +kernel) (af ugqdwp10g (ufqdw 8) 16 ugqdwp10gp0 (ugqdwp10gp1))
set_option maxRecDepth 100000 in
lemma ugqdwp11 : ((ugqdw.drop 28).take 3).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp12 : ((ugqdw.drop 31).take 3).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp13 : ((ugqdw.drop 34).take 1).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp14 : ((ugqdw.drop 35).take 14).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdwp15 : (ugqdw.drop 49).all (ufqdw 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdw : ufqdw 10 usqdw = true := foldK YN0 YN3 YN4 upqdw uqqdw 7 usqdw (by decide +kernel) (af ugqdw (ufqdw 9) 2 ugqdwp0 (an ugqdw (ufqdw 9) 2 1 ugqdwp1 (an ugqdw (ufqdw 9) 3 5 ugqdwp2 (an ugqdw (ufqdw 9) 8 5 ugqdwp3 (an ugqdw (ufqdw 9) 13 4 ugqdwp4 (an ugqdw (ufqdw 9) 17 2 ugqdwp5 (an ugqdw (ufqdw 9) 19 4 ugqdwp6 (an ugqdw (ufqdw 9) 23 1 ugqdwp7 (an ugqdw (ufqdw 9) 24 2 ugqdwp8 (an ugqdw (ufqdw 9) 26 1 ugqdwp9 (an ugqdw (ufqdw 9) 27 1 ugqdwp10 (an ugqdw (ufqdw 9) 28 3 ugqdwp11 (an ugqdw (ufqdw 9) 31 3 ugqdwp12 (an ugqdw (ufqdw 9) 34 1 ugqdwp13 (an ugqdw (ufqdw 9) 35 14 ugqdwp14 (ugqdwp15))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdw : RootFree YN0 qbO 10 qbO := oneCert (d := Yd6) (state := usqdw) (Yu (L:= Yg6) (R:= Yl6) (liftL (A:= qbO) (bc lb493 (bc lb82 (bc lb314 (bc lb157 (bc lb160 (bn)))))) (by decide +kernel)) (bc Y6n0 (bc Y6n5 (bc Y6n6 (bc Y6n11 (bc Y6n1 (bn))))))) (by decide +kernel) rfl stepqdw
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcN: StockBound YN22 qbQ 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdx: RootFree YN0 qbQ 10 qbQ:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9m: StockBound 1573248 qbS 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9l: StockBound 798720 qbS 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9k: StockBound 786624 qbS 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9o: StockBound 1863680 qbS 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9n: StockBound 1835456 qbS 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9p: StockBound YN45 qbS 7:= Yz [(1573248,4),(798720,4),(786624,4),(1863680,5),(1835456,5)] (bc q9m (bc q9l (bc q9k (bc q9o (bc q9n (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdy: RootFree YN0 qbS 10 qbS:= projectRoot (D:= YN45) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q9p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcO: StockBound YN22 qbT 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdz: RootFree YN0 qbT 10 qbT:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcO
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9s: StockBound 1573248 qbV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9r: StockBound 786624 qbV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9q: StockBound 390 qbV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9u: StockBound 1835456 qbV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9t: StockBound 1573254 qbV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9v: StockBound 1835463 qbV 7:= Yz [(1573248,4),(786624,4),(390,4),(1835456,5),(1573254,5)] (bc q9s (bc q9r (bc q9q (bc q9u (bc q9t (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdA: RootFree YN0 qbV 10 qbV:= projectRoot (D:= 1835463) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q9v
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9x: StockBound YN44 qbW 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9w: StockBound 798723 qbW 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9z: StockBound 10740080650 qbW 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9y: StockBound 3222024195 qbW 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9A: StockBound 11814043659 qbW 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9B: StockBound YN18 qbW 8:= Yz [(YN44,5),(798723,5),(10740080650,6),(3222024195,6),(11814043659,6)] (bc q9x (bc q9w (bc q9z (bc q9y (bc q9A (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdB: RootFree YN0 qbW 10 qbW:= projectRoot (D:= YN18) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q9B
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9G: StockBound YN33 qbX 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9F: StockBound YN49 qbX 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9E: StockBound YN119 qbX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9D: StockBound 2622080 qbX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9C: StockBound 798720 qbX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9H: StockBound YN36 qbX 8:= Yz [(YN33,7),(YN49,7),(YN119,4),(2622080,4),(798720,4)] (bc q9G (bc q9F (bc q9E (bc q9D (bc q9C (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdC: RootFree YN0 qbX 10 qbX:= projectRoot (D:= YN36) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q9H
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcP: StockBound YN22 qbY 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdD: RootFree YN0 qbY 10 qbY:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcQ: StockBound YN22 qc0 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdE: RootFree YN0 qc0 10 qc0:= projectRoot (D:= YN22) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcQ
abbrev Yg8:List (Nat × Nat):= [(YN18,6),(YN34,8),(YN46,9),(YN37,6),(YN117,7),(YN116,7),(1864135,7),(YN47,6),(13958697805,6),(YN36,7),(YN136,6),(3728270,7),(3670926,6),(16106128335,6),(YN108,7),(7516221895,6),(YN43,6),(16106189760,6),(YN49,6),(YN33,6),(1835463,6),(15036113806,8),(62415,6),(YN93,8)]
abbrev Yl8:List (Nat × Nat):= [(13958706112,8),(YN41,5),(798723,5),(YN50,8)]
abbrev Yd8: SearchData:= mkD YN0 10 (Yg8++Yl8) qc2
def uwqdF: List W:= [YK0 YN171 0 YN171,YK1 YN159 0 YN159,YK3 YN167 0 YN167,YK7 YN160 0 YN160,YK5 YN168 0 YN168,YK6 YN162 0 YN162,YK8 YN163 0 YN163]
def usqdF : St := ⟨0,0x8a59628a48a49249249239248e48e49238e39218a4-sumC uwqdF,uwqdF⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y8n0: StockBound 13958706112 qc2 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y8n1: StockBound YN41 qc2 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y8n2: StockBound 798723 qc2 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y8n3: StockBound YN50 qc2 7:= Yb (by decide +kernel)
def upqdF:Nat := YN5
def uqqdF:Nat := 0x820820820820820820820820820820820820820820
abbrev ufqdF (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdF uqqdF k s.ls s.pz s.ws
abbrev ugqdF := kidsL YN0 upqdF uqqdF 9 usqdF
set_option maxRecDepth 100000 in
lemma ugqdFp0 : (ugqdF.take 4).all (ufqdF 9) = true := by decide +kernel
abbrev ugqdFp1g := (((ugqdF.drop 4).take 1).flatMap (kidsL YN0 upqdF uqqdF 8))
set_option maxRecDepth 100000 in
lemma ugqdFp1gp0 : (ugqdFp1g.take 10).all (ufqdF 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdFp1gp1 : (ugqdFp1g.drop 10).all (ufqdF 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdFp1 : ((ugqdF.drop 4).take 1).all (ufqdF 9) = true := splitStep YN0 YN3 YN4 upqdF uqqdF 6 ((ugqdF.drop 4).take 1) (by decide +kernel) (af ugqdFp1g (ufqdF 8) 10 ugqdFp1gp0 (ugqdFp1gp1))
set_option maxRecDepth 100000 in
lemma ugqdFp2 : ((ugqdF.drop 5).take 10).all (ufqdF 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdFp3 : (ugqdF.drop 15).all (ufqdF 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdF : ufqdF 10 usqdF = true := foldK YN0 YN3 YN4 upqdF uqqdF 7 usqdF (by decide +kernel) (af ugqdF (ufqdF 9) 4 ugqdFp0 (an ugqdF (ufqdF 9) 4 1 ugqdFp1 (an ugqdF (ufqdF 9) 5 10 ugqdFp2 (ugqdFp3))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdF : RootFree YN0 qc2 10 qc2 := oneCert (d := Yd8) (state := usqdF) (Yu (L:= Yg8) (R:= Yl8) (liftL (A:= qc2) (bc lb308 (bc lb495 (bc lb493 (bc lb324 (bc lb307 (bc lb319 (bc lb197 (bc lb160 (bc lb314 (bc lb309 (bc lb306 (bc lb199 (bc lb86 (bc lb323 (bc lb303 (bc lb302 (bc lb326 (bc lb325 (bc lb85 (bc lb153 (bc lb80 (bc lb441 (bc lb195 (bc lb496 (bn))))))))))))))))))))))))) (by decide +kernel)) (bc Y8n0 (bc Y8n1 (bc Y8n2 (bc Y8n3 (bn)))))) (by decide +kernel) rfl stepqdF
abbrev Yl9:List (Nat × Nat):= [(1864071,8),(9666605760,8),(7516979655,8),(9665811008,6)]
abbrev Yd9: SearchData:= mkD YN0 10 (qho.lanes++Yl9) qc4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y9n0: StockBound 1864071 qc4 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y9n1: StockBound 9666605760 qc4 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y9n2: StockBound 7516979655 qc4 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y9n3: StockBound 9665811008 qc4 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdG: RootFree YN0 qc4 10 qc4:= singleCompact (d:= Yd9) (Yu (L:= qho.lanes) (R:= Yl9) (liftL (A:= qc4) cmw542 (by decide +kernel)) (bc Y9n0 (bc Y9n1 (bc Y9n2 (bc Y9n3 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa0: StockBound YN41 qc5 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9Z: StockBound 798723 qc5 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa2: StockBound 9666072585 qc5 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa1: StockBound 3222024195 qc5 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa3: StockBound 11811205131 qc5 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa4: StockBound YN18 qc5 8:= Yz [(YN41,5),(798723,5),(9666072585,6),(3222024195,6),(11811205131,6)] (bc qa0 (bc q9Z (bc qa2 (bc qa1 (bc qa3 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdH: RootFree YN0 qc5 10 qc5:= projectRoot (D:= YN18) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qa4
abbrev Yg10:List (Nat × Nat):= [(YN136,6),(7518056903,8),(YN47,6),(YN108,7),(62415,6),(YN33,6),(YN46,9),(16106189760,6),(YN18,6),(YN34,8),(YN45,6)]
abbrev Yl10:List (Nat × Nat):= [(YN52,9),(9663713856,5),(YN41,5),(798723,5),(YN93,9),(786627,5)]
abbrev Yd10: SearchData:= mkD YN0 10 (Yg10++Yl10) qc6
def uwqdI: List W:= [YK0 0x40001001000040040001000 0 0x40001001000040040001000,YK1 0x1040000041000000000000 0 0x1040000041000000000000,YK2 0x1000000000000000040041000 0 0x1000000000000000040041000,YK3 0x41000000041001000001 0 0x41000000041001000001,YK7 0x1001000041000000001000000 0 0x1001000041000000001000000,YK5 0x41000000000000000000 0 0x41000000000000000000,YK6 0x1001041000001000040000001 0 0x1001041000001000040000001,YK8 0x1001000001000000000040040 0 0x1001000001000000000040040]
def usqdI : St := ⟨0,0x258659658648a49219248e48a4-sumC uwqdI,uwqdI⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n0: StockBound 798720 qc6 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n1: StockBound 786624 qc6 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n2: StockBound 2928640 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n3: StockBound 1863680 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n4: StockBound 798723 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n5: StockBound YN52 qc6 8:= Yz [(798720,4),(786624,4),(2928640,5),(1863680,5),(798723,5)] (bc Y10n0 (bc Y10n1 (bc Y10n2 (bc Y10n3 (bc Y10n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n6: StockBound 9663713856 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n7: StockBound YN41 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n8: StockBound YN112 qc6 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n9: StockBound YN94 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n10: StockBound 11811205120 qc6 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n11: StockBound YN93 qc6 8:= Yz [(YN112,4),(798720,4),(786624,4),(YN94,5),(11811205120,5)] (bc Y10n8 (bc Y10n0 (bc Y10n1 (bc Y10n9 (bc Y10n10 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y10n12: StockBound 786627 qc6 4:= Yb (by decide +kernel)
def upqdI:Nat := YN5
def uqqdI:Nat := 0x20820820820820820820820820
abbrev ufqdI (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdI uqqdI k s.ls s.pz s.ws
abbrev ugqdI := kidsL YN0 upqdI uqqdI 9 usqdI
set_option maxRecDepth 100000 in
lemma ugqdIp0 : (ugqdI.take 5).all (ufqdI 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdIp1 : ((ugqdI.drop 5).take 10).all (ufqdI 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdIp2 : ((ugqdI.drop 15).take 9).all (ufqdI 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdIp3 : ((ugqdI.drop 24).take 10).all (ufqdI 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdIp4 : (ugqdI.drop 34).all (ufqdI 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdI : ufqdI 10 usqdI = true := foldK YN0 YN3 YN4 upqdI uqqdI 7 usqdI (by decide +kernel) (af ugqdI (ufqdI 9) 5 ugqdIp0 (an ugqdI (ufqdI 9) 5 10 ugqdIp1 (an ugqdI (ufqdI 9) 15 9 ugqdIp2 (an ugqdI (ufqdI 9) 24 10 ugqdIp3 (ugqdIp4)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdI : RootFree YN0 qc6 10 qc6 := oneCert (d := Yd10) (state := usqdI) (Yu (L:= Yg10) (R:= Yl10) (liftL (A:= qc6) (bc lb306 (bc lb437 (bc lb160 (bc lb303 (bc lb195 (bc lb153 (bc lb493 (bc lb325 (bc lb308 (bc lb495 (bc lb82 (bn)))))))))))) (by decide +kernel)) (bc Y10n5 (bc Y10n6 (bc Y10n7 (bc Y10n4 (bc Y10n11 (bc Y10n12 (bn)))))))) (by decide +kernel) rfl stepqdI
abbrev Yl11:List (Nat × Nat):= [(YN112,4)]
abbrev Yd11: SearchData:= mkD YN0 10 (qho.lanes++Yl11) qc8
def uwqdJ: List W:= [YK0 YN26 0 YN26,YK1 YN27 0 YN27,YK2 YN51 0 YN51,YK3 YN28 0 YN28,YK4 YN25 0 YN25,YK5 YN29 0 YN29,YK6 YN30 0 YN30,YK8 YN31 0 YN31]
def usqdJ : St := ⟨0,YN147-sumC uwqdJ,uwqdJ⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y11n0: StockBound YN112 qc8 3:= Yb (by decide +kernel)
def upqdJ:Nat := YN5
def uqqdJ:Nat := YN148
abbrev ufqdJ (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdJ uqqdJ k s.ls s.pz s.ws
abbrev ugqdJ := kidsL YN0 upqdJ uqqdJ 9 usqdJ
set_option maxRecDepth 100000 in
lemma ugqdJp0 : (ugqdJ.take 5).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp1 : ((ugqdJ.drop 5).take 10).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp2 : ((ugqdJ.drop 15).take 2).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp3 : ((ugqdJ.drop 17).take 3).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp4 : ((ugqdJ.drop 20).take 7).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp5 : ((ugqdJ.drop 27).take 6).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp6 : ((ugqdJ.drop 33).take 2).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp7 : ((ugqdJ.drop 35).take 19).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdJp8 : (ugqdJ.drop 54).all (ufqdJ 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdJ : ufqdJ 10 usqdJ = true := foldK YN0 YN3 YN4 upqdJ uqqdJ 7 usqdJ (by decide +kernel) (af ugqdJ (ufqdJ 9) 5 ugqdJp0 (an ugqdJ (ufqdJ 9) 5 10 ugqdJp1 (an ugqdJ (ufqdJ 9) 15 2 ugqdJp2 (an ugqdJ (ufqdJ 9) 17 3 ugqdJp3 (an ugqdJ (ufqdJ 9) 20 7 ugqdJp4 (an ugqdJ (ufqdJ 9) 27 6 ugqdJp5 (an ugqdJ (ufqdJ 9) 33 2 ugqdJp6 (an ugqdJ (ufqdJ 9) 35 19 ugqdJp7 (ugqdJp8)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdJ : RootFree YN0 qc8 10 qc8 := oneCert (d := Yd11) (state := usqdJ) (Yu (L:= qho.lanes) (R:= Yl11) (liftL (A:= qc8) cmw542 (by decide +kernel)) (bc Y11n0 (bn))) (by decide +kernel) rfl stepqdJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa9: StockBound YN33 qca 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa8: StockBound YN49 qca 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa7: StockBound YN119 qca 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa6: StockBound 2622080 qca 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qa5: StockBound 798720 qca 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qaa: StockBound YN36 qca 8:= Yz [(YN33,7),(YN49,7),(YN119,4),(2622080,4),(798720,4)] (bc qa9 (bc qa8 (bc qa7 (bc qa6 (bc qa5 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdK: RootFree YN0 qca 10 qca:= projectRoot (D:= YN36) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qaa
abbrev Yl12:List (Nat × Nat):= [(YN112,4)]
abbrev Yd12: SearchData:= mkD YN0 10 (qho.lanes++Yl12) qcb
def uwqdL: List W:= [YK0 YN26 0 YN26,YK1 YN27 0 YN27,YK3 YN28 0 YN28,YK7 YN104 0 YN104,YK4 YN25 0 YN25,YK5 YN29 0 YN29,YK6 YN30 0 YN30,YK8 YN31 0 YN31]
def usqdL : St := ⟨0,YN147-sumC uwqdL,uwqdL⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y12n0: StockBound YN112 qcb 3:= Yb (by decide +kernel)
def upqdL:Nat := YN5
def uqqdL:Nat := YN148
abbrev ufqdL (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdL uqqdL k s.ls s.pz s.ws
abbrev ugqdL := kidsL YN0 upqdL uqqdL 9 usqdL
set_option maxRecDepth 100000 in
lemma ugqdLp0 : (ugqdL.take 5).all (ufqdL 9) = true := by decide +kernel
abbrev ugqdLp1g := (((ugqdL.drop 5).take 1).flatMap (kidsL YN0 upqdL uqqdL 8))
set_option maxRecDepth 100000 in
lemma ugqdLp1gp0 : (ugqdLp1g.take 33).all (ufqdL 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp1gp1 : (ugqdLp1g.drop 33).all (ufqdL 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp1 : ((ugqdL.drop 5).take 1).all (ufqdL 9) = true := splitStep YN0 YN3 YN4 upqdL uqqdL 6 ((ugqdL.drop 5).take 1) (by decide +kernel) (af ugqdLp1g (ufqdL 8) 33 ugqdLp1gp0 (ugqdLp1gp1))
set_option maxRecDepth 100000 in
lemma ugqdLp2 : ((ugqdL.drop 6).take 10).all (ufqdL 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp3 : ((ugqdL.drop 16).take 3).all (ufqdL 9) = true := by decide +kernel
abbrev ugqdLp4g := (((ugqdL.drop 19).take 1).flatMap (kidsL YN0 upqdL uqqdL 8))
set_option maxRecDepth 100000 in
lemma ugqdLp4gp0 : (ugqdLp4g.take 17).all (ufqdL 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp4gp1 : (ugqdLp4g.drop 17).all (ufqdL 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp4 : ((ugqdL.drop 19).take 1).all (ufqdL 9) = true := splitStep YN0 YN3 YN4 upqdL uqqdL 6 ((ugqdL.drop 19).take 1) (by decide +kernel) (af ugqdLp4g (ufqdL 8) 17 ugqdLp4gp0 (ugqdLp4gp1))
set_option maxRecDepth 100000 in
lemma ugqdLp5 : ((ugqdL.drop 20).take 7).all (ufqdL 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp6 : ((ugqdL.drop 27).take 11).all (ufqdL 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdLp7 : (ugqdL.drop 38).all (ufqdL 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdL : ufqdL 10 usqdL = true := foldK YN0 YN3 YN4 upqdL uqqdL 7 usqdL (by decide +kernel) (af ugqdL (ufqdL 9) 5 ugqdLp0 (an ugqdL (ufqdL 9) 5 1 ugqdLp1 (an ugqdL (ufqdL 9) 6 10 ugqdLp2 (an ugqdL (ufqdL 9) 16 3 ugqdLp3 (an ugqdL (ufqdL 9) 19 1 ugqdLp4 (an ugqdL (ufqdL 9) 20 7 ugqdLp5 (an ugqdL (ufqdL 9) 27 11 ugqdLp6 (ugqdLp7))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdL : RootFree YN0 qcb 10 qcb := oneCert (d := Yd12) (state := usqdL) (Yu (L:= qho.lanes) (R:= Yl12) (liftL (A:= qcb) cmw542 (by decide +kernel)) (bc Y12n0 (bn))) (by decide +kernel) rfl stepqdL
abbrev Yg13:List (Nat × Nat):= [(YN45,6),(YN46,9),(YN47,6)]
abbrev Yl13:List (Nat × Nat):= [(3670926,7),(1835463,7),(YN36,8)]
abbrev Yd13: SearchData:= mkD YN0 10 (Yg13++Yl13) qcd
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n0: StockBound 3670926 qcd 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n1: StockBound 1835463 qcd 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n2: StockBound 2622080 qcd 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n3: StockBound 786624 qcd 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n4: StockBound 3222012096 qcd 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n5: StockBound 2663040 qcd 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y13n6: StockBound YN36 qcd 7:= Yz [(2622080,4),(786624,4),(3222012096,5),(2663040,5),(YN33,6)] (bc Y13n2 (bc Y13n3 (bc Y13n4 (bc Y13n5 (bc (carry (B:= INPUTS) (by decide +kernel) lb153) (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdM: RootFree YN0 qcd 10 qcd:= singleCompact (d:= Yd13) (Yu (L:= Yg13) (R:= Yl13) (liftL (A:= qcd) (bc lb82 (bc lb493 (bc lb160 (bn)))) (by decide +kernel)) (bc Y13n0 (bc Y13n1 (bc Y13n6 (bn))))) (by decide +kernel)
abbrev Yg14:List (Nat × Nat):= [(YN46,9),(2929355,7),(1835463,6),(YN117,7)]
abbrev Yl14:List (Nat × Nat):= [(YN18,8),(YN42,9),(YN52,9)]
abbrev Yd14: SearchData:= mkD YN0 10 (Yg14++Yl14) qcf
def uwqdN: List W:= [YK1 0x1000000 0 0x1000000,YK2 0x40041000 0 0x40041000,YK3 1 0 1,YK7 0x1000001040 0 0x1000001040,YK4 0 0 0,YK5 0 0 0,YK6 0x1040040 0 0x1040040,YK8 0x1000 0 0x1000]
def usqdN : St := ⟨0,0x218628e48e1-sumC uwqdN,uwqdN⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n0: StockBound YN18 qcf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n1: StockBound 390 qcf 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n2: StockBound 6442451334 qcf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n3: StockBound 910 qcf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n4: StockBound 455 qcf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n5: StockBound YN108 qcf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n6: StockBound YN42 qcf 8:= Yz [(390,4),(6442451334,5),(910,5),(455,5),(YN108,7)] (bc Y14n1 (bc Y14n2 (bc Y14n3 (bc Y14n4 (bc Y14n5 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n7: StockBound 24966 qcf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n8: StockBound 3728270 qcf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y14n9: StockBound YN52 qcf 8:= Yz [(390,4),(24966,5),(910,5),(455,5),(3728270,7)] (bc Y14n1 (bc Y14n7 (bc Y14n3 (bc Y14n4 (bc Y14n8 (bn)))))) (by decide +kernel)
def upqdN:Nat := YN5
def uqqdN:Nat := 0x20820820820
abbrev ufqdN (k:Nat) (s:St) := !noptF YN0 YN3 YN4 upqdN uqqdN k s.ls s.pz s.ws
abbrev ugqdN := kidsL YN0 upqdN uqqdN 9 usqdN
abbrev ugqdNp0g := ((ugqdN.take 1).flatMap (kidsL YN0 upqdN uqqdN 8))
set_option maxRecDepth 100000 in
lemma ugqdNp0gp0 : (ugqdNp0g.take 10).all (ufqdN 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp0gp1 : (ugqdNp0g.drop 10).all (ufqdN 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp0 : (ugqdN.take 1).all (ufqdN 9) = true := splitStep YN0 YN3 YN4 upqdN uqqdN 6 (ugqdN.take 1) (by decide +kernel) (af ugqdNp0g (ufqdN 8) 10 ugqdNp0gp0 (ugqdNp0gp1))
set_option maxRecDepth 100000 in
lemma ugqdNp1 : ((ugqdN.drop 1).take 2).all (ufqdN 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp2 : ((ugqdN.drop 3).take 3).all (ufqdN 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp3 : ((ugqdN.drop 6).take 1).all (ufqdN 9) = true := by decide +kernel
abbrev ugqdNp4g := (((ugqdN.drop 7).take 1).flatMap (kidsL YN0 upqdN uqqdN 8))
set_option maxRecDepth 100000 in
lemma ugqdNp4gp0 : (ugqdNp4g.take 3).all (ufqdN 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp4gp1 : (ugqdNp4g.drop 3).all (ufqdN 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdNp4 : ((ugqdN.drop 7).take 1).all (ufqdN 9) = true := splitStep YN0 YN3 YN4 upqdN uqqdN 6 ((ugqdN.drop 7).take 1) (by decide +kernel) (af ugqdNp4g (ufqdN 8) 3 ugqdNp4gp0 (ugqdNp4gp1))
set_option maxRecDepth 100000 in
lemma ugqdNp5 : (ugqdN.drop 8).all (ufqdN 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdN : ufqdN 10 usqdN = true := foldK YN0 YN3 YN4 upqdN uqqdN 7 usqdN (by decide +kernel) (af ugqdN (ufqdN 9) 1 ugqdNp0 (an ugqdN (ufqdN 9) 1 2 ugqdNp1 (an ugqdN (ufqdN 9) 3 3 ugqdNp2 (an ugqdN (ufqdN 9) 6 1 ugqdNp3 (an ugqdN (ufqdN 9) 7 1 ugqdNp4 (ugqdNp5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdN : RootFree YN0 qcf 10 qcf := oneCert (d := Yd14) (state := usqdN) (Yu (L:= Yg14) (R:= Yl14) (liftL (A:= qcf) (bc lb493 (bc lb198 (bc lb80 (bc lb307 (bn))))) (by decide +kernel)) (bc Y14n0 (bc Y14n6 (bc Y14n9 (bn))))) (by decide +kernel) rfl stepqdN
abbrev qci: SearchData:= {qho with inputs:= qch}
abbrev pv29:Nat:=0x10020040080100200400801
abbrev b96: Nat:= 0x40000000000000001041001001000000000040000000000
def w542_0: W:= ⟨15,0x1ffffffff,pv29,0x1ffbff7fe,0x100200400801003ffbff7fe,b96,0,b96⟩
abbrev b102: Nat:= 0x41000040000040000000000000000000000040000000
def w542_1: W:= ⟨960,0x3fffffffe00000000,0x20040080100200400801002,0x3feffdffa00000000,0x200400bfeffdffa00801002,b102,0,b102⟩
abbrev b109: Nat:= YN51
def w542_2: W:= ⟨61440,YN155,0x1c0380700e01c0380700e01c,0x1f8c0000000000000000,0x1c039f8c0e01c0380700e01c,b109,0,b109⟩
abbrev b116: Nat:= 0x41040041001041000000000000000000000000000000001
def w542_3: W:= ⟨0x3c0000,YN149,0xe01c0380700e01c0380700e0,0xe3e0000000000000000000,0xe0e3e380700e01c0380700e0,b116,0,b116⟩
abbrev pv31:Nat:=0x7ff0000000000000000000000
abbrev pv32:Nat:=0x700e01c0380700e01c0380700
abbrev b122: Nat:= YN104
def w542_4: W:= ⟨0x3c0000000,pv31,pv32,0xff0000000000000000000000,0xffe01c0380700e01c0380700,b122,0,b122⟩
abbrev b128: Nat:= YN25
def w542_5: W:= ⟨0x40041041,0x1ffc00000ffe000007ff,0x1202404809012024048090120,0x1b7c00000dbe000006df,0x120241b7c90120dbe480906df,b128,0,b128⟩
abbrev b134: Nat:= 0x40000000000000000000000000000000000000000
def w542_6: W:= ⟨0x80082082,0xffe00000000000003ff800,0x20640c8190320640c81903206,0xbf200000000000002fc800,0x206bf28190320640c81afca06,b134,0,b134⟩
abbrev b138: Nat:= 0x1040000001001000001040001000000000040000
def w542_7: W:= ⟨0x100104104,0x7ff00000000000,0x44989312624c4989312624c49,0x3b600000000000,0x44989312624bb689312624c49,b138,0,b138⟩
abbrev b144: Nat:= YN31
def w542_8: W:= ⟨0x200208208,0x7ff000003ff800001ffc00000,YN146,0x76f000003b7800001dbc00000,0x76f120243b7890121dbc48090,b144,0,b144⟩
def qfD: St:= ⟨0,0x8a28a28a28a28a28a1861861861861861861861861861860,[w542_0,w542_1,w542_2,w542_3,w542_4,w542_5,w542_6,w542_7,w542_8]⟩
abbrev b12: Nat:= YN5
abbrev b15: Nat:= 0x820820820820820820820820820820820820820820820820
abbrev qhk (k: ℕ) (s: St): Bool:= !noptF YN38 YN121 YN122 b12 b15 k s.ls s.pz s.ws
abbrev h53:= kidsL YN38 b12 b15 9 qfD
set_option maxRecDepth 100000 in
lemma h53p0: (h53.take 1).all (qhk 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p1: ((h53.drop 1).take 2).all (qhk 9) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p2: ((h53.drop 3).take 8).all (qhk 9) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p3: ((h53.drop 11).take 12).all (qhk 9) = true:= by apply af _ _ 5 <;> decide +kernel
abbrev h53p4g:= (((h53.drop 23).take 1).flatMap (kidsL YN38 b12 b15 8))
set_option maxRecDepth 100000 in
lemma h53p4gp0: (h53p4g.take 20).all (qhk 8) = true:= by apply af _ _ 10 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p4gp1: (h53p4g.drop 20).all (qhk 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p4: ((h53.drop 23).take 1).all (qhk 9) = true:= splitStep YN38 YN121 YN122 b12 b15 6 ((h53.drop 23).take 1) (by decide +kernel) (af h53p4g (qhk 8) 20 h53p4gp0 (h53p4gp1))
set_option maxRecDepth 100000 in
lemma h53p5: ((h53.drop 24).take 12).all (qhk 9) = true:= by apply af _ _ 9 <;> decide +kernel
abbrev h53p6g:= (((h53.drop 36).take 1).flatMap (kidsL YN38 b12 b15 8))
set_option maxRecDepth 100000 in
lemma h53p6gp0: (h53p6g.take 13).all (qhk 8) = true:= by apply af _ _ 2 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p6gp1: ((h53p6g.drop 13).take 10).all (qhk 8) = true:= by apply af _ _ 8 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p6gp2: (h53p6g.drop 23).all (qhk 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p6: ((h53.drop 36).take 1).all (qhk 9) = true:= splitStep YN38 YN121 YN122 b12 b15 6 ((h53.drop 36).take 1) (by decide +kernel) (af h53p6g (qhk 8) 13 h53p6gp0 (an h53p6g (qhk 8) 13 10 h53p6gp1 (h53p6gp2)))
abbrev h53p7g:= (((h53.drop 37).take 1).flatMap (kidsL YN38 b12 b15 8))
set_option maxRecDepth 100000 in
lemma h53p7gp0: (h53p7g.take 21).all (qhk 8) = true:= by apply af _ _ 11 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p7gp1: (h53p7g.drop 21).all (qhk 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p7: ((h53.drop 37).take 1).all (qhk 9) = true:= splitStep YN38 YN121 YN122 b12 b15 6 ((h53.drop 37).take 1) (by decide +kernel) (af h53p7g (qhk 8) 21 h53p7gp0 (h53p7gp1))
set_option maxRecDepth 100000 in
lemma h53p8: ((h53.drop 38).take 1).all (qhk 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p9: ((h53.drop 39).take 12).all (qhk 9) = true:= by apply af _ _ 6 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p10: ((h53.drop 51).take 6).all (qhk 9) = true:= by apply af _ _ 4 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p11: ((h53.drop 57).take 3).all (qhk 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p12: ((h53.drop 60).take 6).all (qhk 9) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p13: ((h53.drop 66).take 1).all (qhk 9) = true:= by decide +kernel
abbrev h53p14g:= (((h53.drop 67).take 1).flatMap (kidsL YN38 b12 b15 8))
set_option maxRecDepth 100000 in
lemma h53p14gp0: (h53p14g.take 23).all (qhk 8) = true:= by apply af _ _ 20 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p14gp1: (h53p14g.drop 23).all (qhk 8) = true:= by apply af _ _ 4 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p14: ((h53.drop 67).take 1).all (qhk 9) = true:= splitStep YN38 YN121 YN122 b12 b15 6 ((h53.drop 67).take 1) (by decide +kernel) (af h53p14g (qhk 8) 23 h53p14gp0 (h53p14gp1))
abbrev h53p15g:= (((h53.drop 68).take 1).flatMap (kidsL YN38 b12 b15 8))
set_option maxRecDepth 100000 in
lemma h53p15gp0: (h53p15g.take 25).all (qhk 8) = true:= by apply af _ _ 14 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p15gp1: (h53p15g.drop 25).all (qhk 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h53p15: ((h53.drop 68).take 1).all (qhk 9) = true:= splitStep YN38 YN121 YN122 b12 b15 6 ((h53.drop 68).take 1) (by decide +kernel) (af h53p15g (qhk 8) 25 h53p15gp0 (h53p15gp1))
set_option maxRecDepth 100000 in
lemma h53p16: ((h53.drop 69).take 3).all (qhk 9) = true:= by apply af _ _ 2 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p17: ((h53.drop 72).take 4).all (qhk 9) = true:= by apply af _ _ 2 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p18: ((h53.drop 76).take 32).all (qhk 9) = true:= by apply af _ _ 18 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h53p19: (h53.drop 108).all (qhk 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qeG: qhk 10 qfD = true:= foldK YN38 YN121 YN122 b12 b15 7 qfD (by decide +kernel) (af h53 (qhk 9) 1 h53p0 (an h53 (qhk 9) 1 2 h53p1 (an h53 (qhk 9) 3 8 h53p2 (an h53 (qhk 9) 11 12 h53p3 (an h53 (qhk 9) 23 1 h53p4 (an h53 (qhk 9) 24 12 h53p5 (an h53 (qhk 9) 36 1 h53p6 (an h53 (qhk 9) 37 1 h53p7 (an h53 (qhk 9) 38 1 h53p8 (an h53 (qhk 9) 39 12 h53p9 (an h53 (qhk 9) 51 6 h53p10 (an h53 (qhk 9) 57 3 h53p11 (an h53 (qhk 9) 60 6 h53p12 (an h53 (qhk 9) 66 1 h53p13 (an h53 (qhk 9) 67 1 h53p14 (an h53 (qhk 9) 68 1 h53p15 (an h53 (qhk 9) 69 3 h53p16 (an h53 (qhk 9) 72 4 h53p17 (an h53 (qhk 9) 76 32 h53p18 (h53p19))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdO: RootFree YN0 qch 10 qch:= oneCert (d:= qci) (state:= qfD) (liftL (A:= qch) cmw542 (by decide +kernel)) (by decide +kernel) rfl qeG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb542: Bound YN0 10:= closeStocks (d:= qho) (R:= mw542R) rfl (by decide +kernel) (by decide +kernel) cmw542 (bc qdl (bc qdm (bc qdn (bc qdo (bc qdp (bc qdq (bc qdr (bc qds (bc qdt (bc qdu (bc qdv (bc qdw (bc qdx (bc qdy (bc qdz (bc qdA (bc qdB (bc qdC (bc qdD (bc qdE (bc qdF (bc qdG (bc qdH (bc qdI (bc qdJ (bc qdK (bc qdL (bc qdM (bc qdN (bc qdO (bn)))))))))))))))))))))))))))))))
lemma lb548: Bound 0xb80baebae 10:=
  moveLB xs97 lb542 (by decide +kernel)
abbrev qhn: SearchData:= mkD YN1 10 [(YN54,9),(973319866,9),(1006882620,9),(906194358,8),(503441310,8),(1040441406,8),(1040445312,8),(1040191422,8),(YN55,7),(704817834,7),(738380588,7),(YN39,7),(436315802,7),(469878556,7),(771940398,7),(973316154,7),(1006878780,7),(771943296,7),(973319808,7),(1006882560,7),(905973174,7),(973082298,7),(1006636860,7),(503318430,7),(YN56,6),(839065650,6),(YN57,6),(YN58,6),(YN105,6),(YN59,6),(872631552,6),(YN127,6),(YN128,6),(838864050,6),(872418612,6),(YN40,6)] INPUTS
abbrev qaI: List Nat:= [62,3968,YN35,YN15,YN16,YN12,YN13]
abbrev qaJ: List Nat:= [62,3968,YN11,YN15,YN16,YN12,YN13]
abbrev qaK: List Nat:= [62,YN35,YN11,YN15,YN16,YN12,YN13]
abbrev qaM: List Nat:= [3968,YN35,YN11,YN15,YN16,YN12,YN13]
abbrev qaO: List Nat:= [62,3968,YN35,YN11,YN15,YN16,YN12,YN13]
abbrev qaQ: List Nat:= [62,3968,YN35,YN15,YN16,YN12,YN14]
abbrev qaR: List Nat:= [62,3968,YN11,YN15,YN16,YN12,YN14]
abbrev qaT: List Nat:= [62,YN35,YN11,YN15,YN16,YN12,YN14]
abbrev qaU: List Nat:= [3968,YN35,YN11,YN15,YN16,YN12,YN14]
abbrev qaV: List Nat:= [62,3968,YN35,YN11,YN15,YN16,YN12,YN14]
abbrev qaX: List Nat:= [62,3968,YN35,YN15,YN16,YN13,YN14]
abbrev qaY: List Nat:= [62,3968,YN11,YN15,YN16,YN13,YN14]
abbrev qb0: List Nat:= [62,YN35,YN11,YN15,YN16,YN13,YN14]
abbrev qb2: List Nat:= [3968,YN35,YN11,YN15,YN16,YN13,YN14]
abbrev qb4: List Nat:= [62,3968,YN35,YN11,YN15,YN16,YN13,YN14]
abbrev qb5: List Nat:= [62,3968,YN35,YN15,YN12,YN13,YN14]
abbrev qb7: List Nat:= [62,3968,YN11,YN15,YN12,YN13,YN14]
abbrev qb8: List Nat:= [62,YN35,YN11,YN15,YN12,YN13,YN14]
abbrev qba: List Nat:= [3968,YN35,YN11,YN15,YN12,YN13,YN14]
abbrev qbb: List Nat:= [62,3968,YN35,YN11,YN15,YN12,YN13,YN14]
abbrev qbd: List Nat:= [62,3968,YN35,YN16,YN12,YN13,YN14]
abbrev qbf: List Nat:= [62,3968,YN11,YN16,YN12,YN13,YN14]
abbrev qbg: List Nat:= [62,YN35,YN11,YN16,YN12,YN13,YN14]
abbrev qbh: List Nat:= [3968,YN35,YN11,YN16,YN12,YN13,YN14]
abbrev qbj: List Nat:= [62,3968,YN35,YN11,YN16,YN12,YN13,YN14]
abbrev qbl: List Nat:= [62,3968,YN35,YN15,YN16,YN12,YN13,YN14]
abbrev qbn: List Nat:= [62,3968,YN11,YN15,YN16,YN12,YN13,YN14]
abbrev qbp: List Nat:= [62,YN35,YN11,YN15,YN16,YN12,YN13,YN14]
abbrev qbr: List Nat:= [3968,YN35,YN11,YN15,YN16,YN12,YN13,YN14]
abbrev qbt: List Nat:= [62,3968,YN35,YN11,YN15,YN16,YN12,YN13,YN14]
abbrev mw541R: List (List Nat):= [qaI,qaJ,qaK,qaM,qaO,qaQ,qaR,qaT,qaU,qaV,qaX,qaY,qb0,qb2,qb4,qb5,qb7,qb8,qba,qbb,qbd,qbf,qbg,qbh,qbj,qbl,qbn,qbp,qbr,qbt]
abbrev qgv: SearchData:= mkD 251720655 8 [(251719695,7),(251720640,7),(117469639,7),(184595147,7),(218157901,7),(YN39,7),(117469191,6),(218157069,6)] INPUTS
lemma lb230: Bound 0xf00f00f 6:=
  moveLB [(5,31),(5,29),(5,34),(5,23),(5,32),(5,17),(5,33),(5,11),(5,30),(3,7),(3,24),(3,4),(3,19),(3,26),(3,16),(3,21),(3,8),(3,12),(2,13),(2,27),(2,10),(2,18),(0,1),(0,25),(0,28),(0,22),(0,20),(0,14),(0,15),(0,9),(0,6)] lb197 (by decide +kernel)
lemma lb231: Bound 0xf00f3c0 6:=
  moveLB [(23,31),(23,29),(23,34),(19,25),(19,28),(19,22),(11,30),(7,24),(7,10),(7,18),(5,32),(5,17),(5,33),(4,20),(4,13),(4,27),(2,14),(2,15),(2,3),(1,26),(1,16),(1,21),(0,8),(0,12),(0,9)] lb197 (by decide +kernel)
abbrev qfX: SearchData:= mkD 117469639 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb222: Bound 117469639 6:= cert (d:= qfX) (bn) (by decide +kernel)
def xs4: List (ℕ × ℕ):= [(18,24),(19,25),(20,26),(21,27),(22,28),(23,29)]
lemma lb224: Bound 0xb00b2cb 6:=
  moveLB xs4 lb198 (by decide +kernel)
def xs7: List (ℕ × ℕ):= [(0,6),(1,8),(2,7),(3,9),(4,10),(5,11),(13,14),(18,24),(19,26),(20,25),(21,27),(22,28),(23,29),(31,32)]
lemma lb226: Bound 0xd00d34d 6:=
  moveLB xs7 lb198 (by decide +kernel)
abbrev qg0: SearchData:= mkD YN39 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb227: Bound YN39 6:= cert (d:= qg0) (bn) (by decide +kernel)
lemma lb102: Bound 0x7007007 5:=
  moveLB [(30,31),(11,29),(11,23),(11,17),(10,28),(10,22),(10,16),(9,27),(9,21),(9,15),(8,26),(8,20),(8,14),(7,24),(7,19),(7,12),(6,25),(6,18),(6,13),(0,1)] lb80 (by decide +kernel)
def xs44: List (ℕ × ℕ):= [(31,32),(31,33),(23,29),(22,28),(19,26),(19,21),(19,25),(19,20),(19,27),(18,24),(13,14),(13,15),(5,11),(4,10),(1,8),(1,3),(1,7),(1,2),(1,9),(0,6)]
lemma lb109: Bound 0xd00d00d 5:=
  moveLB xs44 lb82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb468: Bound 251720655 8:= cert (d:= qgv) (bc lb230 (bc lb231 (bc lb222 (bc lb224 (bc lb226 (bc lb227 (bc lb102 (bc lb109 (bn))))))))) (by decide +kernel)
lemma lb482: Bound 0x2e02ebae 8:=
  moveLB xs97 lb468 (by decide +kernel)
def xs188: List (ℕ × ℕ):= [(30,35),(30,32),(24,29),(24,26),(18,23),(18,20),(12,17),(12,14),(6,11),(6,8),(0,5),(0,2)]
abbrev qgx: SearchData:= mkD 453097179 8 [(453095451,7),(453097152,7),(452986587,7),(184595147,7),(436315802,7),(318844947,6),(419532825,6),(YN126,6)] INPUTS
def xs113: List (ℕ × ℕ):= [(23,34),(5,31),(5,29),(5,32),(5,17),(5,33),(5,11),(5,30),(4,19),(4,28),(4,20),(4,16),(4,21),(4,10),(4,18),(2,13),(2,27),(2,8),(2,12),(2,3),(2,7),(2,24),(0,1),(0,25),(0,26),(0,14),(0,15),(0,9),(0,6)]
lemma lb252: Bound 0x1b01b01b 6:=
  moveLB xs113 lb197 (by decide +kernel)
def xs10: List (ℕ × ℕ):= [(23,31),(23,29),(23,34),(19,25),(19,28),(19,22),(17,33),(13,27),(13,16),(13,21),(11,30),(9,12),(7,24),(7,10),(7,18),(5,32),(3,14),(1,26),(1,4),(1,20),(0,8)]
abbrev qfZ: SearchData:= mkD 187478720 6 [(YN49,6),(YN126,6)] INPUTS
def xs43: List (ℕ × ℕ):= [(2,3),(8,9),(14,15),(18,24),(19,25),(20,27),(21,26),(22,28),(23,29),(32,33)]
lemma lb107: Bound 0xb00b2c0 5:=
  moveLB xs43 lb82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb225: Bound 187478720 6:= cert (d:= qfZ) (bc lb85 (bc lb107 (bn))) (by decide +kernel)
lemma lb253: Bound 0x1b01b6c0 6:=
  moveLB xs10 lb225 (by decide +kernel)
abbrev qg3: SearchData:= mkD 452986587 6 [(436209306,6),(318768339,6)] INPUTS
lemma lb123: Bound 0x1a00069a 5:=
  moveLB [(32,34),(30,31),(30,33),(14,16),(12,13),(12,15),(11,29),(11,23),(9,24),(9,19),(8,28),(8,20),(8,10),(8,26),(8,22),(7,27),(7,18),(6,25),(6,21),(2,4),(0,1),(0,3)] lb80 (by decide +kernel)
lemma lb114: Bound 0x130004d3 5:=
  moveLB [(32,34),(32,33),(30,31),(14,16),(14,15),(12,13),(11,29),(11,23),(10,27),(10,20),(9,26),(9,22),(8,28),(8,21),(6,25),(6,18),(6,7),(6,24),(6,19),(2,4),(2,3),(0,1)] lb80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb251: Bound 452986587 6:= cert (d:= qg3) (bc lb123 (bc lb114 (bn))) (by decide +kernel)
lemma lb115: Bound 0x13013013 5:=
  moveLB [(32,34),(32,33),(30,31),(11,29),(11,23),(11,17),(8,28),(8,21),(8,14),(8,10),(8,27),(8,20),(8,16),(8,9),(8,26),(8,22),(8,15),(7,24),(7,19),(7,12),(6,25),(6,18),(6,13),(2,4),(2,3),(0,1)] lb80 (by decide +kernel)
lemma lb121: Bound 0x19019019 5:=
  moveLB [(31,34),(31,32),(31,33),(23,29),(21,25),(21,22),(21,26),(19,28),(19,20),(19,27),(18,24),(13,16),(13,14),(13,15),(5,11),(3,7),(3,4),(3,8),(1,10),(1,2),(1,9),(0,6)] lb82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb471: Bound 453097179 8:= cert (d:= qgx) (bc lb252 (bc lb253 (bc lb251 (bc lb224 (bc lb247 (bc lb115 (bc lb121 (bc lb107 (bn))))))))) (by decide +kernel)
lemma lb491: Bound 0x3a03aeba 8:=
  moveLB xs188 lb471 (by decide +kernel)
lemma lb492: Bound 0x3c03cf3c 8:=
  moveLB [(30,35),(30,31),(30,32),(24,29),(24,25),(24,26),(18,23),(18,19),(18,20),(12,17),(12,13),(12,14),(4,10),(3,9),(2,6),(2,5),(2,7),(0,11),(0,1),(0,8)] lb471 (by decide +kernel)
abbrev qgI: SearchData:= mkD 906194358 7 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb487: Bound 906194358 7:= cert (d:= qgI) (bn) (by decide +kernel)
abbrev qgB: SearchData:= mkD 503441310 7 [(YN39,7),(436315802,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb475: Bound 503441310 7:= cert (d:= qgB) (bc lb227 (bc lb247 (bn))) (by decide +kernel)
abbrev qge: SearchData:= mkD 323826899 7 [(323826880,7),(318768339,6)] INPUTS
lemma lb237: Bound 0x134d34c0 6:=
  moveLB [(33,34),(30,31),(11,29),(11,17),(11,23),(10,27),(10,16),(10,21),(9,28),(9,15),(9,22),(8,26),(8,14),(8,20),(7,24),(7,13),(7,18),(6,25),(6,12),(6,19),(3,4),(0,1)] lb225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb422: Bound 323826899 7:= cert (d:= qge) (bc lb237 (bc lb114 (bn))) (by decide +kernel)
lemma lb435: Bound 0x3e03e03e 7:=
  moveLB [(24,29),(24,35),(24,30),(18,27),(18,23),(18,33),(15,22),(12,28),(12,17),(12,34),(10,14),(9,20),(6,26),(6,11),(6,32),(4,13),(3,19),(2,7),(0,25),(0,5),(0,31)] lb422 (by decide +kernel)
lemma lb436: Bound 0x3e03ef80 7:=
  moveLB [(24,29),(24,35),(24,30),(18,27),(18,23),(18,33),(15,22),(12,28),(12,17),(12,34),(10,13),(9,19),(6,25),(6,11),(6,31),(4,14),(3,20),(1,8),(0,26),(0,5),(0,32)] lb422 (by decide +kernel)
abbrev qgg: SearchData:= mkD 520095711 7 [(452986587,7),(YN40,6)] INPUTS
abbrev qfJ: SearchData:= mkD 117440967 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb101: Bound 117440967 5:= cert (d:= qfJ) (bn) (by decide +kernel)
lemma lb110: Bound 0xe00038e 5:=
  moveLB xs32 lb101 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb425: Bound 520095711 7:= cert (d:= qgg) (bc lb251 (bc lb110 (bn))) (by decide +kernel)
lemma lb434: Bound 0x3e000fbe 7:=
  moveLB [(30,33),(30,35),(24,27),(24,29),(18,21),(18,23),(12,15),(12,17),(6,9),(6,11),(0,3),(0,5)] lb425 (by decide +kernel)
def xs38: List (ℕ × ℕ):= [(30,35),(30,34),(30,33),(24,29),(24,28),(24,27),(18,23),(18,22),(18,21),(12,17),(12,16),(12,15),(6,11),(6,10),(6,9),(0,5),(0,4),(0,3)]
lemma lb262: Bound 0x260269a6 6:=
  moveLB xs38 lb222 (by decide +kernel)
def xs123: List (ℕ × ℕ):= [(30,35),(30,34),(30,32),(21,27),(20,24),(20,23),(20,28),(19,25),(18,29),(18,22),(18,26),(12,17),(12,16),(12,14),(6,11),(6,10),(6,8),(0,5),(0,4),(0,2)]
lemma lb269: Bound 0x2a02aaaa 6:=
  moveLB xs123 lb198 (by decide +kernel)
def xs124: List (ℕ × ℕ):= [(30,35),(30,34),(30,31),(30,32),(21,27),(18,29),(18,22),(18,25),(18,20),(18,24),(18,23),(18,28),(18,19),(18,26),(12,17),(12,16),(12,13),(12,14),(3,9),(0,11),(0,4),(0,7),(0,2),(0,6),(0,5),(0,10),(0,1),(0,8)]
lemma lb272: Bound 0x2c02cb2c 6:=
  moveLB xs124 lb198 (by decide +kernel)
lemma lb256: Bound 0x1c01c71c 6:=
  moveLB [(31,33),(31,32),(31,34),(13,15),(13,14),(13,16),(5,11),(5,29),(5,23),(4,7),(4,27),(4,20),(3,8),(3,28),(3,19),(2,10),(2,25),(2,21),(1,9),(1,26),(1,22),(0,6),(0,24),(0,18)] lb199 (by decide +kernel)
lemma lb275: Bound 0x2e02e02e 6:=
  moveLB [(9,11),(9,35),(9,34),(9,22),(9,20),(9,14),(9,15),(8,17),(8,33),(8,10),(8,23),(8,32),(8,16),(8,21),(3,7),(3,29),(3,30),(3,4),(3,19),(3,26),(3,12),(2,13),(2,27),(2,6),(2,5),(2,31),(2,28),(2,18),(0,1),(0,25),(0,24)] lb197 (by decide +kernel)
lemma lb297: Bound 0x3a03a03a 6:=
  moveLB [(10,23),(10,34),(10,20),(10,16),(10,21),(9,11),(9,35),(9,32),(9,14),(9,15),(8,17),(8,33),(4,19),(4,28),(4,18),(2,13),(2,27),(2,6),(2,5),(2,31),(2,26),(2,12),(2,3),(2,7),(2,29),(2,30),(0,1),(0,25),(0,24)] lb197 (by decide +kernel)
lemma lb300: Bound 0x3c03c03c 6:=
  moveLB [(9,17),(9,33),(9,13),(9,27),(9,16),(9,21),(9,14),(8,11),(8,35),(8,31),(8,25),(8,28),(8,22),(8,20),(7,29),(7,34),(7,19),(7,26),(7,10),(7,23),(7,32),(3,12),(1,24),(1,4),(1,18),(1,2),(1,6),(1,5),(1,30)] lb225 (by decide +kernel)
lemma lb276: Bound 0x2e02eb80 6:=
  moveLB [(7,29),(7,30),(7,10),(7,23),(7,31),(7,28),(7,18),(6,11),(6,35),(6,34),(6,22),(6,19),(6,25),(6,24),(2,14),(2,15),(2,3),(1,26),(1,12),(1,9),(1,5),(1,32),(1,16),(1,21),(0,8),(0,17),(0,33),(0,4),(0,20),(0,13),(0,27)] lb197 (by decide +kernel)
lemma lb298: Bound 0x3a03ae80 6:=
  moveLB [(19,25),(19,28),(19,22),(13,27),(13,16),(13,21),(5,30),(5,8),(3,12),(3,9),(3,17),(3,33),(3,14),(1,24),(1,10),(1,23),(1,31),(1,26),(1,4),(1,18),(1,7),(1,29),(1,34),(1,20),(0,6),(0,11),(0,35),(0,32),(0,2)] lb225 (by decide +kernel)
lemma lb301: Bound 0x3c03cf00 6:=
  moveLB [(10,23),(10,34),(10,19),(10,28),(10,18),(7,29),(7,30),(6,11),(6,35),(6,31),(6,25),(6,24),(4,20),(4,16),(4,21),(2,14),(2,15),(2,3),(0,8),(0,17),(0,33),(0,1),(0,26),(0,12),(0,9),(0,5),(0,32),(0,13),(0,27)] lb197 (by decide +kernel)
lemma lb289: Bound 0x36000db6 6:=
  moveLB [(15,16),(15,22),(15,18),(15,24),(15,29),(15,35),(15,33),(12,28),(12,23),(12,30),(12,27),(12,17),(12,34),(12,21),(6,26),(6,11),(6,32),(6,9),(6,14),(6,10),(6,20),(2,7),(0,25),(0,5),(0,31),(0,3),(0,13),(0,4),(0,19)] lb222 (by decide +kernel)
lemma lb296: Bound 0x3a000eba 6:=
  moveLB [(30,33),(30,35),(30,32),(24,27),(24,29),(24,26),(18,21),(18,23),(18,20),(12,15),(12,17),(12,14),(6,9),(6,11),(6,8),(0,3),(0,5),(0,2)] lb251 (by decide +kernel)
lemma lb299: Bound 0x3c000f3c 6:=
  moveLB [(30,33),(30,35),(30,31),(30,32),(24,27),(24,29),(24,25),(24,26),(18,21),(18,23),(18,19),(18,20),(12,15),(12,17),(12,13),(12,14),(4,10),(0,9),(0,5),(0,7),(0,2),(0,6),(0,3),(0,11),(0,1),(0,8)] lb251 (by decide +kernel)
def xs16: List (ℕ × ℕ):= [(17,34),(17,23),(17,30),(17,29),(17,33),(15,16),(15,22),(15,18),(15,24),(15,27),(12,28),(12,21),(11,32),(6,26),(6,9),(6,14),(6,10),(6,20),(5,31),(2,7),(0,25),(0,3),(0,13),(0,4),(0,19)]
lemma lb260: Bound 0x1e00079e 6:=
  moveLB xs16 lb222 (by decide +kernel)
lemma lb134: Bound 0x26026026 5:=
  moveLB [(30,31),(30,35),(30,34),(30,33),(8,26),(8,20),(8,14),(6,25),(6,23),(6,16),(6,9),(6,24),(6,19),(6,17),(6,10),(6,27),(6,18),(6,13),(6,11),(6,28),(6,21),(6,12),(6,7),(6,29),(6,22),(6,15),(0,1),(0,5),(0,4),(0,3)] lb80 (by decide +kernel)
lemma lb143: Bound 0x32032032 5:=
  moveLB [(32,34),(30,31),(30,35),(30,33),(11,27),(11,18),(11,13),(10,26),(10,22),(10,14),(9,24),(9,19),(9,17),(8,28),(8,20),(8,16),(7,29),(7,21),(7,12),(6,25),(6,23),(6,15),(2,4),(0,1),(0,5),(0,3)] lb80 (by decide +kernel)
lemma lb140: Bound 0x2c02c02c 5:=
  moveLB [(30,35),(30,34),(30,31),(30,32),(30,33),(19,26),(19,21),(19,24),(19,23),(19,28),(18,29),(18,22),(18,25),(18,20),(18,27),(12,17),(12,16),(12,13),(12,14),(12,15),(1,8),(1,3),(1,6),(1,5),(1,10),(0,11),(0,4),(0,7),(0,2),(0,9)] lb82 (by decide +kernel)
lemma lb149: Bound 0x38038038 5:=
  moveLB [(31,34),(30,35),(30,32),(30,33),(22,25),(21,24),(21,23),(21,26),(19,28),(18,29),(18,20),(18,27),(13,16),(12,17),(12,14),(12,15),(4,7),(3,6),(3,5),(3,8),(1,10),(0,11),(0,2),(0,9)] lb82 (by decide +kernel)
lemma lb135: Bound 0x26026980 5:=
  moveLB [(30,32),(30,31),(30,35),(30,34),(30,33),(0,8),(0,25),(0,23),(0,16),(0,3),(0,6),(0,26),(0,19),(0,17),(0,4),(0,9),(0,24),(0,20),(0,13),(0,5),(0,10),(0,27),(0,18),(0,14),(0,1),(0,11),(0,28),(0,21),(0,12),(0,2),(0,7),(0,29),(0,22),(0,15)] lb80 (by decide +kernel)
lemma lb138: Bound 0x2a02aa80 5:=
  moveLB [(30,35),(30,34),(30,32),(30,33),(19,25),(18,29),(18,22),(18,26),(18,21),(18,24),(18,23),(18,28),(18,20),(18,27),(12,17),(12,16),(12,14),(12,15),(6,11),(6,10),(6,8),(6,9),(0,5),(0,4),(0,2),(0,3)] lb82 (by decide +kernel)
lemma lb147: Bound 0x34034d00 5:=
  moveLB [(30,32),(30,34),(30,31),(30,35),(30,33),(0,8),(0,28),(0,19),(0,17),(0,3),(0,6),(0,26),(0,22),(0,13),(0,5),(0,9),(0,24),(0,20),(0,16),(0,1),(0,11),(0,27),(0,18),(0,14),(0,4),(0,7),(0,29),(0,21),(0,12),(0,2),(0,10),(0,25),(0,23),(0,15)] lb80 (by decide +kernel)
lemma lb150: Bound 0x38038e00 5:=
  moveLB [(31,34),(30,35),(30,32),(30,33),(22,25),(21,24),(21,23),(21,26),(19,28),(18,29),(18,20),(18,27),(13,16),(12,17),(12,14),(12,15),(7,10),(6,11),(6,8),(6,9),(1,4),(0,5),(0,2),(0,3)] lb82 (by decide +kernel)
lemma lb133: Bound 0x260009a6 5:=
  moveLB xs38 lb101 (by decide +kernel)
lemma lb142: Bound 0x32000cb2 5:=
  moveLB [(32,34),(30,31),(30,35),(30,33),(14,16),(12,13),(12,17),(12,15),(8,28),(8,20),(8,10),(8,26),(8,22),(6,25),(6,23),(6,9),(6,24),(6,19),(6,11),(6,27),(6,18),(6,7),(6,29),(6,21),(2,4),(0,1),(0,5),(0,3)] lb80 (by decide +kernel)
lemma lb146: Bound 0x34000d34 5:=
  moveLB [(30,32),(30,34),(30,31),(30,35),(30,33),(12,14),(12,16),(12,13),(12,17),(12,15),(1,11),(1,27),(1,18),(1,2),(1,10),(1,25),(1,23),(1,3),(1,6),(1,26),(1,22),(0,8),(0,28),(0,19),(0,5),(0,9),(0,24),(0,20),(0,4),(0,7),(0,29),(0,21)] lb80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmw541: ∀ t ∈ qhn.lanes,StockBound t.1 INPUTS (t.2-1):= (bc lb482 (bc lb491 (bc lb492 (bc lb487 (bc lb475 (bc lb435 (bc lb436 (bc lb434 (bc lb262 (bc lb269 (bc lb272 (bc lb227 (bc lb247 (bc lb256 (bc lb275 (bc lb297 (bc lb300 (bc lb276 (bc lb298 (bc lb301 (bc lb289 (bc lb296 (bc lb299 (bc lb260 (bc lb134 (bc lb143 (bc lb140 (bc lb149 (bc lb135 (bc lb138 (bc lb147 (bc lb150 (bc lb133 (bc lb142 (bc lb146 (bc lb110 (bn)))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7g: StockBound YN60 qaI 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7f: StockBound YN129 qaI 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7e: StockBound YN130 qaI 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7i: StockBound 637689856 qaI 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7h: StockBound 637534246 qaI 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7j: StockBound YN56 qaI 7:= Yz [(YN60,4),(YN129,4),(YN130,4),(637689856,5),(637534246,5)] (bc q7g (bc q7f (bc q7e (bc q7i (bc q7h (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcR: RootFree YN1 qaI 10 qaI:= projectRoot (D:= YN56) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7j
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7o: StockBound YN105 qaJ 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7n: StockBound YN56 qaJ 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7l: StockBound YN60 qaJ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7k: StockBound YN130 qaJ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7m: StockBound 604129536 qaJ 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7p: StockBound YN55 qaJ 8:= Yz [(YN105,7),(YN56,7),(YN60,4),(YN130,4),(604129536,5)] (bc q7o (bc q7n (bc q7l (bc q7k (bc q7m (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcS: RootFree YN1 qaJ 10 qaJ:= projectRoot (D:= YN55) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7p
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcD: StockBound YN128 qaK 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcT: RootFree YN1 qaK 10 qaK:= projectRoot (D:= YN128) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcE: StockBound YN128 qaM 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcU: RootFree YN1 qaM 10 qaM:= projectRoot (D:= YN128) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcE
abbrev qaP: SearchData:= {qhn with inputs:= qaO}
abbrev b38: Nat:= 0x41041000000000000041040000000000000001000000000
def w541_0: W:= ⟨62,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,b38,0,b38⟩
abbrev b42: Nat:= 0x41041000000000001041000000000000040000000
def w541_1: W:= ⟨3968,0xfffffffc0000000,0x300c0300c0300c0300c0300c,0xfcff3fcc0000000,0x300c0300cfcff3fcc0c0300c,b42,0,b42⟩
abbrev b49: Nat:= 0x41041000000000000041041000000000000000000040000000000
def w541_2: W:= ⟨0x3e000,0x3ff000000000000000,0x3c0f03c0f03c0f03c0f03c0f0,0x30f000000000000000,0x3c0f03c30f3c0f03c0f03c0f0,b49,0,b49⟩
def w541_3: W:= ⟨0x3e000000,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,0,0,0⟩
abbrev b60: Nat:= 0x1000041000041000001000040001000040001000000000001000
def w541_4: W:= ⟨0x2002082,0xffc000000000000003ff,0x501405014050140501405014,0xfac000000000000003eb,0x5014fac140501405014053eb,b60,0,b60⟩
abbrev b67: Nat:= 0x40040040040040000040001000040001000040000000000040
def w541_5: W:= ⟨0x4004104,0x3ff0000000000ffc0000000,0x842108421084210842108421,0x3de0000000000f780000000,0x87de0842108421f782108421,b67,0,b67⟩
abbrev b72: Nat:= 0x1041001001000041000001000000000000000001000000040000
def w541_6: W:= ⟨0x8008208,0x3ff00000ffc00,0x5014050140501405014050140,0x2bf00000afc00,0x5014050140502bf50140afd40,b72,0,b72⟩
abbrev b79: Nat:= 0x40001000041001001000000000040001000041041000000000001
def w541_7: W:= ⟨0x10010410,0xffc0000000000000000000000,0x2288a2288a2288a2288a2288a,0xdd40000000000000000000000,0xdd48a2288a2288a2288a2288a,b79,0,b79⟩
def qfl: St:= ⟨0,0x8a18618618618618618a18618618618618a28a1861861862860820,[w541_0,w541_1,w541_2,w541_3,w541_4,w541_5,w541_6,w541_7]⟩
abbrev b11: Nat:= YN17
abbrev b88: Nat:= YN134
abbrev qhj (k: ℕ) (s: St): Bool:= !noptF YN24 YN78 YN79 b11 b88 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
lemma qeo: qhj 10 qfl = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcV: RootFree YN1 qaO 10 qaO:= oneCert (d:= qaP) (state:= qfl) (liftL (A:= qaO) cmw541 (by decide +kernel)) (by decide +kernel) rfl qeo
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7s: StockBound 805502976 qaQ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7r: StockBound 805306416 qaQ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7q: StockBound YN48 qaQ 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7u: StockBound 939753472 qaQ 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7t: StockBound 939524152 qaQ 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7v: StockBound YN58 qaQ 7:= Yz [(805502976,4),(805306416,4),(YN48,4),(939753472,5),(939524152,5)] (bc q7s (bc q7r (bc q7q (bc q7u (bc q7t (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcW: RootFree YN1 qaQ 10 qaQ:= projectRoot (D:= YN58) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7v
abbrev Yg16:List (Nat × Nat):= [(436315802,7),(839065650,6),(469878556,7),(872631552,6)]
abbrev Yl16:List (Nat × Nat):= [(YN127,7),(YN58,7)]
abbrev Yd16: SearchData:= mkD YN1 10 (Yg16++Yl16) qaR
def YK9 (a b c : Nat): W:= ⟨0x3e,0x3fffffff,0xc0300c0300c0300c0300c03,0x3fcff3fc,0xc0300c0300c0300ffcff3fc,a,b,c⟩
def YK10 (a b c : Nat): W:= ⟨0xf80,0xfffffffc0000000,0x300c0300c0300c0300c0300c,0xfcff3fcc0000000,0x300c0300cfcff3fcc0c0300c,a,b,c⟩
def YK11 (a b c : Nat): W:= ⟨0x3e000000,0xfffffffc00000000000000000,0xc0300c0300c0300c0300c0300,0x3fcff3fc00000000000000000,0x3fcff3ff00c0300c0300c0300,a,b,c⟩
def YK12 (a b c : Nat): W:= ⟨0x2002082,0xffc000000000000003ff,0x501405014050140501405014,0xfac000000000000003eb,0x5014fac140501405014053eb,a,b,c⟩
def YK13 (a b c : Nat): W:= ⟨0x4004104,0x3ff0000000000ffc0000000,0x842108421084210842108421,0x3de0000000000f780000000,0x87de0842108421f782108421,a,b,c⟩
def YK14 (a b c : Nat): W:= ⟨0x8008208,0x3ff00000ffc00,0x5014050140501405014050140,0x2bf00000afc00,0x5014050140502bf50140afd40,a,b,c⟩
def YK15 (a b c : Nat): W:= ⟨0x20020820,0x3ffffc00003ff00000,0x8020080200802008020080200,0x1ff7fc00001ff00000,0x80200801ff7fe00801ff80200,a,b,c⟩
def uwqcX: List W:= [YK9 0x1040000 0 0x1040000,YK10 YN113 0 YN113,YK11 0 0 0,YK12 0x41041000 0 0x41041000,YK13 0x41000041 0 0x41000041,YK14 0x40040 0 0x40040,YK15 0x1001 0 0x1001]
def usqcX : St := ⟨0,0x8e3923923-sumC uwqcX,uwqcX⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y16n0: StockBound YN127 qaR 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y16n1: StockBound YN58 qaR 6:= Yb (by decide +kernel)
def upqcX:Nat := YN17
def uqqcX:Nat := 0x820820820
abbrev ufqcX (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqcX uqqcX k s.ls s.pz s.ws
abbrev ugqcX := kidsL YN1 upqcX uqqcX 9 usqcX
set_option maxRecDepth 100000 in
lemma ugqcXp0 : (ugqcX.take 1).all (ufqcX 9) = true := by decide +kernel
abbrev ugqcXp1g := (((ugqcX.drop 1).take 1).flatMap (kidsL YN1 upqcX uqqcX 8))
set_option maxRecDepth 100000 in
lemma ugqcXp1gp0 : (ugqcXp1g.take 10).all (ufqcX 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp1gp1 : (ugqcXp1g.drop 10).all (ufqcX 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp1 : ((ugqcX.drop 1).take 1).all (ufqcX 9) = true := splitStep YN1 YN19 YN20 upqcX uqqcX 6 ((ugqcX.drop 1).take 1) (by decide +kernel) (af ugqcXp1g (ufqcX 8) 10 ugqcXp1gp0 (ugqcXp1gp1))
set_option maxRecDepth 100000 in
lemma ugqcXp2 : ((ugqcX.drop 2).take 2).all (ufqcX 9) = true := by decide +kernel
abbrev ugqcXp3g := (((ugqcX.drop 4).take 1).flatMap (kidsL YN1 upqcX uqqcX 8))
set_option maxRecDepth 100000 in
lemma ugqcXp3gp0 : (ugqcXp3g.take 4).all (ufqcX 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp3gp1 : ((ugqcXp3g.drop 4).take 10).all (ufqcX 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp3gp2 : (ugqcXp3g.drop 14).all (ufqcX 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp3 : ((ugqcX.drop 4).take 1).all (ufqcX 9) = true := splitStep YN1 YN19 YN20 upqcX uqqcX 6 ((ugqcX.drop 4).take 1) (by decide +kernel) (af ugqcXp3g (ufqcX 8) 4 ugqcXp3gp0 (an ugqcXp3g (ufqcX 8) 4 10 ugqcXp3gp1 (ugqcXp3gp2)))
set_option maxRecDepth 100000 in
lemma ugqcXp4 : ((ugqcX.drop 5).take 6).all (ufqcX 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp5 : ((ugqcX.drop 11).take 3).all (ufqcX 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp6 : ((ugqcX.drop 14).take 4).all (ufqcX 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcXp7 : (ugqcX.drop 18).all (ufqcX 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqcX : ufqcX 10 usqcX = true := foldK YN1 YN19 YN20 upqcX uqqcX 7 usqcX (by decide +kernel) (af ugqcX (ufqcX 9) 1 ugqcXp0 (an ugqcX (ufqcX 9) 1 1 ugqcXp1 (an ugqcX (ufqcX 9) 2 2 ugqcXp2 (an ugqcX (ufqcX 9) 4 1 ugqcXp3 (an ugqcX (ufqcX 9) 5 6 ugqcXp4 (an ugqcX (ufqcX 9) 11 3 ugqcXp5 (an ugqcX (ufqcX 9) 14 4 ugqcXp6 (ugqcXp7))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcX : RootFree YN1 qaR 10 qaR := oneCert (d := Yd16) (state := usqcX) (Yu (L:= Yg16) (R:= Yl16) (liftL (A:= qaR) (bc lb247 (bc lb143 (bc lb256 (bc lb147 (bn))))) (by decide +kernel)) (bc Y16n0 (bc Y16n1 (bn)))) (by decide +kernel) rfl stepqcX
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7F: StockBound YN127 qaT 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7C: StockBound 805309440 qaT 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7B: StockBound YN61 qaT 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7D: StockBound 402753024 qaT 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7E: StockBound 939527680 qaT 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7G: StockBound 1006882560 qaT 8:= Yz [(YN127,7),(805309440,4),(YN61,4),(402753024,5),(939527680,5)] (bc q7F (bc q7C (bc q7B (bc q7D (bc q7E (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcY: RootFree YN1 qaT 10 qaT:= projectRoot (D:= 1006882560) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7G
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7L: StockBound YN58 qaU 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7I: StockBound 805306416 qaU 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7H: StockBound YN48 qaU 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7J: StockBound 402751512 qaU 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7K: StockBound 939524152 qaU 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7M: StockBound 973316154 qaU 8:= Yz [(YN58,7),(805306416,4),(YN48,4),(402751512,5),(939524152,5)] (bc q7L (bc q7I (bc q7H (bc q7J (bc q7K (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcZ: RootFree YN1 qaU 10 qaU:= projectRoot (D:= 973316154) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7M
abbrev Yg17:List (Nat × Nat):= [(838864050,6),(872418612,6)]
abbrev Yl17:List (Nat × Nat):= [(YN58,7),(503318430,8),(YN127,7),(905973174,8)]
abbrev Yd17: SearchData:= mkD YN1 10 (Yg17++Yl17) qaV
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n0: StockBound YN58 qaV 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n1: StockBound YN61 qaV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n2: StockBound YN48 qaV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n3: StockBound 469763840 qaV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n4: StockBound 436207642 qaV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n5: StockBound 469763868 qaV 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n6: StockBound 503318430 qaV 7:= Yz [(YN61,4),(YN48,4),(469763840,5),(436207642,5),(469763868,6)] (bc Y17n1 (bc Y17n2 (bc Y17n3 (bc Y17n4 (bc Y17n5 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n7: StockBound YN127 qaV 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n8: StockBound 805309440 qaV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n9: StockBound 805306416 qaV 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n10: StockBound 872418560 qaV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n11: StockBound 838860850 qaV 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y17n12: StockBound 905973174 qaV 7:= Yz [(805309440,4),(805306416,4),(872418560,5),(838860850,5),(872418612,6)] (bc Y17n8 (bc Y17n9 (bc Y17n10 (bc Y17n11 (bc (carry (B:= INPUTS) (by decide +kernel) lb146) (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd0: RootFree YN1 qaV 10 qaV:= singleCompact (d:= Yd17) (Yu (L:= Yg17) (R:= Yl17) (liftL (A:= qaV) (bc lb142 (bc lb146 (bn))) (by decide +kernel)) (bc Y17n0 (bc Y17n6 (bc Y17n7 (bc Y17n12 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7P: StockBound YN61 qaX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7O: StockBound YN48 qaX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7N: StockBound 167772800 qaX 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7R: StockBound 436209280 qaX 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7Q: StockBound 436207642 qaX 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7S: StockBound 436209306 qaX 7:= Yz [(YN61,4),(YN48,4),(167772800,4),(436209280,5),(436207642,5)] (bc q7P (bc q7O (bc q7N (bc q7R (bc q7Q (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd1: RootFree YN1 qaX 10 qaX:= projectRoot (D:= 436209306) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7S
abbrev Yg18:List (Nat × Nat):= [(YN58,6),(973319866,9),(1006882620,9),(YN127,6)]
abbrev Yl18:List (Nat × Nat):= [(YN39,8),(59294,7)]
abbrev Yd18: SearchData:= mkD YN1 10 (Yg18++Yl18) qaY
def YK16 (a b c : Nat): W:= ⟨0x10010410,0xffc0000000000000000000000,0x2288a2288a2288a2288a2288a,0xdd40000000000000000000000,0xdd48a2288a2288a2288a2288a,a,b,c⟩
def uwqd2: List W:= [YK9 0x40000 0 0x40000,YK10 1 0 1,YK11 0x40000000 0 0x40000000,YK12 0x41001 0 0x41001,YK13 0x40041 0 0x40041,YK16 0x1000000 0 0x1000000,YK15 0x41000000 0 0x41000000]
def usqd2 : St := ⟨0,0x8e2921864-sumC uwqd2,uwqd2⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y18n0: StockBound YN39 qaY 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y18n1: StockBound 59294 qaY 6:= Yb (by decide +kernel)
def upqd2:Nat := YN17
def uqqd2:Nat := 0x820820820
abbrev ufqd2 (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqd2 uqqd2 k s.ls s.pz s.ws
abbrev ugqd2 := kidsL YN1 upqd2 uqqd2 9 usqd2
set_option maxRecDepth 100000 in
lemma ugqd2p0 : (ugqd2.take 8).all (ufqd2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqd2p1 : (ugqd2.drop 8).all (ufqd2 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqd2 : ufqd2 10 usqd2 = true := foldK YN1 YN19 YN20 upqd2 uqqd2 7 usqd2 (by decide +kernel) (af ugqd2 (ufqd2 9) 8 ugqd2p0 (ugqd2p1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd2 : RootFree YN1 qaY 10 qaY := oneCert (d := Yd18) (state := usqd2) (Yu (L:= Yg18) (R:= Yl18) (liftL (A:= qaY) (bc lb149 (bc lb491 (bc lb492 (bc lb150 (bn))))) (by decide +kernel)) (bc Y18n0 (bc Y18n1 (bn)))) (by decide +kernel) rfl stepqd2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcF: StockBound YN40 qb0 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd3: RootFree YN1 qb0 10 qb0:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcF
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcG: StockBound YN40 qb2 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd4: RootFree YN1 qb2 10 qb2:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcG
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7X: StockBound 469763868 qb4 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7W: StockBound 436209306 qb4 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7V: StockBound YN61 qb4 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7U: StockBound YN48 qb4 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7T: StockBound 201326604 qb4 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7Y: StockBound 503318430 qb4 8:= Yz [(469763868,7),(436209306,7),(YN61,4),(YN48,4),(201326604,4)] (bc q7X (bc q7W (bc q7V (bc q7U (bc q7T (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd5: RootFree YN1 qb4 10 qb4:= projectRoot (D:= 503318430) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q7Y
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcH: StockBound YN40 qb5 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd6: RootFree YN1 qb5 10 qb5:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7Z: StockBound YN57 qb7 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q83: StockBound 771940398 qb7 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q80: StockBound YN39 qb7 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q81: StockBound YN55 qb7 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q82: StockBound 738380588 qb7 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q84: StockBound YN54 qb7 9:= Yz [(YN57,7),(771940398,8),(YN39,8),(YN55,8),(738380588,8)] (bc q7Z (bc q83 (bc q80 (bc q81 (bc q82 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd7: RootFree YN1 qb7 10 qb7:= projectRoot (D:= YN54) (q:= 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcI: StockBound YN40 qb8 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd8: RootFree YN1 qb8 10 qb8:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q89: StockBound YN57 qba 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q86: StockBound YN129 qba 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q85: StockBound 201326604 qba 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q87: StockBound 201375756 qba 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q88: StockBound 738197548 qba 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8a: StockBound 771940398 qba 8:= Yz [(YN57,7),(YN129,4),(201326604,4),(201375756,5),(738197548,5)] (bc q89 (bc q86 (bc q85 (bc q87 (bc q88 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qd9: RootFree YN1 qba 10 qba:= projectRoot (D:= 771940398) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q8a
abbrev Yg20:List (Nat × Nat):= [(YN54,9),(YN39,7)]
abbrev Yl20:List (Nat × Nat):= [(YN57,7),(YN60,4),(2470,5),(201326604,4),(YN129,4)]
abbrev Yd20: SearchData:= mkD YN1 10 (Yg20++Yl20) qbb
def YK17 (a b c : Nat): W:= ⟨0x3e000,0x3ff000000000000000,0x3c0f03c0f03c0f03c0f03c0f0,0x30f000000000000000,0x3c0f03c30f3c0f03c0f03c0f0,a,b,c⟩
def uwqda: List W:= [YK9 0x40000 0 0x40000,YK10 0x1040041000 0 0x1040041000,YK17 0x1041000000 0 0x1041000000,YK11 0x1000000 0 0x1000000,YK12 0x1040041000 0 0x1040041000,YK14 0x1001040000 0 0x1001040000,YK16 0x1041041041 0 0x1041041041,YK15 YN113 0 YN113]
def usqda : St := ⟨0,0x269a59a38e1-sumC uwqda,uwqda⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y20n0: StockBound YN57 qbb 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y20n1: StockBound YN60 qbb 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y20n2: StockBound 2470 qbb 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y20n3: StockBound 201326604 qbb 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y20n4: StockBound YN129 qbb 3:= Yb (by decide +kernel)
def upqda:Nat := YN17
def uqqda:Nat := 0x20820820820
abbrev ufqda (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqda uqqda k s.ls s.pz s.ws
abbrev ugqda := kidsL YN1 upqda uqqda 9 usqda
set_option maxRecDepth 100000 in
lemma ugqdap0 : (ugqda.take 9).all (ufqda 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdap1 : ((ugqda.drop 9).take 4).all (ufqda 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdap2 : ((ugqda.drop 13).take 6).all (ufqda 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdap3 : ((ugqda.drop 19).take 4).all (ufqda 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdap4 : (ugqda.drop 23).all (ufqda 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqda : ufqda 10 usqda = true := foldK YN1 YN19 YN20 upqda uqqda 7 usqda (by decide +kernel) (af ugqda (ufqda 9) 9 ugqdap0 (an ugqda (ufqda 9) 9 4 ugqdap1 (an ugqda (ufqda 9) 13 6 ugqdap2 (an ugqda (ufqda 9) 19 4 ugqdap3 (ugqdap4)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qda : RootFree YN1 qbb 10 qbb := oneCert (d := Yd20) (state := usqda) (Yu (L:= Yg20) (R:= Yl20) (liftL (A:= qbb) (bc lb482 (bc lb227 (bn))) (by decide +kernel)) (bc Y20n0 (bc Y20n1 (bc Y20n2 (bc Y20n3 (bc Y20n4 (bn))))))) (by decide +kernel) rfl stepqda
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcJ: StockBound YN40 qbd 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdb: RootFree YN1 qbd 10 qbd:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8b: StockBound YN59 qbf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8f: StockBound 771943296 qbf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8c: StockBound YN39 qbf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8d: StockBound YN55 qbf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8e: StockBound 704817834 qbf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8g: StockBound YN54 qbf 9:= Yz [(YN59,7),(771943296,8),(YN39,8),(YN55,8),(704817834,8)] (bc q8b (bc q8f (bc q8c (bc q8d (bc q8e (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdc: RootFree YN1 qbf 10 qbf:= projectRoot (D:= YN54) (q:= 9) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q8g
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8l: StockBound YN59 qbg 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8i: StockBound 570427520 qbg 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8h: StockBound 167772800 qbg 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8j: StockBound 167813760 qbg 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8k: StockBound 704645760 qbg 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q8m: StockBound 771943296 qbg 8:= Yz [(YN59,7),(570427520,4),(167772800,4),(167813760,5),(704645760,5)] (bc q8l (bc q8i (bc q8h (bc q8j (bc q8k (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdd: RootFree YN1 qbg 10 qbg:= projectRoot (D:= 771943296) (q:= 8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) q8m
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcK: StockBound YN40 qbh 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qde: RootFree YN1 qbh 10 qbh:= projectRoot (D:= YN40) (q:= 7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) qcK
abbrev Yg21:List (Nat × Nat):= [(YN54,9),(YN56,6),(YN105,6),(YN39,7)]
abbrev Yl21:List (Nat × Nat):= [(YN59,7),(910,5),(167772800,4),(2470,5),(570427520,4),(570427554,5)]
abbrev Yd21: SearchData:= mkD YN1 10 (Yg21++Yl21) qbj
def uwqdf: List W:= [YK9 0x1001001001000 0 0x1001001001000,YK10 0x40 0 0x40,YK17 0x41041040000000 0 0x41041040000000,YK11 0x40040000000 0 0x40040000000,YK13 0x41001001000000 0 0x41001001000000,YK14 0x41040000001040 0 0x41040000001040,YK16 0x41041041041041 0 0x41041041041041,YK15 0x1040040000 0 0x1040040000]
def usqdf : St := ⟨0,0x9669669638e4921-sumC uwqdf,uwqdf⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n0: StockBound YN59 qbj 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n1: StockBound 910 qbj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n2: StockBound 167772800 qbj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n3: StockBound 2470 qbj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n4: StockBound 570427520 qbj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y21n5: StockBound 570427554 qbj 4:= Yb (by decide +kernel)
def upqdf:Nat := YN17
def uqqdf:Nat := 0x820820820820820
abbrev ufqdf (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqdf uqqdf k s.ls s.pz s.ws
abbrev ugqdf := kidsL YN1 upqdf uqqdf 9 usqdf
set_option maxRecDepth 100000 in
lemma ugqdfp0 : (ugqdf.take 5).all (ufqdf 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdfp1 : ((ugqdf.drop 5).take 7).all (ufqdf 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdfp2 : ((ugqdf.drop 12).take 7).all (ufqdf 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdfp3 : ((ugqdf.drop 19).take 4).all (ufqdf 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdfp4 : (ugqdf.drop 23).all (ufqdf 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdf : ufqdf 10 usqdf = true := foldK YN1 YN19 YN20 upqdf uqqdf 7 usqdf (by decide +kernel) (af ugqdf (ufqdf 9) 5 ugqdfp0 (an ugqdf (ufqdf 9) 5 7 ugqdfp1 (an ugqdf (ufqdf 9) 12 7 ugqdfp2 (an ugqdf (ufqdf 9) 19 4 ugqdfp3 (ugqdfp4)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdf : RootFree YN1 qbj 10 qbj := oneCert (d := Yd21) (state := usqdf) (Yu (L:= Yg21) (R:= Yl21) (liftL (A:= qbj) (bc lb482 (bc lb134 (bc lb135 (bc lb227 (bn))))) (by decide +kernel)) (bc Y21n0 (bc Y21n1 (bc Y21n2 (bc Y21n3 (bc Y21n4 (bc Y21n5 (bn)))))))) (by decide +kernel) rfl stepqdf
abbrev qbm: SearchData:= {qhn with inputs:= qbl}
abbrev pv25:Nat:=0x861861861861861861861861861861861861861861861861860820
abbrev b86: Nat:= 0x40000000000000000040000000000000041040000000001000000
def w541_8: W:= ⟨0x20020820,0x3ffffc00003ff00000,0x8020080200802008020080200,0x1ff7fc00001ff00000,0x80200801ff7fe00801ff80200,b86,0,b86⟩
def qfq: St:= ⟨0,pv25,[w541_0,w541_1,w541_2,w541_4,w541_5,w541_6,w541_7,w541_8]⟩
set_option maxRecDepth 100000 in
lemma qet: qhj 10 qfq = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdg: RootFree YN1 qbl 10 qbl:= oneCert (d:= qbm) (state:= qfq) (liftL (A:= qbl) cmw541 (by decide +kernel)) (by decide +kernel) rfl qet
abbrev Yg22:List (Nat × Nat):= [(973319866,9),(1006882620,9),(YN39,7),(YN105,6),(YN56,6)]
abbrev Yl22:List (Nat × Nat):= [(YN55,8),(805502976,4)]
abbrev Yd22: SearchData:= mkD YN1 10 (Yg22++Yl22) qbn
def uwqdh: List W:= [YK9 0x1000040000 0 0x1000040000,YK10 0x1001000000 0 0x1001000000,YK11 0 0 0,YK12 0x1000000040 0 0x1000000040,YK13 0x1000000001 0 0x1000000001,YK14 0x1041040000 0 0x1041040000,YK16 0x41041000 0 0x41041000,YK15 0x1000 0 0x1000]
def usqdh : St := ⟨0,0x268a4923861-sumC uwqdh,uwqdh⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n0: StockBound YN60 qbn 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n1: StockBound YN130 qbn 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n2: StockBound 604129536 qbn 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n3: StockBound 570564642 qbn 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n4: StockBound YN55 qbn 7:= Yz [(YN60,4),(YN130,4),(604129536,5),(570564642,5),(YN105,6)] (bc Y22n0 (bc Y22n1 (bc Y22n2 (bc Y22n3 (bc (carry (B:= INPUTS) (by decide +kernel) lb135) (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y22n5: StockBound 805502976 qbn 3:= Yb (by decide +kernel)
def upqdh:Nat := YN17
def uqqdh:Nat := 0x20820820820
abbrev ufqdh (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqdh uqqdh k s.ls s.pz s.ws
abbrev ugqdh := kidsL YN1 upqdh uqqdh 9 usqdh
set_option maxRecDepth 100000 in
lemma ugqdhp0 : (ugqdh.take 6).all (ufqdh 9) = true := by decide +kernel
abbrev ugqdhp1g := (((ugqdh.drop 6).take 1).flatMap (kidsL YN1 upqdh uqqdh 8))
set_option maxRecDepth 100000 in
lemma ugqdhp1gp0 : (ugqdhp1g.take 14).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp1gp1 : (ugqdhp1g.drop 14).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp1 : ((ugqdh.drop 6).take 1).all (ufqdh 9) = true := splitStep YN1 YN19 YN20 upqdh uqqdh 6 ((ugqdh.drop 6).take 1) (by decide +kernel) (af ugqdhp1g (ufqdh 8) 14 ugqdhp1gp0 (ugqdhp1gp1))
set_option maxRecDepth 100000 in
lemma ugqdhp2 : ((ugqdh.drop 7).take 2).all (ufqdh 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp3 : ((ugqdh.drop 9).take 4).all (ufqdh 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp4 : ((ugqdh.drop 13).take 4).all (ufqdh 9) = true := by decide +kernel
abbrev ugqdhp5g := (((ugqdh.drop 17).take 1).flatMap (kidsL YN1 upqdh uqqdh 8))
set_option maxRecDepth 100000 in
lemma ugqdhp5gp0 : (ugqdhp5g.take 9).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp5gp1 : ((ugqdhp5g.drop 9).take 7).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp5gp2 : (ugqdhp5g.drop 16).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp5 : ((ugqdh.drop 17).take 1).all (ufqdh 9) = true := splitStep YN1 YN19 YN20 upqdh uqqdh 6 ((ugqdh.drop 17).take 1) (by decide +kernel) (af ugqdhp5g (ufqdh 8) 9 ugqdhp5gp0 (an ugqdhp5g (ufqdh 8) 9 7 ugqdhp5gp1 (ugqdhp5gp2)))
set_option maxRecDepth 100000 in
lemma ugqdhp6 : ((ugqdh.drop 18).take 3).all (ufqdh 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp7 : ((ugqdh.drop 21).take 4).all (ufqdh 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp8 : ((ugqdh.drop 25).take 3).all (ufqdh 9) = true := by decide +kernel
abbrev ugqdhp9g := (((ugqdh.drop 28).take 1).flatMap (kidsL YN1 upqdh uqqdh 8))
set_option maxRecDepth 100000 in
lemma ugqdhp9gp0 : (ugqdhp9g.take 8).all (ufqdh 8) = true := by decide +kernel
abbrev ugqdhp9gp1g := (((ugqdhp9g.drop 8).take 1).flatMap (kidsL YN1 upqdh uqqdh 7))
set_option maxRecDepth 100000 in
lemma ugqdhp9gp1gp0 : (ugqdhp9gp1g.take 13).all (ufqdh 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp9gp1gp1 : (ugqdhp9gp1g.drop 13).all (ufqdh 7) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp9gp1 : ((ugqdhp9g.drop 8).take 1).all (ufqdh 8) = true := splitStep YN1 YN19 YN20 upqdh uqqdh 5 ((ugqdhp9g.drop 8).take 1) (by decide +kernel) (af ugqdhp9gp1g (ufqdh 7) 13 ugqdhp9gp1gp0 (ugqdhp9gp1gp1))
set_option maxRecDepth 100000 in
lemma ugqdhp9gp2 : (ugqdhp9g.drop 9).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp9 : ((ugqdh.drop 28).take 1).all (ufqdh 9) = true := splitStep YN1 YN19 YN20 upqdh uqqdh 6 ((ugqdh.drop 28).take 1) (by decide +kernel) (af ugqdhp9g (ufqdh 8) 8 ugqdhp9gp0 (an ugqdhp9g (ufqdh 8) 8 1 ugqdhp9gp1 (ugqdhp9gp2)))
set_option maxRecDepth 100000 in
lemma ugqdhp10 : ((ugqdh.drop 29).take 12).all (ufqdh 9) = true := by decide +kernel
abbrev ugqdhp11g := (((ugqdh.drop 41).take 1).flatMap (kidsL YN1 upqdh uqqdh 8))
set_option maxRecDepth 100000 in
lemma ugqdhp11gp0 : (ugqdhp11g.take 13).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11gp1 : ((ugqdhp11g.drop 13).take 3).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11gp2 : ((ugqdhp11g.drop 16).take 4).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11gp3 : ((ugqdhp11g.drop 20).take 1).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11gp4 : ((ugqdhp11g.drop 21).take 2).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11gp5 : (ugqdhp11g.drop 23).all (ufqdh 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdhp11 : ((ugqdh.drop 41).take 1).all (ufqdh 9) = true := splitStep YN1 YN19 YN20 upqdh uqqdh 6 ((ugqdh.drop 41).take 1) (by decide +kernel) (af ugqdhp11g (ufqdh 8) 13 ugqdhp11gp0 (an ugqdhp11g (ufqdh 8) 13 3 ugqdhp11gp1 (an ugqdhp11g (ufqdh 8) 16 4 ugqdhp11gp2 (an ugqdhp11g (ufqdh 8) 20 1 ugqdhp11gp3 (an ugqdhp11g (ufqdh 8) 21 2 ugqdhp11gp4 (ugqdhp11gp5))))))
set_option maxRecDepth 100000 in
lemma ugqdhp12 : (ugqdh.drop 42).all (ufqdh 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdh : ufqdh 10 usqdh = true := foldK YN1 YN19 YN20 upqdh uqqdh 7 usqdh (by decide +kernel) (af ugqdh (ufqdh 9) 6 ugqdhp0 (an ugqdh (ufqdh 9) 6 1 ugqdhp1 (an ugqdh (ufqdh 9) 7 2 ugqdhp2 (an ugqdh (ufqdh 9) 9 4 ugqdhp3 (an ugqdh (ufqdh 9) 13 4 ugqdhp4 (an ugqdh (ufqdh 9) 17 1 ugqdhp5 (an ugqdh (ufqdh 9) 18 3 ugqdhp6 (an ugqdh (ufqdh 9) 21 4 ugqdhp7 (an ugqdh (ufqdh 9) 25 3 ugqdhp8 (an ugqdh (ufqdh 9) 28 1 ugqdhp9 (an ugqdh (ufqdh 9) 29 12 ugqdhp10 (an ugqdh (ufqdh 9) 41 1 ugqdhp11 (ugqdhp12)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdh : RootFree YN1 qbn 10 qbn := oneCert (d := Yd22) (state := usqdh) (Yu (L:= Yg22) (R:= Yl22) (liftL (A:= qbn) (bc lb491 (bc lb492 (bc lb227 (bc lb135 (bc lb134 (bn)))))) (by decide +kernel)) (bc Y22n4 (bc Y22n5 (bn)))) (by decide +kernel) rfl stepqdh
abbrev Yg23:List (Nat × Nat):= [(973319866,9),(YN54,9),(1006882620,9),(YN59,6)]
abbrev Yl23:List (Nat × Nat):= [(YN61,4),(2470,5),(910,5),(872418560,5)]
abbrev Yd23: SearchData:= mkD YN1 10 (Yg23++Yl23) qbp
def uwqdi: List W:= [YK9 0x40001040000 0 0x40001040000,YK17 0x41041000000 0 0x41041000000,YK11 0x1040000000 0 0x1040000000,YK12 0x40001001000 0 0x40001001000,YK13 0x1040001 0 0x1040001,YK14 0x40040000000 0 0x40040000000,YK16 0x1040040040 0 0x1040040040,YK15 0x1001000000 0 0x1001000000]
def usqdi : St := ⟨0,0x965966921861-sumC uwqdi,uwqdi⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y23n0: StockBound YN61 qbp 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y23n1: StockBound 2470 qbp 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y23n2: StockBound 910 qbp 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y23n3: StockBound 872418560 qbp 4:= Yb (by decide +kernel)
def upqdi:Nat := YN17
def uqqdi:Nat := 0x820820820820
abbrev ufqdi (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqdi uqqdi k s.ls s.pz s.ws
abbrev ugqdi := kidsL YN1 upqdi uqqdi 9 usqdi
set_option maxRecDepth 100000 in
lemma ugqdip0 : (ugqdi.take 9).all (ufqdi 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdip1 : ((ugqdi.drop 9).take 8).all (ufqdi 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdip2 : ((ugqdi.drop 17).take 8).all (ufqdi 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdip3 : (ugqdi.drop 25).all (ufqdi 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdi : ufqdi 10 usqdi = true := foldK YN1 YN19 YN20 upqdi uqqdi 7 usqdi (by decide +kernel) (af ugqdi (ufqdi 9) 9 ugqdip0 (an ugqdi (ufqdi 9) 9 8 ugqdip1 (an ugqdi (ufqdi 9) 17 8 ugqdip2 (ugqdip3))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdi : RootFree YN1 qbp 10 qbp := oneCert (d := Yd23) (state := usqdi) (Yu (L:= Yg23) (R:= Yl23) (liftL (A:= qbp) (bc lb491 (bc lb482 (bc lb492 (bc lb138 (bn))))) (by decide +kernel)) (bc Y23n0 (bc Y23n1 (bc Y23n2 (bc Y23n3 (bn)))))) (by decide +kernel) rfl stepqdi
abbrev Yg24:List (Nat × Nat):= [(YN56,6),(YN54,9),(973319866,9),(1006882620,9),(YN57,6)]
abbrev Yl24:List (Nat × Nat):= [(838860850,5),(910,5),(YN48,4),(2470,5)]
abbrev Yd24: SearchData:= mkD YN1 10 (Yg24++Yl24) qbr
def uwqdj: List W:= [YK10 0x40041000001 0 0x40041000001,YK17 0x1041040000000 0 0x1041040000000,YK11 0x1001000000000 0 0x1001000000000,YK12 0x40001040000 0 0x40001040000,YK13 0x40040001000 0 0x40040001000,YK14 0x1000040000001 0 0x1000040000001,YK16 0x1001001000041 0 0x1001001000041,YK15 0x41000000000 0 0x41000000000]
def usqdj : St := ⟨0,0x259a5964861864-sumC uwqdj,uwqdj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y24n0: StockBound 838860850 qbr 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y24n1: StockBound 910 qbr 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y24n2: StockBound YN48 qbr 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y24n3: StockBound 2470 qbr 4:= Yb (by decide +kernel)
def upqdj:Nat := YN17
def uqqdj:Nat := 0x20820820820820
abbrev ufqdj (k:Nat) (s:St) := !noptF YN1 YN19 YN20 upqdj uqqdj k s.ls s.pz s.ws
abbrev ugqdj := kidsL YN1 upqdj uqqdj 9 usqdj
set_option maxRecDepth 100000 in
lemma ugqdjp0 : (ugqdj.take 9).all (ufqdj 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdjp1 : ((ugqdj.drop 9).take 9).all (ufqdj 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdjp2 : ((ugqdj.drop 18).take 8).all (ufqdj 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqdjp3 : (ugqdj.drop 26).all (ufqdj 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqdj : ufqdj 10 usqdj = true := foldK YN1 YN19 YN20 upqdj uqqdj 7 usqdj (by decide +kernel) (af ugqdj (ufqdj 9) 9 ugqdjp0 (an ugqdj (ufqdj 9) 9 9 ugqdjp1 (an ugqdj (ufqdj 9) 18 8 ugqdjp2 (ugqdjp3))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdj : RootFree YN1 qbr 10 qbr := oneCert (d := Yd24) (state := usqdj) (Yu (L:= Yg24) (R:= Yl24) (liftL (A:= qbr) (bc lb134 (bc lb482 (bc lb491 (bc lb492 (bc lb140 (bn)))))) (by decide +kernel)) (bc Y24n0 (bc Y24n1 (bc Y24n2 (bc Y24n3 (bn)))))) (by decide +kernel) rfl stepqdj
abbrev qbu: SearchData:= {qhn with inputs:= qbt}
def qfu: St:= ⟨0,pv25,[w541_0,w541_1,w541_2,w541_3,w541_4,w541_5,w541_6,w541_7,w541_8]⟩
abbrev h24:= kidsL YN24 b11 b88 9 qfu
set_option maxRecDepth 100000 in
lemma h24p0: (h24.take 1).all (qhj 9) = true:= by decide +kernel
abbrev h24p1g:= (((h24.drop 1).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p1gp0: (h24p1g.take 22).all (qhj 8) = true:= by apply af _ _ 10 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p1gp1: (h24p1g.drop 22).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p1: ((h24.drop 1).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 1).take 1) (by decide +kernel) (af h24p1g (qhj 8) 22 h24p1gp0 (h24p1gp1))
set_option maxRecDepth 100000 in
lemma h24p2: ((h24.drop 2).take 5).all (qhj 9) = true:= by decide +kernel
abbrev h24p3g:= (((h24.drop 7).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p3gp0: (h24p3g.take 19).all (qhj 8) = true:= by apply af _ _ 10 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p3gp1: (h24p3g.drop 19).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p3: ((h24.drop 7).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 7).take 1) (by decide +kernel) (af h24p3g (qhj 8) 19 h24p3gp0 (h24p3gp1))
set_option maxRecDepth 100000 in
lemma h24p4: ((h24.drop 8).take 5).all (qhj 9) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p5: ((h24.drop 13).take 7).all (qhj 9) = true:= by apply af _ _ 1 <;> decide +kernel
abbrev h24p6g:= (((h24.drop 20).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p6gp0: (h24p6g.take 22).all (qhj 8) = true:= by apply af _ _ 9 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p6gp1: (h24p6g.drop 22).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p6: ((h24.drop 20).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 20).take 1) (by decide +kernel) (af h24p6g (qhj 8) 22 h24p6gp0 (h24p6gp1))
set_option maxRecDepth 100000 in
lemma h24p7: ((h24.drop 21).take 3).all (qhj 9) = true:= by decide +kernel
abbrev h24p8g:= (((h24.drop 24).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p8gp0: (h24p8g.take 9).all (qhj 8) = true:= by decide +kernel
abbrev h24p8gp1g:= (((h24p8g.drop 9).take 1).flatMap (kidsL YN24 b11 b88 7))
set_option maxRecDepth 100000 in
lemma h24p8gp1gp0: (h24p8gp1g.take 22).all (qhj 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p8gp1gp1: (h24p8gp1g.drop 22).all (qhj 7) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p8gp1: ((h24p8g.drop 9).take 1).all (qhj 8) = true:= splitStep YN24 YN78 YN79 b11 b88 5 ((h24p8g.drop 9).take 1) (by decide +kernel) (af h24p8gp1g (qhj 7) 22 h24p8gp1gp0 (h24p8gp1gp1))
set_option maxRecDepth 100000 in
lemma h24p8gp2: ((h24p8g.drop 10).take 16).all (qhj 8) = true:= by apply af _ _ 9 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p8gp3: (h24p8g.drop 26).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p8: ((h24.drop 24).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 24).take 1) (by decide +kernel) (af h24p8g (qhj 8) 9 h24p8gp0 (an h24p8g (qhj 8) 9 1 h24p8gp1 (an h24p8g (qhj 8) 10 16 h24p8gp2 (h24p8gp3))))
abbrev h24p9g:= (((h24.drop 25).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p9gp0: (h24p9g.take 17).all (qhj 8) = true:= by apply af _ _ 6 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p9gp1: (h24p9g.drop 17).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p9: ((h24.drop 25).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 25).take 1) (by decide +kernel) (af h24p9g (qhj 8) 17 h24p9gp0 (h24p9gp1))
set_option maxRecDepth 100000 in
lemma h24p10: ((h24.drop 26).take 10).all (qhj 9) = true:= by apply af _ _ 6 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p11: ((h24.drop 36).take 6).all (qhj 9) = true:= by apply af _ _ 5 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p12: ((h24.drop 42).take 6).all (qhj 9) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p13: ((h24.drop 48).take 15).all (qhj 9) = true:= by apply af _ _ 2 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h24p14: ((h24.drop 63).take 4).all (qhj 9) = true:= by decide +kernel
abbrev h24p15g:= (((h24.drop 67).take 1).flatMap (kidsL YN24 b11 b88 8))
set_option maxRecDepth 100000 in
lemma h24p15gp0: (h24p15g.take 2).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p15gp1: (h24p15g.drop 2).all (qhj 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h24p15: ((h24.drop 67).take 1).all (qhj 9) = true:= splitStep YN24 YN78 YN79 b11 b88 6 ((h24.drop 67).take 1) (by decide +kernel) (af h24p15g (qhj 8) 2 h24p15gp0 (h24p15gp1))
set_option maxRecDepth 100000 in
lemma h24p16: (h24.drop 68).all (qhj 9) = true:= by apply af _ _ 9 <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qex: qhj 10 qfu = true:= foldK YN24 YN78 YN79 b11 b88 7 qfu (by decide +kernel) (af h24 (qhj 9) 1 h24p0 (an h24 (qhj 9) 1 1 h24p1 (an h24 (qhj 9) 2 5 h24p2 (an h24 (qhj 9) 7 1 h24p3 (an h24 (qhj 9) 8 5 h24p4 (an h24 (qhj 9) 13 7 h24p5 (an h24 (qhj 9) 20 1 h24p6 (an h24 (qhj 9) 21 3 h24p7 (an h24 (qhj 9) 24 1 h24p8 (an h24 (qhj 9) 25 1 h24p9 (an h24 (qhj 9) 26 10 h24p10 (an h24 (qhj 9) 36 6 h24p11 (an h24 (qhj 9) 42 6 h24p12 (an h24 (qhj 9) 48 15 h24p13 (an h24 (qhj 9) 63 4 h24p14 (an h24 (qhj 9) 67 1 h24p15 (h24p16)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qdk: RootFree YN1 qbt 10 qbt:= oneCert (d:= qbu) (state:= qfu) (liftL (A:= qbt) cmw541 (by decide +kernel)) (by decide +kernel) rfl qex
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb541: Bound YN1 10:= closeStocks (d:= qhn) (R:= mw541R) rfl (by decide +kernel) (by decide +kernel) cmw541 (bc qcR (bc qcS (bc qcT (bc qcU (bc qcV (bc qcW (bc qcX (bc qcY (bc qcZ (bc qd0 (bc qd1 (bc qd2 (bc qd3 (bc qd4 (bc qd5 (bc qd6 (bc qd7 (bc qd8 (bc qd9 (bc qda (bc qdb (bc qdc (bc qdd (bc qde (bc qdf (bc qdg (bc qdh (bc qdi (bc qdj (bc qdk (bn)))))))))))))))))))))))))))))))
abbrev qgV: SearchData:= mkD 937393600 9 [(392000960,9),(647653760,8),(920350080,9),(119304640,8),(664697280,8),(869219520,8),(903306560,8),(937168320,8),(323826880,7),(357913920,7),(391906752,7),(654473664,7),(664694784,7),(852176000,7),(869010624,7),(869216256,7),(886263040,7),(889412928,7),(920128896,7),(YN45,6),(117469632,6),(119275968,6),(119304192,6),(323749056,6),(323825664,6),(352408896,6),(10119552,6),(YN105,6),(647498112,6),(647651328,6),(851971200,6),(852172800,6),(872631552,6),(14646720,7),(922975680,7),(937390080,7),(6124992,6),(385971648,6),(391999488,6),(10385856,6),(664537536,6),(14380416,6)] INPUTS
def xs107: List (ℕ × ℕ):= [(0,1),(3,4),(6,25),(7,24),(8,26),(9,28),(10,27),(11,29),(12,19),(13,18),(14,20),(15,22),(16,21),(17,23),(30,31),(33,34)]
abbrev qgw: SearchData:= mkD 255652800 8 [(119304640,8),(187478720,7),(238609280,7),(251720640,7),(YN45,6),(117469632,6),(119275968,6),(119304192,6),(YN49,6),(YN126,6),(238551936,6),(3994560,6),(255591360,6),(255651840,6),(234939264,5),(51130560,5)] INPUTS
abbrev qfY: SearchData:= mkD 119304640 7 [(YN45,6),(117469632,6),(119275968,6),(119304192,6),(51130560,5),(798912,4),(50344128,4),(51118272,4),(51130368,4),(83906880,4),(102236544,4),(1835456,4),(117440960,4),(117469184,4),(85217600,4),(102261120,4)] INPUTS
lemma lb103: Bound 0x70071c0 5:=
  moveLB [(30,32),(30,31),(5,11),(5,29),(5,23),(5,17),(4,10),(4,28),(4,22),(4,16),(3,9),(3,27),(3,21),(3,15),(0,8),(0,25),(0,18),(0,14),(0,1),(0,6),(0,26),(0,19),(0,12),(0,2),(0,7),(0,24),(0,20),(0,13)] lb80 (by decide +kernel)
def xs9: List (ℕ × ℕ):= [(30,32),(18,20),(6,8),(5,29),(5,17),(4,28),(4,16),(3,27),(3,15),(1,25),(1,13),(0,26),(0,12),(0,2),(0,24),(0,14)]
lemma lb104: Bound 0x71c01c0 5:=
  moveLB xs9 lb80 (by decide +kernel)
lemma lb105: Bound 0x71c7000 5:=
  moveLB [(0,1),(6,25),(7,24),(8,26),(9,27),(10,28),(11,29),(12,19),(13,18),(14,20),(15,21),(16,22),(17,23),(30,31)] lb82 (by decide +kernel)
abbrev qha: SearchData:= mkD 51130560 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb59: Bound 51130560 4:= cert (d:= qha) (bn) (by decide +kernel)
abbrev qhC: SearchData:= mkD 798912 3 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb2: Bound 798912 3:= cert (d:= qhC) (bn) (by decide +kernel)
lemma lb15: Bound 0x30030c0 3:=
  moveLB xs4 lb2 (by decide +kernel)
lemma lb16: Bound 0x30c00c0 3:=
  moveLB [(0,1),(6,19),(7,18),(8,20),(9,21),(10,22),(11,23),(12,25),(13,24),(14,26),(15,27),(16,28),(17,29),(30,31)] lb2 (by decide +kernel)
lemma lb17: Bound 0x30c3000 3:=
  moveLB [(30,31),(11,23),(11,17),(11,29),(10,22),(10,16),(10,28),(9,21),(9,15),(9,27),(8,20),(8,14),(8,26),(7,18),(7,13),(7,24),(6,19),(6,12),(6,25),(0,1)] lb2 (by decide +kernel)
abbrev qhB: SearchData:= mkD 786627 3 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb0: Bound 786627 3:= cert (d:= qhB) (bn) (by decide +kernel)
lemma lb20: Bound 0x5005140 3:=
  moveLB [(31,32),(23,29),(22,28),(21,27),(20,25),(19,26),(18,24),(5,11),(5,17),(4,10),(4,16),(3,9),(3,15),(1,8),(1,13),(1,2),(1,7),(1,14),(0,6),(0,12)] lb0 (by decide +kernel)
lemma lb21: Bound 0x6180180 3:=
  moveLB xs9 lb0 (by decide +kernel)
lemma lb3: Bound 0x1c01c0 3:=
  moveLB [(29,34),(23,31),(22,25),(11,30),(10,24),(7,18),(5,33),(5,17),(5,32),(4,27),(4,16),(4,26),(2,3),(2,15),(2,14),(1,21),(1,13),(1,20),(0,9),(0,12),(0,8)] lb2 (by decide +kernel)
lemma lb23: Bound 0x70001c0 3:=
  moveLB xs10 lb0 (by decide +kernel)
lemma lb24: Bound 0x7007000 3:=
  moveLB [(23,30),(23,29),(23,34),(18,24),(18,28),(18,22),(5,33),(5,11),(5,31),(5,17),(5,32),(2,3),(2,9),(2,7),(2,13),(2,14),(1,15),(1,8),(0,27),(0,10),(0,19),(0,12),(0,26),(0,4),(0,21),(0,6),(0,25),(0,16),(0,20)] lb2 (by decide +kernel)
abbrev qhb: SearchData:= mkD 85217600 3 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb60: Bound 85217600 3:= cert (d:= qhb) (bn) (by decide +kernel)
lemma lb61: Bound 0x6186180 3:=
  moveLB [(30,32),(30,31),(11,29),(11,23),(11,17),(10,28),(10,22),(10,16),(9,27),(9,21),(9,15),(6,26),(6,19),(6,12),(6,8),(6,25),(6,18),(6,14),(6,7),(6,24),(6,20),(6,13),(0,2),(0,1)] lb60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb223: Bound 119304640 7:= cert (d:= qfY) (bc lb82 (bc lb103 (bc lb104 (bc lb105 (bc lb59 (bc lb2 (bc lb15 (bc lb16 (bc lb17 (bc lb20 (bc lb21 (bc lb3 (bc lb23 (bc lb24 (bc lb60 (bc lb61 (bn))))))))))))))))) (by decide +kernel)
lemma lb228: Bound 0xe38e380 6:=
  moveLB [(0,24),(1,25),(2,27),(3,26),(4,28),(5,29),(8,9),(14,15),(20,21),(32,33)] lb199 (by decide +kernel)
lemma lb113: Bound 0xe380380 5:=
  moveLB [(30,32),(30,33),(18,20),(18,21),(6,8),(6,9),(5,29),(5,17),(4,28),(4,16),(3,24),(3,14),(2,27),(2,12),(1,25),(1,13),(0,26),(0,15)] lb80 (by decide +kernel)
abbrev qfS: SearchData:= mkD 3994560 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb201: Bound 3994560 5:= cert (d:= qfS) (bn) (by decide +kernel)
abbrev qg2: SearchData:= mkD 255591360 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb232: Bound 255591360 5:= cert (d:= qg2) (bn) (by decide +kernel)
abbrev qfU: SearchData:= mkD 6124992 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb204: Bound 6124992 5:= cert (d:= qfU) (bn) (by decide +kernel)
lemma lb233: Bound 0xf3cf000 5:=
  moveLB xs107 lb204 (by decide +kernel)
lemma lb112: Bound 0xe00e380 4:=
  moveLB [(32,33),(14,15),(8,9),(5,29),(5,23),(4,28),(4,22),(2,27),(2,20),(2,3),(2,26),(2,21),(1,25),(1,19),(0,24),(0,18)] lb78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb469: Bound 255652800 8:= cert (d:= qgw) (bc lb223 (bc lb225 (bc lb228 (bc lb231 (bc lb82 (bc lb103 (bc lb104 (bc lb105 (bc lb85 (bc lb107 (bc lb113 (bc lb201 (bc lb232 (bc lb233 (bc lb112 (bc lb59 (bn))))))))))))))))) (by decide +kernel)
lemma lb470: Bound 0x175d75c0 8:=
  moveLB xs107 lb469 (by decide +kernel)
lemma lb263: Bound 0x269a6980 7:=
  moveLB xs38 lb223 (by decide +kernel)
lemma lb488: Bound 0x36db6d80 8:=
  moveLB [(30,31),(30,35),(30,33),(30,34),(14,20),(12,19),(12,17),(12,21),(12,16),(12,18),(12,13),(12,23),(12,15),(12,22),(8,26),(6,25),(6,11),(6,27),(6,10),(6,24),(6,7),(6,29),(6,9),(6,28),(0,1),(0,5),(0,3),(0,4)] lb469 (by decide +kernel)
abbrev qgD: SearchData:= mkD 664697280 7 [(119304640,8)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb477: Bound 664697280 7:= cert (d:= qgD) (bc lb223 (bn)) (by decide +kernel)
abbrev qgG: SearchData:= mkD 869219520 7 [(323826880,7),(869010624,7),(852176000,7),(869216256,7),(323749056,6),(323825664,6),(851971200,6),(852172800,6),(51130560,5),(579479680,5),(855641280,5),(855846912,5),(798912,4),(50344128,4),(51118272,4),(51130368,4)] INPUTS
lemma lb282: Bound 0x33cc0cc0 6:=
  moveLB [(23,30),(23,27),(18,24),(18,29),(18,35),(18,33),(18,21),(12,28),(12,17),(12,34),(12,15),(12,22),(10,13),(6,25),(6,11),(6,31),(6,9),(6,19),(4,14),(1,8),(0,26),(0,5),(0,32),(0,3),(0,20)] lb225 (by decide +kernel)
lemma lb279: Bound 0x32cb2c80 6:=
  moveLB [(30,31),(30,35),(30,33),(30,34),(30,32),(7,29),(7,15),(7,22),(7,8),(7,24),(7,13),(7,23),(7,9),(7,28),(7,14),(7,18),(6,25),(6,17),(6,21),(6,10),(6,26),(6,12),(6,19),(6,11),(6,27),(6,16),(6,20),(0,1),(0,5),(0,3),(0,4),(0,2)] lb225 (by decide +kernel)
lemma lb283: Bound 0x33cf3000 6:=
  moveLB [(23,30),(23,27),(18,24),(18,29),(18,35),(18,33),(18,21),(7,13),(7,16),(7,10),(6,25),(6,17),(6,34),(6,9),(6,19),(6,12),(6,28),(6,11),(6,31),(6,15),(6,22),(1,14),(1,4),(1,8),(0,26),(0,5),(0,32),(0,3),(0,20)] lb225 (by decide +kernel)
def xs50: List (ℕ × ℕ):= [(32,34),(32,33),(30,31),(11,29),(11,17),(11,23),(8,28),(8,15),(8,20),(8,10),(8,27),(8,14),(8,22),(8,9),(8,26),(8,16),(8,21),(7,24),(7,13),(7,18),(6,25),(6,12),(6,19),(2,4),(2,3),(0,1)]
lemma lb116: Bound 0x134c04c0 5:=
  moveLB xs50 lb82 (by decide +kernel)
def xs51: List (ℕ × ℕ):= [(32,34),(32,33),(30,31),(17,23),(14,22),(14,15),(14,20),(14,16),(14,21),(13,18),(12,19),(11,29),(8,28),(8,9),(8,26),(8,10),(8,27),(7,24),(6,25),(2,4),(2,3),(0,1)]
lemma lb117: Bound 0x134d3000 5:=
  moveLB xs51 lb82 (by decide +kernel)
lemma lb144: Bound 0x32c80c80 5:=
  moveLB [(32,34),(30,31),(30,35),(30,33),(11,27),(11,12),(11,19),(10,26),(10,16),(10,20),(9,24),(9,13),(9,23),(8,28),(8,14),(8,22),(7,29),(7,15),(7,18),(6,25),(6,17),(6,21),(2,4),(0,1),(0,5),(0,3)] lb82 (by decide +kernel)
lemma lb145: Bound 0x32cb2000 5:=
  moveLB [(32,34),(30,31),(30,35),(30,33),(16,20),(14,22),(13,23),(13,15),(13,18),(12,19),(12,17),(12,21),(10,26),(8,28),(7,29),(7,9),(7,24),(6,25),(6,11),(6,27),(2,4),(0,1),(0,5),(0,3)] lb82 (by decide +kernel)
lemma lb62: Bound 0x228a2880 4:=
  moveLB [(30,35),(30,34),(30,33),(30,32),(24,29),(24,28),(24,27),(24,26),(18,23),(18,22),(18,21),(18,20),(12,17),(12,16),(12,15),(12,14),(6,11),(6,10),(6,9),(6,8),(0,5),(0,4),(0,3),(0,2)] lb59 (by decide +kernel)
lemma lb68: Bound 0x33000cc0 4:=
  moveLB [(19,25),(19,28),(19,22),(16,23),(16,31),(16,27),(15,17),(15,35),(15,33),(13,29),(13,34),(13,21),(9,12),(9,11),(9,30),(7,24),(7,10),(7,18),(3,14),(3,5),(3,32),(1,26),(1,4),(1,20),(0,8)] lb59 (by decide +kernel)
lemma lb69: Bound 0x33033000 4:=
  moveLB [(19,25),(19,28),(19,22),(11,30),(11,15),(7,24),(7,16),(7,23),(7,31),(7,27),(7,10),(7,18),(7,13),(7,29),(7,34),(7,21),(6,12),(6,17),(6,35),(6,33),(6,9),(1,26),(1,4),(1,20),(0,14),(0,5),(0,32),(0,3),(0,8)] lb59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb484: Bound 869219520 7:= cert (d:= qgG) (bc lb237 (bc lb282 (bc lb279 (bc lb283 (bc lb116 (bc lb117 (bc lb144 (bc lb145 (bc lb59 (bc lb62 (bc lb68 (bc lb69 (bc lb2 (bc lb15 (bc lb16 (bc lb17 (bn))))))))))))))))) (by decide +kernel)
abbrev qgH: SearchData:= mkD 903089525 7 [(889195893,7),(357827925,7),(886050100,7),(352322901,6),(872418612,6),(357827904,5),(620759397,5),(886050048,5),(889192501,5),(889195840,5),(83886405,4),(285213777,4),(352321557,4),(352322880,4),(603982116,4),(620757029,4)] INPUTS
lemma lb287: Bound 0x35000d75 6:=
  moveLB [(0,6),(1,8),(2,7),(3,11),(4,10),(5,9),(13,14),(15,17),(19,20),(21,23),(25,26),(27,29),(31,32),(33,35)] lb251 (by decide +kernel)
def xs54: List (ℕ × ℕ):= [(32,34),(32,33),(30,31),(5,11),(5,29),(5,17),(5,23),(2,10),(2,27),(2,14),(2,22),(2,3),(2,8),(2,28),(2,15),(2,20),(2,4),(2,9),(2,26),(2,16),(2,21),(0,7),(0,24),(0,13),(0,18),(0,1),(0,6),(0,25),(0,12),(0,19)]
lemma lb238: Bound 0x15540555 6:=
  moveLB xs54 lb199 (by decide +kernel)
lemma lb285: Bound 0x34d00d34 6:=
  moveLB [(31,35),(31,33),(31,32),(31,34),(5,9),(5,26),(5,16),(5,19),(4,7),(4,29),(4,15),(4,20),(3,8),(3,28),(3,13),(3,23),(2,10),(2,25),(2,17),(2,21),(1,11),(1,27),(1,14),(1,22),(0,6),(0,24),(0,12),(0,18)] lb199 (by decide +kernel)
lemma lb118: Bound 0x15000555 5:=
  moveLB [(30,32),(30,34),(30,33),(30,31),(12,14),(12,16),(12,15),(12,13),(5,11),(5,29),(5,23),(0,8),(0,28),(0,21),(0,1),(0,6),(0,26),(0,22),(0,3),(0,7),(0,24),(0,20),(0,4),(0,9),(0,25),(0,18),(0,2),(0,10),(0,27),(0,19)] lb80 (by decide +kernel)
lemma lb120: Bound 0x15540540 4:=
  moveLB xs54 lb78 (by decide +kernel)
abbrev qhf: SearchData:= mkD 2884299 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb83: Bound 2884299 4:= cert (d:= qhf) (bn) (by decide +kernel)
lemma lb131: Bound 0x25000965 4:=
  moveLB [(33,35),(33,34),(31,32),(21,29),(21,22),(21,27),(21,23),(21,28),(20,25),(19,26),(18,24),(15,17),(15,16),(13,14),(3,11),(3,4),(3,9),(3,5),(3,10),(2,7),(1,8),(0,6)] lb83 (by decide +kernel)
lemma lb148: Bound 0x34d00d00 4:=
  moveLB [(32,35),(32,33),(31,34),(8,11),(8,9),(7,10),(4,25),(4,16),(4,19),(2,29),(2,15),(2,20),(2,5),(2,27),(2,14),(2,23),(2,3),(2,26),(2,17),(2,21),(1,28),(1,13),(1,22),(0,24),(0,12),(0,18)] lb78 (by decide +kernel)
lemma lb70: Bound 0x35000035 4:=
  moveLB [(15,17),(15,35),(15,33),(5,31),(5,27),(5,16),(5,23),(5,32),(5,9),(5,12),(3,13),(3,29),(3,34),(3,21),(3,14),(3,11),(3,30),(2,7),(2,24),(2,4),(2,19),(2,26),(2,10),(2,18),(0,1),(0,25),(0,28),(0,22),(0,20),(0,8),(0,6)] lb59 (by decide +kernel)
def xs30: List (ℕ × ℕ):= [(19,28),(16,23),(16,34),(16,21),(15,17),(15,35),(15,33),(13,29),(13,31),(13,27),(10,18),(9,12),(9,11),(9,30),(7,24),(4,20),(3,14),(3,5),(3,32),(1,26),(0,8)]
abbrev qh9: SearchData:= mkD 798915 4 [(798912,4)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb57: Bound 798915 4:= cert (d:= qh9) (bc lb2 (bn)) (by decide +kernel)
lemma lb71: Bound 0x35000d40 4:=
  moveLB xs30 lb57 (by decide +kernel)
lemma lb18: Bound 0x5000145 3:=
  moveLB xs7 lb0 (by decide +kernel)
lemma lb27: Bound 0x11000451 3:=
  moveLB [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(5,17),(5,11),(1,16),(1,9),(1,2),(1,13),(1,10),(1,3),(1,14),(1,7),(1,4),(1,15),(1,8),(0,12),(0,6)] lb2 (by decide +kernel)
lemma lb32: Bound 0x15000015 3:=
  moveLB xs16 lb2 (by decide +kernel)
lemma lb33: Bound 0x15000540 3:=
  moveLB [(23,34),(17,31),(17,29),(17,33),(16,19),(16,28),(16,21),(13,25),(13,27),(13,15),(11,30),(10,18),(7,24),(7,9),(7,12),(5,32),(4,20),(1,26),(1,3),(1,14),(0,8)] lb0 (by decide +kernel)
lemma lb40: Bound 0x24000924 3:=
  moveLB [(30,35),(30,34),(30,33),(30,31),(30,32),(20,24),(20,23),(20,28),(20,21),(20,25),(18,29),(18,22),(18,27),(18,19),(18,26),(12,17),(12,16),(12,15),(12,13),(12,14),(2,6),(2,5),(2,10),(2,3),(2,7),(0,11),(0,4),(0,9),(0,1),(0,8)] lb0 (by decide +kernel)
lemma lb42: Bound 0x25000025 3:=
  moveLB [(4,19),(4,26),(4,9),(4,12),(4,5),(4,31),(4,28),(4,21),(4,14),(4,11),(4,30),(2,7),(2,24),(2,3),(2,13),(2,29),(2,33),(2,16),(2,23),(2,32),(2,10),(2,18),(0,1),(0,25),(0,27),(0,15),(0,17),(0,35),(0,34),(0,22),(0,20),(0,8),(0,6)] lb2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb485: Bound 903089525 7:= cert (d:= qgH) (bc lb287 (bc lb238 (bc lb285 (bc lb118 (bc lb146 (bc lb120 (bc lb131 (bc lb148 (bc lb70 (bc lb71 (bc lb18 (bc lb27 (bc lb32 (bc lb33 (bc lb40 (bc lb42 (bn))))))))))))))))) (by decide +kernel)
lemma lb486: Bound 0x35d75d40 7:=
  moveLB [(0,12),(1,13),(2,14),(3,15),(4,16),(5,17)] lb485 (by decide +kernel)
lemma lb430: Bound 0x37dc0dc0 7:=
  moveLB xs30 lb422 (by decide +kernel)
lemma lb239: Bound 0x15555540 6:=
  moveLB [(32,34),(32,33),(30,31),(17,23),(14,22),(14,15),(14,20),(14,16),(14,21),(13,18),(12,19),(5,11),(5,29),(4,9),(4,26),(3,8),(3,28),(2,10),(2,27),(0,7),(0,24),(0,1),(0,6),(0,25)] lb199 (by decide +kernel)
lemma lb242: Bound 0x175c05c0 6:=
  moveLB [(17,34),(11,31),(10,13),(5,32),(5,23),(5,30),(5,29),(5,33),(4,14),(4,22),(4,12),(4,28),(4,15),(2,20),(2,18),(2,24),(2,27),(2,3),(1,8),(1,19),(1,6),(1,25),(1,9),(0,26),(0,21)] lb197 (by decide +kernel)
lemma lb266: Bound 0x270279c0 6:=
  moveLB [(31,32),(31,33),(31,35),(31,34),(25,26),(25,27),(25,29),(25,28),(19,20),(19,21),(19,23),(19,22),(1,8),(1,15),(1,5),(1,10),(1,13),(1,2),(1,9),(1,17),(1,4),(1,7),(1,14),(1,3),(1,11),(1,16),(0,6),(0,12)] lb251 (by decide +kernel)
lemma lb268: Bound 0x279e7000 6:=
  moveLB [(4,9),(4,19),(4,12),(4,26),(4,5),(4,33),(4,22),(4,6),(4,25),(4,17),(4,32),(2,3),(2,21),(2,18),(2,24),(2,29),(2,35),(2,34),(2,10),(2,7),(2,13),(2,14),(0,27),(0,23),(0,30),(0,28),(0,11),(0,31),(0,16),(0,8),(0,1),(0,15),(0,20)] lb225 (by decide +kernel)
lemma lb286: Bound 0x34d34d00 6:=
  moveLB [(31,35),(31,33),(31,32),(31,34),(13,23),(13,15),(13,20),(13,16),(13,19),(13,17),(13,21),(13,14),(13,22),(12,18),(1,11),(1,27),(1,2),(1,10),(1,25),(1,5),(1,9),(1,26),(1,4),(1,7),(1,29),(1,3),(1,8),(1,28),(0,6),(0,24)] lb199 (by decide +kernel)
lemma lb288: Bound 0x35035d40 6:=
  moveLB [(33,35),(31,32),(27,29),(25,26),(21,23),(19,20),(4,10),(4,16),(3,11),(3,15),(3,5),(3,9),(3,17),(1,8),(1,13),(1,2),(1,7),(1,14),(0,6),(0,12)] lb251 (by decide +kernel)
lemma lb291: Bound 0x36d80d80 6:=
  moveLB [(12,28),(10,13),(6,25),(5,32),(5,21),(4,14),(4,22),(4,17),(4,34),(4,15),(2,20),(2,23),(2,35),(2,33),(2,3),(1,8),(1,19),(1,11),(1,31),(1,9),(0,26),(0,18),(0,29),(0,30),(0,27)] lb197 (by decide +kernel)
lemma lb119: Bound 0x15015540 5:=
  moveLB [(30,32),(30,34),(30,33),(30,31),(5,11),(5,29),(5,23),(5,17),(4,9),(4,25),(4,18),(4,14),(3,7),(3,24),(3,20),(3,16),(2,10),(2,27),(2,19),(2,12),(1,6),(1,26),(1,22),(1,15),(0,8),(0,28),(0,21),(0,13)] lb80 (by decide +kernel)
lemma lb95: Bound 0x9a6980 5:=
  moveLB xs38 lb82 (by decide +kernel)
lemma lb136: Bound 0x26980980 5:=
  moveLB [(30,32),(30,35),(30,34),(30,33),(18,20),(18,23),(18,22),(18,21),(6,8),(6,11),(6,10),(6,9),(1,25),(1,13),(0,26),(0,17),(0,4),(0,27),(0,12),(0,2),(0,29),(0,16),(0,3),(0,24),(0,14),(0,5),(0,28),(0,15)] lb80 (by decide +kernel)
def xs65: List (ℕ × ℕ):= [(30,31),(30,35),(30,34),(30,33),(14,20),(12,19),(12,17),(12,22),(12,15),(12,18),(12,13),(12,23),(12,16),(12,21),(8,26),(6,25),(6,11),(6,28),(6,9),(6,24),(6,7),(6,29),(6,10),(6,27),(0,1),(0,5),(0,4),(0,3)]
lemma lb137: Bound 0x269a6000 5:=
  moveLB xs65 lb82 (by decide +kernel)
abbrev qgc: SearchData:= mkD 14646720 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb418: Bound 14646720 6:= cert (d:= qgc) (bn) (by decide +kernel)
abbrev qgj: SearchData:= mkD 922975680 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb429: Bound 922975680 6:= cert (d:= qgj) (bn) (by decide +kernel)
abbrev qgk: SearchData:= mkD 937390080 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb431: Bound 937390080 6:= cert (d:= qgk) (bn) (by decide +kernel)
lemma lb241: Bound 0x170175c0 5:=
  moveLB xs107 lb232 (by decide +kernel)
lemma lb243: Bound 0x175d7000 5:=
  moveLB xs107 lb201 (by decide +kernel)
abbrev qfW: SearchData:= mkD 10385856 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb212: Bound 10385856 5:= cert (d:= qfW) (bn) (by decide +kernel)
def xs36: List (ℕ × ℕ):= [(33,35),(33,34),(27,29),(27,28),(21,23),(21,22),(15,17),(15,16),(9,11),(9,10),(3,5),(3,4)]
lemma lb267: Bound 0x279c09c0 5:=
  moveLB xs36 lb232 (by decide +kernel)
lemma lb218: Bound 0xdb6d80 5:=
  moveLB [(30,35),(30,33),(24,29),(24,27),(18,23),(18,21),(12,17),(12,15),(6,11),(6,9),(0,5),(0,3)] lb204 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb540: Bound 937393600 9:= cert (d:= qgV) (bc lb470 (bc lb263 (bc lb488 (bc lb223 (bc lb477 (bc lb484 (bc lb486 (bc lb430 (bc lb237 (bc lb239 (bc lb242 (bc lb266 (bc lb268 (bc lb279 (bc lb282 (bc lb283 (bc lb286 (bc lb288 (bc lb291 (bc lb82 (bc lb103 (bc lb104 (bc lb105 (bc lb116 (bc lb117 (bc lb119 (bc lb95 (bc lb135 (bc lb136 (bc lb137 (bc lb144 (bc lb145 (bc lb147 (bc lb418 (bc lb429 (bc lb431 (bc lb204 (bc lb241 (bc lb243 (bc lb212 (bc lb267 (bc lb218 (bn))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
def xs98: List (ℕ × ℕ):= [(2,4),(8,10),(14,16),(20,22),(26,28),(32,34)]
abbrev b16: Nat:= 0x820820820820820820820820820820820820820820820820820820820820820
abbrev b155: Nat:= 0x9249249238e38e38e38e38e38a28a28a38e38e38e38a28a28a28a28a2861820
def ln550: List (ℕ × ℕ):= [(16357847055,9),(50164064302,9),(42530402343,8),(788721711,8),(7633661959,7),(14176800781,7),(15267323918,7),(251719695,7),(16357785615,7),(41439879206,7),(654471207,7),(47983018028,7),(771940398,7),(50163875886,7),(117469191,6),(218157069,6),(14176747533,6),(15267266574,6),(YN56,6),(YN57,6),(47982837804,6),(46892494891,7),(49073541165,7),(50466058287,7),(51254394927,7),(51254587392,7),(11995754507,6),(YN37,6),(16357847040,6),(45801971754,6),(46892494848,6),(755159085,6),(48318566445,6),(49073356845,6),(49073541120,6),(49392312366,6),(50164064256,6),(7633633287,5),(11995754496,5),(13958696973,5),(14176800768,5),(234938382,5)]
abbrev pv9:Nat:=0x1001001001000001001000040000000000000000000000000000000000000
def pW8:W:=⟨47,0xfffffffffff,pv29,0xffdffbff7fe,0x100200400801ffdffbff7fe,pv9,0,pv9⟩
abbrev pv20:Nat:=0x40000040000000000001000001000041000040000001000000000000
def pW9:W:=⟨0x2f000,0x3fffff00000000000,0xe01c0380700e01c0380700e,0x3f8ff100000000000,0xe01c03bf8ff101c0380700e,pv20,0,pv20⟩
abbrev pv15:Nat:=0x40000040001000000040000040000000000000000000000000000000000
def pW10:W:=⟨0x2f000000,0xfffffc0000000000000000,0x700e01c0380700e01c038070,0xf1fe3c0000000000000000,0x70f1fe3c380700e01c038070,pv15,0,pv15⟩
abbrev pv0:Nat:=0x40000000000000040000000000000000041000041001001000040000040000
def pW11:W:=⟨0xbc0000000,pv31,0x780f01e03c0780f01e03c0780,0x7f0000000000000000000000,0x7ff01e03c0780f01e03c0780,pv0,0,pv0⟩
abbrev pv1:Nat:=0x40000001040000000040000000000001041040000041040040001000000040
def pW12:W:=⟨0x41001001,0x7ff000000007ff,YN146,0x76f0000000076f,0x901202404876f1202404876f,pv1,0,pv1⟩
abbrev pv10:Nat:=0x1040000001041040000000000001001040001040000040000000040000000
def pW13:W:=⟨0x82002002,0x1ffc00000000003ff800,0x1022044088110220440881102,0x1bf4000000000037e800,0x102205bf48110220440b7e902,pv10,0,pv10⟩
abbrev pv18:Nat:=0x1000000000001040001000000040000000000000000000000000000000
def pW14:W:=⟨0x104004004,YN149,0x20540a81502a0540a81502a05,0xbf40000000000000000000,0x205bf481502a0540a81502a05,pv18,0,pv18⟩
abbrev pv21:Nat:=0x40000000000000000000000000001000001000001040000001001000
def pW15:W:=⟨0x208008008,0x7ff00000000000001ffc00000,0x280500a0140280500a014028,0x7d700000000000001f5c00000,0x7d70500a014028051f5c14028,pv21,0,pv21⟩
abbrev pv2:Nat:=0x41041040000000000001041000000000000041041000000001041041000001
def pW16:W:=⟨0x820020020,0x3ff800ffe00000000,0x4408811022044088110220440,0x1df80077e00000000,0x440881101dfc4077f10220440,pv2,0,pv2⟩
def qhz: List W:= [pW8,pW9,pW10,pW11,pW12,pW13,pW14,pW15,pW16]
set_option maxRecDepth 100000 in
lemma qh8: checkNode 0xbef02f02f 0x20602102b 0x9e900e004 b12 b16 b155 9 ln550 qhz = true:= by decide +kernel
abbrev qgL: SearchData:= mkD 16357847055 8 [(7633661959,7),(14176800781,7),(15267323918,7),(251719695,7),(16357785615,7),(117469191,6),(218157069,6),(14176747533,6),(15267266574,6),(11995754507,6),(YN37,6),(16357847040,6),(7633633287,5),(11995754496,5),(13958696973,5),(14176800768,5)] INPUTS
lemma lb305: Bound 0x1c7007007 6:=
  moveLB [(17,35),(17,23),(16,34),(16,22),(15,31),(15,18),(14,32),(14,20),(13,30),(13,21),(12,33),(12,19),(11,29),(10,28),(8,26),(6,27),(6,7),(6,24),(6,9),(6,25),(0,3),(0,1)] lb199 (by decide +kernel)
lemma lb316: Bound 0x34d00d00d 6:=
  moveLB xs7 lb309 (by decide +kernel)
lemma lb321: Bound 0x38e00e00e 6:=
  moveLB [(1,3),(6,24),(7,27),(8,26),(9,25),(10,28),(11,29),(13,15),(18,30),(19,33),(20,32),(21,31),(22,34),(23,35)] lb199 (by decide +kernel)
lemma lb327: Bound 0x3cf00000f 6:=
  moveLB [(20,32),(20,35),(20,23),(8,33),(8,11),(8,21),(4,13),(4,24),(3,7),(3,27),(3,10),(3,15),(3,6),(2,31),(2,29),(2,22),(2,14),(2,30),(2,5),(2,19),(2,26),(2,34),(2,17),(2,18),(0,1),(0,25),(0,28),(0,16),(0,12)] lb197 (by decide +kernel)
lemma lb158: Bound 0x34d00000d 5:=
  moveLB [(17,35),(17,23),(17,29),(16,34),(16,22),(16,28),(15,31),(15,20),(15,24),(14,30),(14,21),(14,25),(13,32),(13,18),(13,27),(12,33),(12,19),(12,26),(5,11),(4,10),(2,6),(2,3),(2,7),(0,9),(0,1),(0,8)] lb82 (by decide +kernel)
lemma lb161: Bound 0x38e00000e 5:=
  moveLB [(23,35),(22,34),(20,32),(18,31),(18,21),(18,30),(18,19),(18,33),(11,29),(11,17),(10,28),(10,16),(9,24),(9,13),(8,26),(8,14),(7,27),(7,12),(6,25),(6,15),(0,1),(0,3)] lb80 (by decide +kernel)
lemma lb311: Bound 0x2cb00b00b 5:=
  moveLB xs4 lb308 (by decide +kernel)
abbrev qg6: SearchData:= mkD 11998638080 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb313: Bound 11998638080 5:= cert (d:= qg6) (bn) (by decide +kernel)
lemma lb329: Bound 0x3cf00f000 5:=
  moveLB [(15,30),(3,34),(3,9),(3,35),(3,21),(3,31),(3,27),(3,32),(2,4),(2,10),(2,11),(2,23),(2,19),(2,25),(2,26),(1,28),(1,8),(1,5),(1,22),(1,7),(1,29),(1,20),(0,16),(0,6),(0,17),(0,18),(0,13),(0,24),(0,14)] lb313 (by decide +kernel)
lemma lb151: Bound 0x1c7000007 4:=
  moveLB [(11,29),(11,17),(11,35),(11,23),(10,28),(10,16),(10,34),(10,22),(8,26),(8,14),(8,32),(8,20),(6,27),(6,13),(6,30),(6,21),(6,7),(6,24),(6,15),(6,31),(6,18),(6,9),(6,25),(6,12),(6,33),(6,19),(0,3),(0,1)] lb78 (by decide +kernel)
abbrev qfL: SearchData:= mkD YN22 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb154: Bound YN22 4:= cert (d:= qfL) (bn) (by decide +kernel)
lemma lb156: Bound 0x2cb00b000 4:=
  moveLB xs4 lb154 (by decide +kernel)
lemma lb159: Bound 0x34d00d000 4:=
  moveLB [(1,2),(7,8),(13,14),(18,24),(19,26),(20,25),(21,27),(22,28),(23,29),(31,32)] lb154 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb498: Bound 16357847055 8:= cert (d:= qgL) (bc lb305 (bc lb316 (bc lb321 (bc lb230 (bc lb327 (bc lb102 (bc lb109 (bc lb158 (bc lb161 (bc lb311 (bc lb324 (bc lb329 (bc lb151 (bc lb156 (bc lb157 (bc lb159 (bn))))))))))))))))) (by decide +kernel)
lemma lb525: Bound 0xbae02e02e 8:=
  moveLB [(24,27),(24,29),(24,28),(18,21),(18,23),(18,22),(15,35),(15,16),(15,30),(14,32),(13,31),(12,33),(12,17),(12,34),(6,9),(6,11),(6,10),(0,3),(0,5),(0,4)] lb498 (by decide +kernel)
lemma lb513: Bound 0x9e7027027 7:=
  moveLB [(25,27),(25,28),(25,26),(23,35),(20,31),(20,21),(20,34),(19,33),(19,22),(19,32),(18,30),(5,17),(5,11),(1,15),(1,10),(1,2),(1,13),(1,9),(1,4),(1,14),(1,7),(1,3),(1,16),(1,8),(0,12),(0,6)] lb485 (by decide +kernel)
abbrev qgh: SearchData:= mkD 788721711 7 [(654471207,7),(218157069,6)] INPUTS
def xs100: List (ℕ × ℕ):= [(32,33),(32,35),(32,34),(26,27),(26,29),(26,28),(20,21),(20,23),(20,22),(9,17),(9,10),(9,14),(8,15),(8,11),(8,16),(7,13),(6,12),(2,3),(2,5),(2,4)]
lemma lb265: Bound 0x27027027 6:=
  moveLB xs100 lb251 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb426: Bound 788721711 7:= cert (d:= qgh) (bc lb265 (bc lb109 (bn))) (by decide +kernel)
lemma lb373: Bound 0x9a6026026 6:=
  moveLB [(14,32),(14,20),(13,35),(13,22),(13,15),(13,31),(13,23),(13,16),(13,33),(13,19),(13,17),(13,34),(13,21),(12,30),(12,18),(9,25),(9,11),(9,28),(8,26),(7,29),(7,10),(7,27),(6,24),(1,5),(1,4),(1,3)] lb199 (by decide +kernel)
lemma lb383: Bound 0xb2c02c02c 6:=
  moveLB xs124 lb309 (by decide +kernel)
lemma lb392: Bound 0xbae00002e 6:=
  moveLB [(16,17),(16,23),(16,20),(16,32),(16,34),(14,35),(14,22),(8,33),(8,10),(8,15),(8,11),(8,21),(3,7),(3,27),(3,6),(2,31),(2,28),(2,12),(2,5),(2,19),(2,26),(2,30),(2,4),(2,13),(2,29),(2,18),(0,1),(0,25),(0,24)] lb197 (by decide +kernel)
lemma lb184: Bound 0xb2c00002c 5:=
  moveLB [(17,34),(17,19),(17,26),(16,31),(16,20),(16,29),(15,30),(15,21),(15,24),(14,35),(14,22),(14,25),(13,32),(13,23),(13,28),(12,33),(12,18),(12,27),(3,6),(2,11),(2,4),(2,7),(1,8),(1,5),(1,10),(0,9)] lb82 (by decide +kernel)
abbrev qgR: SearchData:= mkD 46182346795 6 [(9318435,5),(44023582720,4)] INPUTS
lemma lb93: Bound 0x8e3023 4:=
  moveLB [(33,35),(33,34),(27,29),(27,28),(21,23),(21,22),(9,17),(9,10),(9,15),(9,11),(9,16),(8,14),(7,13),(6,12),(3,5),(3,4)] lb83 (by decide +kernel)
lemma lb56: Bound 0xa40029000 3:=
  moveLB [(4,19),(4,33),(4,10),(4,18),(4,15),(4,11),(4,24),(4,14),(4,5),(4,25),(4,32),(1,31),(1,34),(1,22),(1,21),(1,9),(1,6),(1,12),(1,17),(1,29),(1,26),(1,2),(0,13),(0,35),(0,28),(0,20),(0,3),(0,7),(0,30),(0,16),(0,23),(0,27),(0,8)] lb2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb516: Bound 46182346795 6:= cert (d:= qgR) (bc lb93 (bc lb56 (bn))) (by decide +kernel)
lemma lb518: Bound 0xaeb02b02b 6:=
  moveLB xs4 lb516 (by decide +kernel)
abbrev qgS: SearchData:= mkD 46182349504 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb517: Bound 46182349504 6:= cert (d:= qgS) (bn) (by decide +kernel)
lemma lb519: Bound 0xb6d02d02d 6:=
  moveLB xs7 lb517 (by decide +kernel)
abbrev qga: SearchData:= mkD 12513327 6 [(10383399,6),(YN50,6)] INPUTS
abbrev qfV: SearchData:= mkD 7079643 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb206: Bound 7079643 5:= cert (d:= qfV) (bn) (by decide +kernel)
lemma lb211: Bound 0x9e7027 5:=
  moveLB xs100 lb206 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb416: Bound 12513327 6:= cert (d:= qga) (bc lb211 (bc lb200 (bn))) (by decide +kernel)
lemma lb453: Bound 0xbc002f02f 6:=
  moveLB xs150 lb416 (by decide +kernel)
abbrev qgp: SearchData:= mkD 51254394927 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb454: Bound 51254394927 6:= cert (d:= qgp) (bn) (by decide +kernel)
abbrev qgq: SearchData:= mkD 51254587392 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb455: Bound 51254587392 6:= cert (d:= qgq) (bn) (by decide +kernel)
lemma lb378: Bound 0xaaa02a02a 5:=
  moveLB xs123 lb308 (by decide +kernel)
lemma lb381: Bound 0xaeb02b000 5:=
  moveLB [(21,30),(21,27),(21,35),(18,24),(18,29),(18,23),(15,31),(12,25),(12,17),(12,19),(9,34),(7,16),(6,28),(6,11),(6,22),(4,8),(3,32),(1,14),(0,26),(0,5),(0,20)] lb313 (by decide +kernel)
lemma lb273: Bound 0x2d02d02d 5:=
  moveLB xs44 lb212 (by decide +kernel)
def xs93: List (ℕ × ℕ):= [(19,33),(19,29),(19,22),(19,32),(19,25),(19,21),(19,35),(19,28),(19,20),(19,31),(19,27),(19,23),(19,34),(19,26),(18,30),(18,24),(7,15),(7,11),(7,16),(7,8),(7,13),(7,9),(7,17),(7,10),(7,14),(6,12),(1,3),(1,5),(1,4),(1,2)]
lemma lb385: Bound 0xb4002d02d 5:=
  moveLB xs93 lb206 (by decide +kernel)
lemma lb386: Bound 0xb6d00002d 5:=
  moveLB [(14,30),(14,21),(14,29),(14,16),(14,31),(14,20),(14,24),(14,15),(14,35),(14,22),(14,25),(12,33),(12,23),(12,28),(12,13),(12,32),(12,18),(12,27),(12,17),(12,34),(12,19),(12,26),(2,6),(2,3),(2,11),(2,4),(2,7),(0,9),(0,5),(0,10),(0,1),(0,8)] lb201 (by decide +kernel)
lemma lb387: Bound 0xb6d02d000 5:=
  moveLB [(21,30),(21,27),(21,35),(18,24),(18,29),(18,23),(9,34),(6,28),(6,11),(6,22),(5,19),(5,12),(5,26),(4,7),(4,16),(4,8),(3,31),(3,15),(3,32),(1,13),(1,14),(1,2),(0,25),(0,17),(0,20)] lb313 (by decide +kernel)
lemma lb389: Bound 0xb8002e02e 5:=
  moveLB [(14,32),(14,26),(14,20),(12,33),(12,25),(12,23),(12,16),(12,30),(12,27),(12,19),(12,17),(12,34),(12,24),(12,21),(12,13),(12,35),(12,28),(12,18),(12,15),(12,31),(12,29),(12,22),(6,9),(6,7),(6,11),(6,10),(0,3),(0,1),(0,5),(0,4)] lb200 (by decide +kernel)
lemma lb393: Bound 0xbae02e000 5:=
  moveLB [(9,16),(4,6),(4,34),(4,11),(4,22),(4,7),(4,28),(4,8),(3,12),(3,33),(3,17),(3,21),(3,13),(3,27),(3,14),(1,24),(1,32),(1,5),(1,18),(1,31),(1,29),(1,20),(0,30),(0,35),(0,23),(0,19),(0,25),(0,26),(0,2)] lb313 (by decide +kernel)
lemma lb111: Bound 0xe00e00e 4:=
  moveLB [(31,32),(31,33),(13,14),(13,15),(5,29),(5,23),(5,11),(4,28),(4,22),(4,10),(1,26),(1,21),(1,7),(1,2),(1,27),(1,19),(1,8),(1,3),(1,25),(1,20),(1,9),(0,24),(0,18),(0,6)] lb78 (by decide +kernel)
abbrev rs550: List St:= (qhz.sublists.filter (okRoot b12 b16 b155 9)).map (fun l => ⟨0,Nat.sub b155 (sumC l),l⟩)
abbrev qhl (k: ℕ) (s: St): Bool:= !noptF 0xbef02f02f 0x20602102b 0x9e900e004 b12 b16 k s.ls s.pz s.ws
def qfE: St:= ⟨0,0x9228a28a28a18618a18a28a28618618618a28a18a28628618618a2861860820,[pW8,pW9,pW10,pW13,pW14,pW15]⟩
def qfF: St:= ⟨0,0x8e28e28a28e18628618a28e28618a18618618a1861861860861862861820820,[pW8,pW9,pW11,pW13,pW14,pW15]⟩
def qfG: St:= ⟨0,0x8e28a28e28a18a18618a28a28628618628618e28618a1860862862861820820,[pW8,pW10,pW11,pW13,pW14,pW15]⟩
def qfH: St:= ⟨0,0x8e38a38a38a28618628a38a28a18618618618a1861861860861862861820820,[pW9,pW10,pW11,pW13,pW14,pW15]⟩
def qfI: St:= ⟨0,0x8e28a28a28a18618618a28a28618618618618a1861861860861862861820820,[pW8,pW9,pW10,pW11,pW13,pW14,pW15]⟩
set_option maxRecDepth 100000 in
lemma rt550: rs550 = [qfE,qfF,qfG,qfH,qfI]:= rfl
set_option maxRecDepth 100000 in
lemma qeH: qhl 9 qfE = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeI: qhl 9 qfF = true:= by decide +kernel
abbrev h54:= kidsL 0xbef02f02f b12 b16 8 qfG
set_option maxRecDepth 100000 in
lemma h54p0: (h54.take 10).all (qhl 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h54p1: (h54.drop 10).all (qhl 8) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeJ: qhl 9 qfG = true:= foldK 0xbef02f02f 0x20602102b 0x9e900e004 b12 b16 6 qfG (by decide +kernel) (af h54 (qhl 8) 10 h54p0 (h54p1))
set_option maxRecDepth 100000 in
lemma qeK: qhl 9 qfH = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeL: qhl 9 qfI = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qht: rs550.all (qhl 9) = true:= by
  rw [rt550]
  simp only [List.all_cons,List.all_nil,qeH,qeI,qeJ,qeK,qeL,Bool.and_self]
lemma lb550: Bound 0xbef02f02f 9:= prove_submat qh8 (bc lb498 (bc lb525 (bc lb513 (bc lb426 (bc lb305 (bc lb316 (bc lb321 (bc lb230 (bc lb327 (bc lb373 (bc lb265 (bc lb383 (bc lb275 (bc lb392 (bc lb102 (bc lb109 (bc lb158 (bc lb161 (bc lb134 (bc lb140 (bc lb184 (bc lb518 (bc lb519 (bc lb453 (bc lb454 (bc lb455 (bc lb311 (bc lb324 (bc lb329 (bc lb378 (bc lb381 (bc lb273 (bc lb385 (bc lb386 (bc lb387 (bc lb389 (bc lb393 (bc lb151 (bc lb156 (bc lb157 (bc lb159 (bc lb111 (bn))))))))))))))))))))))))))))))))))))))))))) qht
lemma lb556: Bound 0xefb03b03b 9:=
  moveLB xs98 lb550 (by decide +kernel)
lemma lb546: Bound 0x7df0007df 10:=
  moveLB [(24,29),(24,27),(17,33),(17,18),(16,34),(16,22),(15,30),(15,23),(14,32),(14,20),(13,31),(13,19),(12,35),(12,21),(6,11),(6,9),(0,5),(0,3)] lb541 (by decide +kernel)
lemma lb557: Bound 0xf7d03df40 9:=
  moveLB [(31,32),(31,34),(25,26),(25,28),(19,20),(19,22),(13,14),(13,16),(5,11),(3,9),(1,8),(1,4),(1,7),(1,2),(1,10),(0,6)] lb550 (by decide +kernel)
abbrev qgX: SearchData:= mkD 29451202587 9 [(29444124699,9),(28998217755,8),(29451202560,8),(20724920339,8),(28360417306,8),(323825683,7),(20719939603,7),(27263078425,7),(28353601562,7),(28360310810,7),(453095451,7),(29444014107,7),(318844947,6),(323825664,6),(419532825,6),(27262976025,6),(28353495066,6),(28360310784,6),(460173339,7),(29451091995,7),(11998638091,7),(27269632025,7),(YN18,6),(11995754507,6),(11998638080,6),(20724842515,6),(20724920320,6),(426086425,6),(27269529625,6),(443129882,6),(28360417280,6),(7188507,6),(460173312,6),(28991139867,6),(28998107163,6),(29444124672,6),(29451091968,6),(YN22,5),(11995754496,5),(5058579,5),(20719861779,5),(26843648025,5)] INPUTS
lemma lb505: Bound 0x6db01b01b 8:=
  moveLB xs98 lb498 (by decide +kernel)
lemma lb502: Bound 0x6c06db01b 7:=
  moveLB xs98 lb495 (by decide +kernel)
abbrev qgO: SearchData:= mkD 29451202560 7 [(323825664,6),(28360310784,6),(11998638080,6),(20724920320,6),(28360417280,6),(460173312,6),(29444124672,6),(29451091968,6),(YN22,5),(11995754496,5),(27263078400,5),(51130368,4),(10907811840,4),(318844928,4),(28353495040,4),(27269632000,5)] INPUTS
def xs92: List (ℕ × ℕ):= [(17,23),(17,35),(15,18),(15,31),(14,22),(14,32),(14,16),(14,20),(14,34),(13,21),(13,30),(12,19),(12,33),(11,29),(10,26),(8,28),(6,25),(6,9),(6,24),(6,7),(6,27),(2,4),(0,1),(0,3)]
lemma lb174: Bound 0x69a680000 5:=
  moveLB xs92 lb82 (by decide +kernel)
lemma lb336: Bound 0x4d34d3000 5:=
  moveLB [(10,31),(10,17),(7,13),(7,16),(7,34),(7,35),(7,11),(5,8),(5,19),(5,12),(5,28),(5,33),(4,32),(4,23),(4,6),(4,25),(4,15),(2,20),(2,18),(2,24),(2,27),(2,3),(1,14),(1,22),(1,30),(1,29),(1,9),(0,26),(0,21)] lb204 (by decide +kernel)
lemma lb352: Bound 0x69a69a000 5:=
  moveLB [(10,13),(10,34),(10,17),(7,31),(7,35),(7,11),(4,12),(4,28),(4,14),(4,22),(4,15),(2,18),(2,27),(1,30),(1,29),(1,8),(1,19),(1,33),(1,5),(1,6),(1,25),(1,32),(1,23),(1,9),(0,24),(0,26),(0,20),(0,21),(0,3)] lb204 (by decide +kernel)
lemma lb255: Bound 0x1b6db000 5:=
  moveLB xs51 lb204 (by decide +kernel)
lemma lb359: Bound 0x6db01b000 5:=
  moveLB [(15,30),(10,11),(10,23),(10,19),(10,25),(10,28),(9,35),(9,21),(9,31),(9,27),(9,34),(7,29),(7,22),(6,17),(6,18),(6,13),(6,24),(6,16),(3,32),(1,26),(1,4),(1,8),(1,5),(1,20),(0,14)] lb313 (by decide +kernel)
lemma lb360: Bound 0x6db6c0000 5:=
  moveLB [(17,23),(17,35),(12,19),(12,33),(12,14),(12,22),(12,30),(12,13),(12,21),(12,32),(12,16),(12,18),(12,31),(12,15),(12,20),(12,34),(11,29),(6,25),(6,9),(6,26),(6,10),(6,24),(6,7),(6,27),(6,8),(6,28),(0,1),(0,3),(0,2),(0,4)] lb204 (by decide +kernel)
def xs90: List (ℕ × ℕ):= [(31,34),(31,32),(23,29),(21,27),(19,28),(19,20),(19,25),(19,22),(19,26),(18,24),(13,16),(13,14),(7,10),(7,8),(1,4),(1,2)]
lemma lb171: Bound 0x659019000 4:=
  moveLB xs90 lb154 (by decide +kernel)
lemma lb51: Bound 0x28a280000 3:=
  moveLB [(11,23),(11,35),(11,17),(11,29),(10,22),(10,34),(10,16),(10,28),(6,19),(6,33),(6,14),(6,24),(6,7),(6,21),(6,32),(6,12),(6,25),(6,9),(6,20),(6,30),(6,13),(6,27),(6,8),(6,18),(6,31),(6,15),(6,26),(0,1),(0,3),(0,2)] lb2 (by decide +kernel)
lemma lb31: Bound 0x13013000 3:=
  moveLB [(11,31),(11,17),(11,34),(11,23),(11,30),(11,29),(11,33),(7,13),(7,16),(7,22),(7,18),(7,24),(7,27),(7,9),(6,25),(6,15),(6,10),(6,19),(6,12),(6,28),(6,21),(5,32),(0,26),(0,3),(0,8),(0,1),(0,14),(0,4),(0,20)] lb2 (by decide +kernel)
lemma lb54: Bound 0x69a000000 3:=
  moveLB [(11,19),(11,33),(10,13),(10,34),(10,17),(10,22),(10,15),(7,31),(7,35),(7,23),(7,21),(7,9),(4,12),(4,28),(4,14),(1,30),(1,29),(1,20),(1,3),(1,6),(1,25),(1,32),(1,5),(1,18),(1,27),(1,8),(0,24),(0,26),(0,2)] lb2 (by decide +kernel)
abbrev qg7: SearchData:= mkD 27269632000 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb345: Bound 27269632000 4:= cert (d:= qg7) (bn) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb508: Bound 29451202560 7:= cert (d:= qgO) (bc lb117 (bc lb174 (bc lb313 (bc lb336 (bc lb352 (bc lb255 (bc lb359 (bc lb360 (bc lb154 (bc lb156 (bc lb171 (bc lb17 (bc lb51 (bc lb31 (bc lb54 (bc lb345 (bn))))))))))))))))) (by decide +kernel)
lemma lb443: Bound 0x4d34d3013 7:=
  moveLB [(24,26),(24,27),(18,20),(18,21),(11,17),(11,35),(10,16),(10,34),(9,12),(9,32),(8,15),(8,30),(7,13),(7,31),(6,14),(6,33),(0,2),(0,3)] lb424 (by decide +kernel)
lemma lb448: Bound 0x69a69a01a 7:=
  moveLB [(6,30),(7,31),(8,32),(9,33),(10,34),(11,35)] lb424 (by decide +kernel)
lemma lb236: Bound 0x134d3013 6:=
  moveLB xs51 lb197 (by decide +kernel)
lemma lb333: Bound 0x4d3013013 6:=
  moveLB [(17,35),(17,23),(12,32),(12,22),(12,15),(12,31),(12,18),(12,14),(12,34),(12,21),(12,13),(12,30),(12,20),(12,16),(12,33),(12,19),(11,29),(6,26),(6,10),(6,27),(6,7),(6,24),(6,8),(6,28),(6,9),(6,25),(0,2),(0,4),(0,3),(0,1)] lb199 (by decide +kernel)
lemma lb341: Bound 0x659019019 6:=
  moveLB [(31,34),(31,32),(23,29),(21,27),(19,28),(19,20),(19,25),(19,22),(19,26),(18,24),(13,16),(13,14),(5,11),(3,9),(1,10),(1,2),(1,7),(1,4),(1,8),(0,6)] lb309 (by decide +kernel)
lemma lb349: Bound 0x69a01a01a 6:=
  moveLB [(1,3),(2,4),(6,24),(7,27),(8,28),(9,25),(10,26),(11,29),(13,15),(14,16),(18,30),(19,33),(20,34),(21,31),(22,32),(23,35)] lb199 (by decide +kernel)
lemma lb350: Bound 0x69a68001a 6:=
  moveLB xs92 lb197 (by decide +kernel)
lemma lb357: Bound 0x6db00001b 6:=
  moveLB [(5,19),(5,28),(5,14),(5,30),(3,7),(3,27),(3,8),(3,33),(3,11),(3,21),(3,10),(3,15),(3,6),(2,31),(2,29),(2,20),(2,34),(2,17),(2,18),(2,4),(2,13),(2,24),(0,1),(0,25),(0,26),(0,32),(0,35),(0,23),(0,22),(0,16),(0,12)] lb197 (by decide +kernel)
lemma lb169: Bound 0x659000019 5:=
  moveLB [(17,35),(17,23),(17,29),(12,33),(12,19),(12,28),(12,14),(12,30),(12,21),(12,25),(12,16),(12,32),(12,18),(12,27),(12,13),(12,34),(12,20),(12,24),(12,15),(12,31),(12,22),(12,26),(5,11),(0,9),(0,1),(0,10),(0,2),(0,6),(0,3),(0,7),(0,4),(0,8)] lb82 (by decide +kernel)
lemma lb173: Bound 0x69a00001a 5:=
  moveLB [(23,35),(22,32),(20,34),(18,31),(18,21),(18,30),(18,19),(18,33),(11,29),(11,17),(9,24),(9,13),(8,28),(8,14),(8,10),(8,26),(8,16),(7,27),(7,12),(6,25),(6,15),(2,4),(0,1),(0,3)] lb80 (by decide +kernel)
abbrev qgz: SearchData:= mkD 460173339 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb473: Bound 460173339 6:= cert (d:= qgz) (bn) (by decide +kernel)
def xs193: List (ℕ × ℕ):= [(0,3),(6,9),(12,33),(13,31),(14,32),(15,30),(16,34),(17,35),(18,21),(24,27)]
lemma lb506: Bound 0x6db6c001b 6:=
  moveLB xs193 lb473 (by decide +kernel)
abbrev qgm: SearchData:= mkD 11998638091 6 [(11998638080,6)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb440: Bound 11998638091 6:= cert (d:= qgm) (bc lb313 (bn)) (by decide +kernel)
abbrev qgo: SearchData:= mkD 27269632025 6 [(426086425,6)] INPUTS
lemma lb245: Bound 0x19659019 5:=
  moveLB xs113 lb204 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb446: Bound 27269632025 6:= cert (d:= qgo) (bc lb245 (bn)) (by decide +kernel)
lemma lb334: Bound 0x4d34c0013 5:=
  moveLB [(3,19),(3,28),(3,9),(3,20),(3,34),(3,11),(3,14),(3,30),(3,5),(3,13),(3,24),(2,31),(2,29),(2,15),(2,18),(2,4),(2,7),(2,26),(2,33),(2,23),(2,16),(2,6),(0,1),(0,25),(0,27),(0,21),(0,22),(0,10),(0,8),(0,32),(0,35),(0,17),(0,12)] lb200 (by decide +kernel)
lemma lb343: Bound 0x659640019 5:=
  moveLB [(10,21),(4,19),(4,28),(4,20),(4,34),(4,23),(4,16),(4,18),(3,7),(3,27),(3,8),(3,33),(3,11),(3,15),(3,6),(2,31),(2,29),(2,14),(2,30),(2,5),(2,13),(2,24),(0,1),(0,25),(0,26),(0,32),(0,35),(0,17),(0,12)] lb204 (by decide +kernel)
lemma lb249: Bound 0x1a69a01a 5:=
  moveLB [(5,31),(5,29),(5,32),(5,17),(5,33),(5,23),(5,34),(5,11),(5,30),(3,19),(3,28),(3,8),(3,12),(2,13),(2,27),(2,20),(2,16),(2,9),(2,18),(2,4),(2,7),(2,24),(0,1),(0,25),(0,26),(0,14),(0,15),(0,21),(0,22),(0,10),(0,6)] lb200 (by decide +kernel)
lemma lb207: Bound 0x6db01b 5:=
  moveLB xs98 lb200 (by decide +kernel)
def xs163: List (ℕ × ℕ):= [(23,35),(23,29),(20,34),(20,26),(20,22),(20,32),(20,28),(19,33),(19,25),(19,21),(19,31),(19,27),(18,30),(18,24),(14,16),(13,15),(8,10),(7,9),(2,4),(1,3)]
lemma lb353: Bound 0x6c001b01b 5:=
  moveLB xs163 lb200 (by decide +kernel)
lemma lb354: Bound 0x6c06c001b 5:=
  moveLB [(17,23),(17,35),(17,29),(16,20),(16,34),(16,26),(14,22),(14,32),(14,28),(12,19),(12,33),(12,24),(12,13),(12,21),(12,30),(12,25),(12,15),(12,18),(12,31),(12,27),(8,10),(6,7),(6,9),(2,4),(0,1),(0,3)] lb200 (by decide +kernel)
lemma lb88: Bound 0x4d3013 4:=
  moveLB [(23,32),(5,30),(5,11),(5,31),(5,17),(5,34),(5,29),(5,33),(2,18),(2,8),(2,19),(2,14),(2,22),(2,26),(2,21),(1,12),(1,10),(1,25),(1,15),(1,4),(1,24),(1,9),(0,6),(0,7),(0,13),(0,16),(0,28),(0,27),(0,3)] lb78 (by decide +kernel)
lemma lb165: Bound 0x4d3000013 4:=
  moveLB [(11,29),(11,17),(11,35),(11,23),(10,27),(10,13),(10,30),(10,20),(9,25),(9,12),(9,32),(9,22),(8,28),(8,15),(8,31),(8,18),(7,24),(7,14),(7,34),(7,21),(6,26),(6,16),(6,33),(6,19),(0,2),(0,4),(0,3),(0,1)] lb78 (by decide +kernel)
lemma lb167: Bound 0x640019019 4:=
  moveLB [(26,32),(26,35),(26,29),(17,28),(17,20),(17,31),(14,34),(14,23),(14,25),(13,16),(13,22),(13,19),(5,24),(5,8),(5,33),(4,18),(4,7),(4,15),(2,30),(2,11),(2,27),(1,12),(1,10),(1,21),(0,6),(0,9),(0,3)] lb78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb545: Bound 29451202587 9:= cert (d:= qgX) (bc lb505 (bc lb502 (bc lb508 (bc lb443 (bc lb448 (bc lb236 (bc lb333 (bc lb341 (bc lb349 (bc lb350 (bc lb252 (bc lb357 (bc lb115 (bc lb117 (bc lb121 (bc lb169 (bc lb173 (bc lb174 (bc lb473 (bc lb506 (bc lb440 (bc lb446 (bc lb308 (bc lb311 (bc lb313 (bc lb334 (bc lb336 (bc lb245 (bc lb343 (bc lb249 (bc lb352 (bc lb207 (bc lb255 (bc lb353 (bc lb354 (bc lb359 (bc lb360 (bc lb154 (bc lb156 (bc lb88 (bc lb165 (bc lb167 (bn))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgZ: SearchData:= mkD 50478379055 8 [(YN34,8),(49404370990,8),(46182346795,7),(12513327,7),(50466058287,7),(YN18,6),(YN50,6),(YN37,6),(YN43,6),(10383399,6),(45108338730,6),(46182346752,6),(48318566445,6),(12247086,6),(49392312366,6),(49404182574,6)] INPUTS
lemma lb523: Bound 0xb80bae02e 7:=
  moveLB xs97 lb495 (by decide +kernel)
def xs101: List (ℕ × ℕ):= [(30,35),(30,34),(30,32),(24,29),(24,28),(24,26),(18,23),(18,22),(18,20),(12,17),(12,16),(12,14),(6,11),(6,10),(6,8),(0,5),(0,4),(0,2)]
lemma lb376: Bound 0xa80aaa02a 5:=
  moveLB xs101 lb308 (by decide +kernel)
lemma lb380: Bound 0xac0aeb000 5:=
  moveLB [(0,20),(1,14),(3,32),(4,8),(5,26),(6,22),(7,16),(9,34),(11,28),(12,19),(15,31),(17,25),(21,30),(23,24),(27,35)] lb313 (by decide +kernel)
lemma lb215: Bound 0xbae02e 5:=
  moveLB [(30,31),(30,35),(30,34),(24,25),(24,29),(24,28),(15,21),(14,20),(13,23),(13,16),(13,18),(12,19),(12,17),(12,22),(6,7),(6,11),(6,10),(0,1),(0,5),(0,4)] lb200 (by decide +kernel)
lemma lb391: Bound 0xb80b8002e 5:=
  moveLB [(14,20),(14,32),(14,26),(12,19),(12,33),(12,29),(12,16),(12,18),(12,31),(12,27),(12,17),(12,22),(12,30),(12,25),(12,15),(12,23),(12,34),(12,24),(12,13),(12,21),(12,35),(12,28),(6,7),(6,9),(6,11),(6,10),(0,1),(0,3),(0,5),(0,4)] lb200 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb549: Bound 50478379055 8:= cert (d:= qgZ) (bc lb495 (bc lb523 (bc lb516 (bc lb416 (bc lb453 (bc lb308 (bc lb200 (bc lb324 (bc lb326 (bc lb211 (bc lb376 (bc lb380 (bc lb385 (bc lb215 (bc lb389 (bc lb391 (bn))))))))))))))))) (by decide +kernel)
abbrev qh3: SearchData:= mkD 51254590447 10 [(788724719,10),(51254587439,10)] INPUTS
abbrev b21: Nat:= 0xffffffffffffffffffffffff
abbrev b25: Nat:= 0x9249238e38e38e38a28a38e38e38e38e38e38a28a28a28a28a28a28a1861820
def ln538: List (ℕ × ℕ):= [(251720655,9),(YN54,9),(654473703,8),(788721711,8),(788724672,8),(117469639,7),(184595147,7),(218157901,7),(YN39,7),(251719695,7),(251720640,7),(YN55,7),(654471207,7),(654473664,7),(704817834,7),(738380588,7),(771940398,7),(771943296,7),(117440967,6),(117469191,6),(117469632,6),(YN126,6),(218157069,6),(YN40,6),(YN128,6),(YN56,6),(YN105,6),(YN59,6),(YN57,6),(721599211,7),(755161965,7),(195567,7),(62415,6),(251659215,6),(654313959,6),(721599168,6),(755159085,6),(191406,6),(771754926,6),(184550091,5),(218104653,5),(58254,5)]
abbrev pv26:Nat:=0x40000000000041000000041000040000040001000000001000000
def pW17:W:=⟨47,0xffffffff,0x10101010101010101010101,0xfefefefe,0x101010101010101fefefefe,pv26,0,pv26⟩
abbrev pv23:Nat:=0x1000000000001000040001000040001000001000040000000040000
def pW18:W:=⟨3008,0xffffffff00000000,0x20202020202020202020202,0xfdfdfdfd00000000,0x2020202fdfdfdfd02020202,pv23,0,pv23⟩
abbrev pv11:Nat:=0x1041000001040000000000001040000001000000000000000000000000000
def pW19:W:=⟨0x2f000,0xffff0000000000000000,0x1c1c1c1c1c1c1c1c1c1c1c1c,0xe3e30000000000000000,0x1c1ce3e31c1c1c1c1c1c1c1c,pv11,0,pv11⟩
abbrev pv3:Nat:=0x40000040000001040000000000000000000000000000000000000000000000
def pW20:W:=⟨0x2f000000,0xffff00000000000000000000,0xe0e0e0e0e0e0e0e0e0e0e0e0,0x1f1f00000000000000000000,0x1f1fe0e0e0e0e0e0e0e0e0e0,pv3,0,pv3⟩
abbrev pv4:Nat:=0x40001040000000000001041041040000000041041000040001000000000040
def pW21:W:=⟨0x1001041,0xff000000ff000000ff,0x202020202020202020202020,0xdf000000df000000df,0x202020df202020df202020df,pv4,0,pv4⟩
abbrev pv12:Nat:=0x1000001000000001001000000001000000000040000000000040000000000
def pW22:W:=⟨0x2002082,0xff0000000000000000ff00,0x60606060606060606060606,0xf90000000000000000f900,0x6f90606060606060606f906,pv12,0,pv12⟩
abbrev pv16:Nat:=0x40000040000000040040000000040000000001000000000001000000000
def pW23:W:=⟨0x4004104,0xff0000000000ff0000000000,0x90909090909090909090909,0xf60000000000f60000000000,0xf60909090909f60909090909,pv16,0,pv16⟩
abbrev pv27:Nat:=0x1000000000001041000001041000000041040000000040001000
def pW24:W:=⟨0x8008208,0xff000000ff0000,0x505050505050505050505050,0xaf000000af0000,0x5050505050af505050af5050,pv27,0,pv27⟩
abbrev pv5:Nat:=0x41040000000041000000000000041041041000000000001041041040000001
def pW25:W:=⟨0x20020820,0xff00ff000000ff000000,0x808080808080808080808080,0x7f007f0000007f000000,0x80807f807f8080807f808080,pv5,0,pv5⟩
def qhv: List W:= [pW17,pW18,pW19,pW20,pW21,pW22,pW23,pW24,pW25]
set_option maxRecDepth 100000 in
lemma qh6: checkNode 0x2f02fbef 0x6021b6b 0x2900e084 b21 b16 b25 9 ln538 qhv = true:= by decide +kernel
abbrev qgC: SearchData:= mkD 654473703 7 [(654471207,7),(654473664,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb476: Bound 654473703 7:= cert (d:= qgC) (bc lb265 (bc lb266 (bn))) (by decide +kernel)
lemma lb427: Bound 0x2f02fbc0 7:=
  moveLB [(0,6),(1,8),(2,7),(3,9),(4,10),(5,11),(13,14),(19,20),(25,26),(31,32)] lb426 (by decide +kernel)
abbrev qgu: SearchData:= mkD 11451115 6 [(2929355,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb465: Bound 11451115 6:= cert (d:= qgu) (bc lb198 (bn)) (by decide +kernel)
lemma lb478: Bound 0x2b02baeb 6:=
  moveLB xs4 lb465 (by decide +kernel)
lemma lb480: Bound 0x2d02db6d 6:=
  moveLB xs7 lb465 (by decide +kernel)
abbrev qg9: SearchData:= mkD 195567 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb415: Bound 195567 6:= cert (d:= qg9) (bn) (by decide +kernel)
abbrev qg1: SearchData:= mkD 251659215 5 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb229: Bound 251659215 5:= cert (d:= qg1) (bn) (by decide +kernel)
lemma lb264: Bound 0x270009e7 5:=
  moveLB xs36 lb229 (by decide +kernel)
lemma lb271: Bound 0x2b02bac0 5:=
  moveLB xs43 lb212 (by decide +kernel)
lemma lb196: Bound 0x2ebae 5:=
  moveLB xs97 lb195 (by decide +kernel)
def xs125: List (ℕ × ℕ):= [(30,33),(30,35),(30,34),(24,27),(24,29),(24,28),(18,21),(18,23),(18,22),(12,15),(12,17),(12,16),(6,9),(6,11),(6,10),(0,3),(0,5),(0,4)]
lemma lb274: Bound 0x2e000bae 5:=
  moveLB xs125 lb229 (by decide +kernel)
lemma lb106: Bound 0xb0002cb 4:=
  moveLB xs4 lb83 (by decide +kernel)
lemma lb108: Bound 0xd00034d 4:=
  moveLB xs7 lb83 (by decide +kernel)
abbrev rs538: List St:= (qhv.sublists.filter (okRoot b21 b16 b25 9)).map (fun l => ⟨0,Nat.sub b25 (sumC l),l⟩)
abbrev qhh (k: ℕ) (s: St): Bool:= !noptF 0x2f02fbef 0x6021b6b 0x2900e084 b21 b16 k s.ls s.pz s.ws
def qfb: St:= ⟨0,0x9228a28e18618a38a18618618618a1861861861861820861862861860820820,[pW17,pW18,pW19,pW22,pW23,pW24]⟩
def qfc: St:= ⟨0,0x8e38e38a18628e28618618618628e1861862861861820861862861860820820,[pW17,pW18,pW20,pW22,pW23,pW24]⟩
def qfd: St:= ⟨0,0x8e28a28a28618a28618628618a18a28618a18628618218618a2861860860820,[pW17,pW19,pW20,pW22,pW23,pW24]⟩
def qfe: St:= ⟨0,0x8e28a28a18a18a28618618a28618a18a28618a1861860862862861861820820,[pW18,pW19,pW20,pW22,pW23,pW24]⟩
def qff: St:= ⟨0,0x8e28a28a18618a28618618618618a1861861861861820861862861860820820,[pW17,pW18,pW19,pW20,pW22,pW23,pW24]⟩
set_option maxRecDepth 100000 in
lemma rt538: rs538 = [qfb,qfc,qfd,qfe,qff]:= rfl
set_option maxRecDepth 100000 in
lemma qee: qhh 9 qfb = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qef: qhh 9 qfc = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeg: qhh 9 qfd = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qeh: qhh 9 qfe = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qei: qhh 9 qff = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qhr: rs538.all (qhh 9) = true:= by
  rw [rt538]
  simp only [List.all_cons,List.all_nil,qee,qef,qeg,qeh,qei,Bool.and_self]
lemma lb538: Bound 0x2f02fbef 9:= prove_submat qh6 (bc lb468 (bc lb482 (bc lb476 (bc lb426 (bc lb427 (bc lb222 (bc lb224 (bc lb226 (bc lb227 (bc lb230 (bc lb231 (bc lb262 (bc lb265 (bc lb266 (bc lb269 (bc lb272 (bc lb275 (bc lb276 (bc lb101 (bc lb102 (bc lb103 (bc lb107 (bc lb109 (bc lb110 (bc lb133 (bc lb134 (bc lb135 (bc lb138 (bc lb140 (bc lb478 (bc lb480 (bc lb415 (bc lb195 (bc lb229 (bc lb264 (bc lb271 (bc lb273 (bc lb196 (bc lb274 (bc lb106 (bc lb108 (bc lb78 (bn))))))))))))))))))))))))))))))))))))))))))) qhr
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb558: Bound 51254590447 10:= cert (d:= qh3) (bc lb538 (bc lb550 (bn))) (by decide +kernel)
abbrev b29: Nat:= 0x9249238e38e38e38e38e28a28e38e38e38e38e38e38e28a28a28a2861860860
def ln539: List (ℕ × ℕ):= [(255652800,9),(647653760,8),(784001920,9),(119304640,8),(664697280,8),(788724672,8),(187478720,7),(238609280,7),(251720640,7),(654473664,7),(664694784,7),(715827840,7),(771943296,7),(YN45,6),(117469632,6),(119275968,6),(119304192,6),(YN49,6),(YN126,6),(238551936,6),(10119552,6),(YN105,6),(647498112,6),(647651328,6),(11184768,6),(YN59,6),(732871360,7),(12516288,7),(801042432,7),(3994560,6),(255591360,6),(255651840,6),(10385856,6),(664537536,6),(11451072,6),(721599168,6),(12249984,6),(783813504,6),(783998976,6),(234939264,5),(620910912,5),(51130560,5)]
abbrev pv19:Nat:=0x1000000000040001000000040000000001000000001000000000000000
def pW26:W:=⟨3008,0xfffffffffff,pv29,0xffdffbff7fe,0x100200400801ffdffbff7fe,pv19,0,pv19⟩
abbrev pv22:Nat:=0x40000040001000000000001000040000040000000000000000000000
def pW27:W:=⟨0x2f000,0x3fffff00000000000,0xe01c0380700e01c0380700e,0x3f8ff100000000000,0xe01c03bf8ff101c0380700e,pv22,0,pv22⟩
abbrev pv13:Nat:=0x1040000040000000000000040000040001000001001000041000040000000
def pW28:W:=⟨0xbc0000,YN155,0xf01e03c0780f01e03c0780f0,0x1c3c0000000000000000,0xf01e1c3c780f01e03c0780f0,pv13,0,pv13⟩
abbrev pv24:Nat:=0x1001001000040040001000001000040000040000000000000000000
def pW29:W:=⟨0x2f000000,0x7ffffe0000000000000000000,pv32,0xff1fe0000000000000000000,0xff1ffc0380700e01c0380700,pv24,0,pv24⟩
abbrev pv17:Nat:=0x41041000000000000000041041041040000000001040000040000001040
def pW30:W:=⟨0x1041040,0x7ff000000007ff,0x1102204408811022044088110,0x6ef000000006ef,0x110220440886ef220440886ef,pv17,0,pv17⟩
abbrev pv14:Nat:=0x1000000000000000000000000000000000000000000000000000000000000
def pW31:W:=⟨0x2082080,0xfffffc0000000000000000,0x300600c0180300600c01803,0xff9ff00000000000000000,0x3ff9ff00180300600c01803,pv14,0,pv14⟩
abbrev pv6:Nat:=0x40000000041000000000001041000000001040000000040000001000000000
def pW32:W:=⟨0x4104100,0x7ff00000000000000003ff800,0x240480901202404809012024,0x7db00000000000000003ed800,0x7db04809012024048093ed824,pv6,0,pv6⟩
abbrev pv7:Nat:=0x41000000000041000000000000041041000001041040001040000001040040
def pW33:W:=⟨0x8208200,0x1ffc00000,0x2484909212424849092124248,0x16dc00000,0x248490921242484916dd24248,pv7,0,pv7⟩
abbrev pv8:Nat:=0x40040000000000041040000000000000041041041040000001041000040001
def pW34:W:=⟨0x20820800,0x3ff800ffe00000000,0x4809012024048090120240480,0x1bf8006fe00000000,0x480901201bfc806ff20240480,pv8,0,pv8⟩
def qhw: List W:= [pW26,pW27,pW28,pW29,pW30,pW31,pW32,pW33,pW34]
set_option maxRecDepth 100000 in
lemma qh7: checkNode 0x2fbefbc0 0x60a1b40 0x29b4e080 b12 b16 b29 9 ln539 qhw = true:= by decide +kernel
lemma lb483: Bound 0x2ebaeb80 8:=
  moveLB xs97 lb469 (by decide +kernel)
lemma lb270: Bound 0x2aaaaa80 6:=
  moveLB xs101 lb225 (by decide +kernel)
lemma lb97: Bound 0xaaaa80 5:=
  moveLB [(30,35),(30,34),(30,32),(30,33),(24,29),(24,28),(24,26),(24,27),(18,23),(18,22),(18,20),(18,21),(12,17),(12,16),(12,14),(12,15),(6,11),(6,10),(6,8),(6,9),(0,5),(0,4),(0,2),(0,3)] lb82 (by decide +kernel)
abbrev qgE: SearchData:= mkD 732871360 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb479: Bound 732871360 6:= cert (d:= qgE) (bn) (by decide +kernel)
abbrev qgb: SearchData:= mkD 12516288 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb417: Bound 12516288 6:= cert (d:= qgb) (bn) (by decide +kernel)
abbrev qgi: SearchData:= mkD 801042432 6 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb428: Bound 801042432 6:= cert (d:= qgi) (bn) (by decide +kernel)
lemma lb214: Bound 0xaebac0 5:=
  moveLB xs31 lb212 (by decide +kernel)
lemma lb216: Bound 0xbaeb80 5:=
  moveLB xs97 lb201 (by decide +kernel)
lemma lb277: Bound 0x2eb80b80 5:=
  moveLB xs125 lb232 (by decide +kernel)
lemma lb278: Bound 0x2ebae000 5:=
  moveLB xs65 lb204 (by decide +kernel)
lemma lb132: Bound 0x25025940 4:=
  moveLB [(33,35),(33,34),(31,32),(21,29),(21,22),(21,27),(21,23),(21,28),(20,25),(19,26),(18,24),(5,10),(5,15),(4,9),(4,17),(3,11),(3,16),(1,8),(1,13),(1,2),(1,7),(1,14),(0,6),(0,12)] lb83 (by decide +kernel)
abbrev rs539: List St:= (qhw.sublists.filter (okRoot b12 b16 b29 9)).map (fun l => ⟨0,Nat.sub b29 (sumC l),l⟩)
abbrev qhi (k: ℕ) (s: St): Bool:= !noptF 0x2fbefbc0 0x60a1b40 0x29b4e080 b12 b16 k s.ls s.pz s.ws
def qfg: St:= ⟨0,0x8a18e28a38628628a28e18a18628618628a18a18618a18608218a1820820820,[pW26,pW27,pW28,pW31,pW32,pW33]⟩
def qfh: St:= ⟨0,0x8a29228a28a18618a28a18618a18618a18a28618628628608628a1860820820,[pW26,pW27,pW29,pW31,pW32,pW33]⟩
def qfi: St:= ⟨0,0x8a18e28e28618a18a38a18618618628618e18618a18618608218a1820820820,[pW26,pW28,pW29,pW31,pW32,pW33]⟩
def qfj: St:= ⟨0,0x8a18e38a28618618e28a28618618a18618a18628618618618218a1820820820,[pW27,pW28,pW29,pW31,pW32,pW33]⟩
def qfk: St:= ⟨0,0x8a18e28a28618618a28a18618618618618a18618618618608218a1820820820,[pW26,pW27,pW28,pW29,pW31,pW32,pW33]⟩
set_option maxRecDepth 100000 in
lemma rt539: rs539 = [qfg,qfh,qfi,qfj,qfk]:= rfl
set_option maxRecDepth 100000 in
lemma qej: qhi 9 qfg = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qek: qhi 9 qfh = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qel: qhi 9 qfi = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qem: qhi 9 qfj = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qen: qhi 9 qfk = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qhs: rs539.all (qhi 9) = true:= by
  rw [rt539]
  simp only [List.all_cons,List.all_nil,qej,qek,qel,qem,qen,Bool.and_self]
lemma lb539: Bound 0x2fbefbc0 9:= prove_submat qh7 (bc lb469 (bc lb263 (bc lb483 (bc lb223 (bc lb477 (bc lb427 (bc lb225 (bc lb228 (bc lb231 (bc lb266 (bc lb268 (bc lb270 (bc lb276 (bc lb82 (bc lb103 (bc lb104 (bc lb105 (bc lb85 (bc lb107 (bc lb113 (bc lb95 (bc lb135 (bc lb136 (bc lb137 (bc lb97 (bc lb138 (bc lb479 (bc lb417 (bc lb428 (bc lb201 (bc lb232 (bc lb233 (bc lb212 (bc lb267 (bc lb214 (bc lb271 (bc lb216 (bc lb277 (bc lb278 (bc lb112 (bc lb132 (bc lb59 (bn))))))))))))))))))))))))))))))))))))))))))) qhs
lemma lb281: Bound 0x33033033 6:=
  moveLB [(3,5),(6,12),(7,13),(8,14),(9,17),(10,16),(11,15),(21,23),(27,29),(33,35)] lb251 (by decide +kernel)
lemma lb257: Bound 0x1c70071c 6:=
  moveLB [(31,33),(31,32),(31,34),(5,11),(5,29),(5,17),(5,23),(1,9),(1,26),(1,16),(1,19),(1,3),(1,8),(1,28),(1,13),(1,21),(1,2),(1,10),(1,25),(1,15),(1,20),(1,4),(1,7),(1,27),(1,14),(1,22),(0,6),(0,24),(0,12),(0,18)] lb199 (by decide +kernel)
lemma lb512: Bound 0x79e780780 8:=
  moveLB [(17,23),(17,35),(14,20),(14,32),(12,19),(12,33),(12,16),(12,18),(12,31),(12,15),(12,22),(12,30),(12,13),(12,21),(12,34),(11,29),(8,26),(7,27),(7,10),(7,24),(6,25),(6,9),(6,28),(0,1),(0,3),(0,4)] lb469 (by decide +kernel)
abbrev qgU: SearchData:= mkD 460175067 9 [(453097179,9),(7190235,8),(460064475,8),(460175040,8),(187478731,8),(323826899,8),(443131546,8),(2929355,7),(184595147,7),(187478720,7),(323749075,7),(323825683,7),(323826880,7),(436315802,7),(443025050,7),(452986587,7),(453095451,7),(453097152,7),(460064448,7),(YN49,6),(YN126,6),(318768339,6),(318844947,6),(323749056,6),(323825664,6),(419532825,6),(419534400,6),(436209306,6),(443025024,6),(460173339,7),(426088025,7),(318846163,6),(419534425,6),(426086425,6),(426088000,6),(443129882,6),(443131520,6),(7079643,6),(7188507,6),(7190208,6),(460173312,6),(51130563,6)] INPUTS
abbrev qgt: SearchData:= mkD 7190235 7 [(2929355,7),(YN49,6),(7079643,6),(7188507,6),(7190208,6),(2884299,5),(4981971,5),(5058579,5),(6817434,5),(798915,5),(786627,4),(798723,4),(798912,4),(2622090,4),(2884288,4),(5059795,5)] INPUTS
lemma lb208: Bound 0x6db6c0 5:=
  moveLB xs31 lb204 (by decide +kernel)
def xs33: List (ℕ × ℕ):= [(23,32),(11,31),(8,19),(5,30),(5,17),(5,34),(5,29),(5,33),(4,24),(4,15),(2,18),(2,14),(2,22),(2,26),(2,21),(1,6),(1,13),(1,10),(1,25),(1,9),(0,12),(0,16),(0,28),(0,27),(0,3)]
lemma lb87: Bound 0x4c04d3 4:=
  moveLB xs33 lb78 (by decide +kernel)
lemma lb90: Bound 0x68069a 4:=
  moveLB [(17,34),(17,29),(17,32),(17,23),(17,30),(14,22),(14,24),(12,16),(12,28),(12,26),(12,20),(12,18),(11,31),(6,13),(6,10),(6,25),(6,8),(6,19),(5,33),(1,9),(0,15),(0,4),(0,27),(0,2),(0,21)] lb78 (by decide +kernel)
lemma lb1: Bound 0xc3003 3:=
  moveLB [(6,12),(7,13),(8,14),(9,15),(10,16),(11,17)] lb0 (by decide +kernel)
lemma lb4: Bound 0x28028a 3:=
  moveLB [(30,33),(30,32),(24,27),(24,26),(18,21),(18,20),(12,15),(12,14),(6,9),(6,8),(0,3),(0,2)] lb0 (by decide +kernel)
lemma lb5: Bound 0x2c02c0 3:=
  moveLB [(0,8),(1,20),(3,14),(4,26),(5,32),(7,18),(9,12),(10,24),(11,30),(13,21),(16,27),(17,33),(22,25),(23,31),(29,34)] lb2 (by decide +kernel)
abbrev qfT: SearchData:= mkD 5059795 4 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb202: Bound 5059795 4:= cert (d:= qfT) (bn) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb464: Bound 7190235 7:= cert (d:= qgt) (bc lb198 (bc lb85 (bc lb206 (bc lb207 (bc lb208 (bc lb83 (bc lb87 (bc lb88 (bc lb90 (bc lb57 (bc lb0 (bc lb1 (bc lb2 (bc lb4 (bc lb5 (bc lb202 (bn))))))))))))))))) (by decide +kernel)
abbrev qgy: SearchData:= mkD 460064475 7 [(452986587,7),(460064448,7)] INPUTS
lemma lb254: Bound 0x1b6c06c0 6:=
  moveLB [(23,30),(23,29),(23,33),(18,24),(18,27),(18,21),(17,34),(12,28),(12,15),(12,22),(11,31),(10,13),(6,25),(6,9),(6,19),(5,32),(4,14),(1,8),(0,26),(0,3),(0,20)] lb225 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb472: Bound 460064475 7:= cert (d:= qgy) (bc lb251 (bc lb254 (bn))) (by decide +kernel)
abbrev qgA: SearchData:= mkD 460175040 7 [(187478720,7),(323826880,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb474: Bound 460175040 7:= cert (d:= qgA) (bc lb225 (bc lb237 (bn))) (by decide +kernel)
abbrev qgd: SearchData:= mkD 187478731 7 [(187478720,7),(2929355,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb421: Bound 187478731 7:= cert (d:= qgd) (bc lb225 (bc lb198 (bn))) (by decide +kernel)
lemma lb235: Bound 0x134c04d3 6:=
  moveLB xs50 lb197 (by decide +kernel)
lemma lb248: Bound 0x1a68069a 6:=
  moveLB xs58 lb197 (by decide +kernel)
lemma lb122: Bound 0x19019640 5:=
  moveLB [(31,34),(31,32),(31,33),(23,29),(21,25),(21,22),(21,26),(19,28),(19,20),(19,27),(18,24),(13,16),(13,14),(13,15),(7,10),(7,8),(7,9),(1,4),(1,2),(1,3)] lb82 (by decide +kernel)
lemma lb423: Bound 0x19659659 6:=
  moveLB [(4,19),(4,28),(4,20),(4,16),(4,21),(4,34),(4,23),(4,10),(4,18),(3,31),(3,29),(3,8),(3,12),(2,13),(2,27),(2,32),(2,17),(2,9),(2,30),(2,5),(2,7),(2,24),(0,1),(0,25),(0,26),(0,14),(0,15),(0,33),(0,35),(0,11),(0,6)] lb418 (by decide +kernel)
lemma lb234: Bound 0x130134d3 5:=
  moveLB [(0,8),(1,26),(3,14),(4,20),(5,32),(7,24),(9,12),(10,18),(11,30),(13,27),(16,21),(17,33),(19,28),(23,34),(29,31)] lb232 (by decide +kernel)
lemma lb244: Bound 0x19019659 5:=
  moveLB [(3,19),(3,28),(3,32),(3,17),(3,9),(3,18),(3,4),(3,31),(3,29),(3,8),(3,12),(2,13),(2,27),(2,20),(2,16),(2,33),(2,23),(2,10),(2,30),(2,5),(2,7),(2,24),(0,1),(0,25),(0,26),(0,14),(0,15),(0,21),(0,22),(0,34),(0,35),(0,11),(0,6)] lb212 (by decide +kernel)
lemma lb246: Bound 0x19659640 5:=
  moveLB [(23,34),(11,30),(10,18),(5,31),(5,29),(5,32),(5,17),(5,33),(4,19),(4,28),(4,20),(4,16),(4,21),(2,13),(2,27),(1,25),(1,26),(1,14),(1,15),(1,3),(0,7),(0,24),(0,8),(0,12),(0,9)] lb204 (by decide +kernel)
lemma lb250: Bound 0x1a69a680 5:=
  moveLB [(17,34),(11,31),(10,13),(5,30),(5,29),(5,32),(5,23),(5,33),(4,12),(4,28),(4,14),(4,22),(4,15),(2,18),(2,27),(1,6),(1,25),(1,8),(1,19),(1,9),(0,24),(0,26),(0,20),(0,21),(0,3)] lb204 (by decide +kernel)
abbrev qfM: SearchData:= mkD 51130563 5 [(51130560,5)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb193: Bound 51130563 5:= cert (d:= qfM) (bc lb59 (bn)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb537: Bound 460175067 9:= cert (d:= qgU) (bc lb471 (bc lb464 (bc lb472 (bc lb474 (bc lb421 (bc lb422 (bc lb424 (bc lb198 (bc lb224 (bc lb225 (bc lb235 (bc lb236 (bc lb237 (bc lb247 (bc lb248 (bc lb251 (bc lb252 (bc lb253 (bc lb254 (bc lb85 (bc lb107 (bc lb114 (bc lb115 (bc lb116 (bc lb117 (bc lb121 (bc lb122 (bc lb123 (bc lb125 (bc lb473 (bc lb423 (bc lb234 (bc lb244 (bc lb245 (bc lb246 (bc lb249 (bc lb250 (bc lb206 (bc lb207 (bc lb208 (bc lb255 (bc lb193 (bn))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
abbrev qgF: SearchData:= mkD 766955565 6 [(218157069,6)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb481: Bound 766955565 6:= cert (d:= qgF) (bc lb109 (bn)) (by decide +kernel)
lemma lb489: Bound 0x39e79039 6:=
  moveLB xs98 lb481 (by decide +kernel)
lemma lb178: Bound 0xa40029a40 4:=
  moveLB [(19,33),(19,29),(19,22),(19,32),(19,25),(19,21),(19,35),(19,28),(19,20),(19,31),(19,27),(19,23),(19,34),(19,26),(18,30),(18,24),(1,9),(1,17),(1,4),(1,8),(1,13),(1,3),(1,11),(1,16),(1,2),(1,7),(1,15),(1,5),(1,10),(1,14),(0,6),(0,12)] lb83 (by decide +kernel)
lemma lb544: Bound 0x6db6c06db 9:=
  moveLB xs193 lb537 (by decide +kernel)
lemma lb203: Bound 0x5c05d7 6:=
  moveLB xs33 lb199 (by decide +kernel)
abbrev qh4: SearchData:= mkD 63366479611 9 [(63366475835,9),(7190235,8),(11184768,6),(28998219483,9),(62292471482,9),(28998108891,8),(28998217755,8),(15445690,8),(62292233914,8),(62292467770,8),(YN135,8),(45108341418,8),(2929355,7),(YN117,7),(YN36,7),(11184810,7),(45108169386,7),(45108341376,7),(YN49,6),(YN33,6),(45108169344,6),(46182349547,8),(15711995,8),(63351013115,8),(63366237947,8),(63366479552,8),(28991141595,7),(28998219456,7),(11451115,7),(46171077355,7),(46182173419,7),(46182346795,7),(46182349504,7),(62277267130,7),(62292471424,7),(15708219,7),(15711936,7),(63351009339,7),(63366237888,7),(YN136,6),(YN18,6),(7079643,6)] INPUTS
lemma lb554: Bound 0xec0efb03b 8:=
  moveLB xs98 lb549 (by decide +kernel)
abbrev qgW: SearchData:= mkD 28998219483 8 [(7190235,8),(28998108891,8)] INPUTS
lemma lb501: Bound 0x6c06c06db 7:=
  moveLB xs83 lb464 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb543: Bound 28998219483 8:= cert (d:= qgW) (bc lb464 (bc lb501 (bn))) (by decide +kernel)
lemma lb551: Bound 0xe80ebaeba 8:=
  moveLB xs188 lb543 (by decide +kernel)
lemma lb467: Bound 0xebaeba 7:=
  moveLB xs188 lb464 (by decide +kernel)
lemma lb531: Bound 0xe80e80eba 7:=
  moveLB [(18,21),(18,23),(18,20),(16,34),(16,28),(13,31),(13,25),(12,33),(12,29),(12,14),(12,30),(12,27),(12,17),(12,32),(12,24),(12,15),(12,35),(12,26),(6,9),(6,11),(6,8),(0,3),(0,5),(0,2)] lb464 (by decide +kernel)
lemma lb532: Bound 0xe80eba03a 7:=
  moveLB [(30,35),(30,32),(30,34),(24,29),(24,26),(24,28),(18,23),(18,20),(18,22),(12,17),(12,14),(12,16),(6,11),(6,8),(6,10),(0,5),(0,2),(0,4)] lb495 (by decide +kernel)
lemma lb452: Bound 0xa80aaaaaa 7:=
  moveLB xs101 lb438 (by decide +kernel)
lemma lb213: Bound 0xaaaaaa 6:=
  moveLB xs101 lb198 (by decide +kernel)
lemma lb375: Bound 0xa80a80aaa 6:=
  moveLB [(18,21),(18,23),(18,22),(18,20),(13,31),(13,25),(12,33),(12,29),(12,16),(12,32),(12,24),(12,15),(12,35),(12,28),(12,14),(12,30),(12,27),(12,17),(12,34),(12,26),(6,9),(6,11),(6,10),(6,8),(0,3),(0,5),(0,4),(0,2)] lb198 (by decide +kernel)
lemma lb377: Bound 0xa80aaaa80 6:=
  moveLB xs101 lb309 (by decide +kernel)
lemma lb180: Bound 0xa80a80a80 5:=
  moveLB [(20,23),(20,22),(18,21),(17,34),(17,26),(16,32),(16,29),(14,35),(14,28),(13,31),(13,25),(12,33),(12,24),(12,15),(12,30),(12,27),(8,11),(8,10),(6,9),(2,5),(2,4),(0,3)] lb82 (by decide +kernel)
abbrev qgY: SearchData:= mkD 46182349547 7 [(YN135,8)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb547: Bound 46182349547 7:= cert (d:= qgY) (bc lb438 (bn)) (by decide +kernel)
abbrev qgT: SearchData:= mkD 15711995 7 [(2929355,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb536: Bound 15711995 7:= cert (d:= qgT) (bc lb198 (bn)) (by decide +kernel)
abbrev qh0: SearchData:= mkD 63351013115 7 [(46171077355,7),(28991141595,7)] INPUTS
abbrev qgP: SearchData:= mkD 46171077355 6 [(46171077312,6),(44023582761,5),(YN136,6)] INPUTS
lemma lb379: Bound 0xac002bac0 5:=
  moveLB [(20,32),(20,26),(19,33),(19,29),(19,22),(19,31),(19,27),(19,23),(19,34),(19,25),(19,21),(19,35),(19,28),(18,30),(18,24),(2,8),(2,14),(1,9),(1,17),(1,4),(1,7),(1,15),(1,5),(1,10),(1,13),(1,3),(1,11),(1,16),(0,6),(0,12)] lb206 (by decide +kernel)
lemma lb177: Bound 0xa40029029 4:=
  moveLB xs93 lb83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb514: Bound 46171077355 6:= cert (d:= qgP) (bc lb379 (bc lb177 (bc lb306 (bn)))) (by decide +kernel)
abbrev qgM: SearchData:= mkD 28991141595 6 [(28991139867,6),(11811205824,5),(26843649600,5)] INPUTS
lemma lb152: Bound 0x2c000b2c0 4:=
  moveLB xs78 lb78 (by decide +kernel)
lemma lb168: Bound 0x640019640 4:=
  moveLB [(26,32),(26,35),(26,29),(17,28),(17,20),(17,31),(14,34),(14,23),(14,25),(13,16),(13,22),(13,19),(8,33),(8,11),(8,27),(7,15),(7,10),(7,21),(3,6),(2,30),(2,5),(2,24),(1,12),(1,4),(1,18)] lb78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb500: Bound 28991141595 6:= cert (d:= qgM) (bc lb353 (bc lb152 (bc lb168 (bn)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb552: Bound 63351013115 7:= cert (d:= qh0) (bc lb514 (bc lb500 (bn))) (by decide +kernel)
abbrev qh1: SearchData:= mkD 63366237947 7 [(YN117,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb553: Bound 63366237947 7:= cert (d:= qh1) (bc lb307 (bn)) (by decide +kernel)
abbrev qh2: SearchData:= mkD 63366479552 7 [(YN36,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb555: Bound 63366479552 7:= cert (d:= qh2) (bc lb309 (bn)) (by decide +kernel)
abbrev qgN: SearchData:= mkD 28998219456 6 [(26843649600,5)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb503: Bound 28998219456 6:= cert (d:= qgN) (bc lb168 (bn)) (by decide +kernel)
abbrev qgQ: SearchData:= mkD 46182173419 6 [(YN117,7)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb515: Bound 46182173419 6:= cert (d:= qgQ) (bc lb307 (bn)) (by decide +kernel)
lemma lb530: Bound 0xe8003aeba 6:=
  moveLB xs188 lb500 (by decide +kernel)
lemma lb533: Bound 0xe80ebae80 6:=
  moveLB xs188 lb503 (by decide +kernel)
lemma lb419: Bound 0xefb03b 6:=
  moveLB xs98 lb416 (by decide +kernel)
lemma lb420: Bound 0xefbec0 6:=
  moveLB xs31 lb418 (by decide +kernel)
lemma lb456: Bound 0xec003b03b 6:=
  moveLB xs163 lb416 (by decide +kernel)
abbrev qgr: SearchData:= mkD 63366237888 6 [(YN33,6)] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb457: Bound 63366237888 6:= cert (d:= qgr) (bc lb153 (bn)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb559: Bound 63366479611 9:= cert (d:= qh4) (bc lb554 (bc lb464 (bc lb97 (bc lb543 (bc lb551 (bc lb501 (bc lb502 (bc lb467 (bc lb531 (bc lb532 (bc lb438 (bc lb452 (bc lb198 (bc lb307 (bc lb309 (bc lb213 (bc lb375 (bc lb377 (bc lb85 (bc lb153 (bc lb180 (bc lb547 (bc lb536 (bc lb552 (bc lb553 (bc lb555 (bc lb500 (bc lb503 (bc lb465 (bc lb514 (bc lb515 (bc lb516 (bc lb517 (bc lb530 (bc lb533 (bc lb419 (bc lb420 (bc lb456 (bc lb457 (bc lb306 (bc lb308 (bc lb206 (bn))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)
lemma lb526: Bound 0xcf3033033 7:=
  moveLB [(25,26),(23,35),(22,34),(21,33),(20,31),(19,32),(18,30),(5,17),(5,11),(4,16),(4,10),(3,15),(3,9),(1,14),(1,7),(1,2),(1,13),(1,8),(0,12),(0,6)] lb485 (by decide +kernel)
lemma lb527: Bound 0xd75035d40 7:=
  moveLB [(0,12),(1,13),(2,14),(3,15),(4,16),(5,17),(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)] lb485 (by decide +kernel)
lemma lb209: Bound 0x78079e 6:=
  moveLB [(23,32),(17,34),(17,29),(17,30),(14,22),(14,26),(14,18),(12,16),(12,28),(12,24),(11,31),(8,19),(6,13),(6,10),(6,25),(5,33),(2,21),(1,9),(0,15),(0,4),(0,27)] lb199 (by decide +kernel)
lemma lb280: Bound 0x33000cf3 6:=
  moveLB [(3,5),(9,11),(15,17),(21,23),(27,29),(33,35)] lb251 (by decide +kernel)
lemma lb92: Bound 0x8c08e3 4:=
  moveLB xs36 lb83 (by decide +kernel)
abbrev qgn: SearchData:= mkD 27263080025 7 [(27263078425,7),(419534400,6),(27263080000,7),(419532825,6),(27262976025,6),(27262977600,6),(419534425,6),(27262977625,6),(26843648025,5),(26843649600,5),(27263078400,5),(YN41,4),(9663713856,4),(285213777,4),(285282321,4),(285283392,4)] INPUTS
lemma lb342: Bound 0x659019640 6:=
  moveLB xs90 lb309 (by decide +kernel)
lemma lb170: Bound 0x659000640 5:=
  moveLB [(17,35),(17,23),(17,29),(12,33),(12,19),(12,28),(12,14),(12,30),(12,21),(12,25),(12,16),(12,32),(12,18),(12,27),(12,13),(12,34),(12,20),(12,24),(12,15),(12,31),(12,22),(12,26),(6,9),(6,7),(6,10),(6,8),(0,3),(0,1),(0,4),(0,2)] lb82 (by decide +kernel)
lemma lb340: Bound 0x659000659 5:=
  moveLB [(5,7),(5,27),(5,14),(5,30),(4,19),(4,28),(4,20),(4,34),(4,23),(4,10),(4,21),(4,16),(4,18),(2,31),(2,29),(2,8),(2,33),(2,17),(2,6),(2,3),(2,13),(2,24),(0,1),(0,25),(0,26),(0,32),(0,35),(0,11),(0,9),(0,15),(0,12)] lb212 (by decide +kernel)
lemma lb46: Bound 0x240009009 3:=
  moveLB [(23,35),(23,29),(22,34),(22,28),(21,32),(21,25),(20,31),(20,27),(19,33),(19,26),(18,30),(18,24),(11,17),(10,16),(7,15),(7,8),(7,13),(7,9),(7,14),(6,12),(1,3),(1,2)] lb0 (by decide +kernel)
lemma lb47: Bound 0x240009240 3:=
  moveLB [(23,35),(23,29),(22,34),(22,28),(21,32),(21,25),(20,31),(20,27),(19,33),(19,26),(18,30),(18,24),(5,11),(5,17),(4,10),(4,16),(3,8),(3,13),(2,7),(2,15),(1,9),(1,14),(0,6),(0,12)] lb0 (by decide +kernel)
lemma lb28: Bound 0x11011011 3:=
  moveLB [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(13,16),(13,15),(13,14),(5,11),(2,7),(2,4),(2,9),(1,10),(1,3),(1,8),(0,6)] lb2 (by decide +kernel)
lemma lb29: Bound 0x11011440 3:=
  moveLB [(31,34),(31,33),(31,32),(23,29),(20,25),(20,22),(20,27),(19,28),(19,21),(19,26),(18,24),(13,16),(13,15),(13,14),(7,10),(7,9),(7,8),(1,4),(1,3),(1,2)] lb2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb444: Bound 27263080025 7:= cert (d:= qgn) (bc lb341 (bc lb122 (bc lb342 (bc lb121 (bc lb169 (bc lb170 (bc lb244 (bc lb340 (bc lb167 (bc lb168 (bc lb171 (bc lb46 (bc lb47 (bc lb27 (bc lb28 (bc lb29 (bn))))))))))))))))) (by decide +kernel)
lemma lb490: Bound 0x39e79e40 6:=
  moveLB [(0,6),(1,7),(2,10),(3,9),(4,8),(5,11),(14,16),(20,22),(26,28),(32,34)] lb481 (by decide +kernel)
lemma lb129: Bound 0x230008e3 4:=
  moveLB [(33,35),(33,34),(21,29),(21,22),(21,27),(21,23),(21,28),(20,26),(19,25),(18,24),(15,17),(15,16),(9,11),(9,10),(3,5),(3,4)] lb83 (by decide +kernel)
abbrev qg8: SearchData:= mkD 53435436145 4 [(822086769,4)] INPUTS
abbrev qfK: SearchData:= mkD 822086769 3 [] INPUTS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb141: Bound 822086769 3:= cert (d:= qfK) (bn) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lb394: Bound 53435436145 4:= cert (d:= qg8) (bc lb141 (bn)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cmw560: ∀ t ∈ qhp.lanes,StockBound t.1 INPUTS (t.2-1):= (bc lb548 (bc lb542 (bc lb541 (bc lb540 (bc lb556 (bc lb546 (bc lb557 (bc lb545 (bc lb485 (bc lb283 (bc lb549 (bc lb558 (bc lb539 (bc lb281 (bc lb282 (bc lb257 (bc lb512 (bc lb288 (bc lb537 (bc lb481 (bc lb489 (bc lb93 (bc lb178 (bc lb544 (bc lb513 (bc lb70 (bc lb203 (bc lb131 (bc lb559 (bc lb526 (bc lb125 (bc lb527 (bc lb209 (bc lb107 (bc lb280 (bc lb92 (bc lb177 (bc lb444 (bc lb538 (bc lb486 (bc lb490 (bc lb129 (bc lb121 (bc lb265 (bc lb394 (bc lb303 (bc lb153 (bc lb85 (bn)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev qac: SearchData:= {qhp with inputs:= qab}
abbrev b175: Nat:= 0x41000000001040000000040041000000000001000000041001001000040001000040000
def w560_0: W:= ⟨63,0xfffffffffffffffffffff,YN98,0xffffe7ffff3ffff9ffffc,YN99,b175,0,b175⟩
abbrev b190: Nat:= 0x41000000001000000000040000041000041040000000040001040040001000000
def w560_1: W:= ⟨4032,YN156,YN96,YN157,YN97,b190,0,b190⟩
abbrev b209: Nat:= 0x1041000040000000041001001000041040040000000001041000000001000040000000
def w560_2: W:= ⟨0x3f000,YN141,YN91,YN142,YN92,b209,0,b209⟩
abbrev b228: Nat:= 0x1041040001041001040040040040041001000000040000040040000001041001000
def w560_3: W:= ⟨0xfc0000,YN132,YN88,YN133,YN89,b228,0,b228⟩
abbrev b250: Nat:= YN32
def w560_4: W:= ⟨0x3f000000,YN100,YN80,YN101,YN81,b250,0,b250⟩
abbrev b314: Nat:= 0x1001001040041000000040000040040001001040040040000000001001000000000
def w560_7: W:= ⟨0x82082082,YN124,YN82,YN125,YN83,b314,0,b314⟩
abbrev b336: Nat:= 0x41001001041000041041040001041000000041041001000001040000040040001000000
def w560_8: W:= ⟨0x104104104,YN106,YN62,YN107,YN63,b336,0,b336⟩
abbrev b358: Nat:= 0x41040040040000041000040040041041000040000040001040000041000000040000
def w560_9: W:= ⟨0x208208208,YN64,YN84,YN65,YN66,b358,0,b358⟩
abbrev b380: Nat:= 0x41040040040001001040040000000040001001040040000000001041000000000000041
def w560_10: W:= ⟨0x410410410,YN102,YN67,YN103,YN68,b380,0,b380⟩
def qcx: St:= ⟨0,0x8e28a38a38e38a18a28e28e48648618e38e18628e38e28a29228a18218a2860820861820,[w560_0,w560_1,w560_2,w560_3,w560_4,w560_7,w560_8,w560_9,w560_10]⟩
abbrev b404: Nat:= YN23
abbrev b408: Nat:= 0x820820820820820820820820820820820820820820820820820820820820820820820820
abbrev qhm (k: ℕ) (s: St): Bool:= !noptF YN123 0x2160a1b6b 0xde9f5e494 b404 b408 k s.ls s.pz s.ws
set_option maxRecDepth 100000 in
lemma qcr: qhm 13 qcx = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcj: RootFree YN2 qab 13 qab:= oneCert (d:= qac) (state:= qcx) (liftL (A:= qab) cmw560 (by decide +kernel)) (by decide +kernel) rfl qcr
abbrev qae: SearchData:= {qhp with inputs:= qad}
abbrev b274: Nat:= 0x40000041041041000041041001000041040000041041040041041000041000000041000
def w560_5: W:= ⟨0xfc0000000,YN69,YN70,YN85,YN86,b274,0,b274⟩
def qcy: St:= ⟨0,0x8e38e38628a28608a38e18a48638628a38a18638e28a18628e1860822861860820820861,[w560_0,w560_1,w560_2,w560_3,w560_5,w560_7,w560_8,w560_9,w560_10]⟩
set_option maxRecDepth 100000 in
lemma qcs: qhm 13 qcy = true:= by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qck: RootFree YN2 qad 13 qad:= oneCert (d:= qae) (state:= qcy) (liftL (A:= qad) cmw560 (by decide +kernel)) (by decide +kernel) rfl qcs
abbrev Yg27:List (Nat × Nat):= [(44023585344,5),(29451202587,10),(66521915200,10),(YN33,6),(620759397,5),(YN49,6),(42530402343,8),(903306560,8),(44023582761,5),(788724719,10),(937393600,10),(50478379055,9),(6030807,7),(33806092255,11),(869216256,7),(7866270,7),(903089525,8),(YN126,6),(49404373934,11),(9177315,5),(869010624,7),(YN0,11),(855846963,7)]
abbrev Yl27:List (Nat × Nat):= [(45108338688,8),(10119590,9),(988524160,10),(920128950,10)]
abbrev Yd27: SearchData:= mkD YN2 13 (Yg27++Yl27) qaf
def YK18 (a b c : Nat): W:= ⟨0x3f,0xfffffffffffffffffffff,YN98,0xffffe7ffff3ffff9ffffc,YN99,a,b,c⟩
def YK19 (a b c : Nat): W:= ⟨0xfc0,YN156,YN96,YN157,YN97,a,b,c⟩
def YK20 (a b c : Nat): W:= ⟨0x3f000,YN141,YN91,YN142,YN92,a,b,c⟩
def YK21 (a b c : Nat): W:= ⟨0x3f000000,YN100,YN80,YN101,YN81,a,b,c⟩
def YK22 (a b c : Nat): W:= ⟨0xfc0000000,YN69,YN70,YN85,YN86,a,b,c⟩
def YK23 (a b c : Nat): W:= ⟨0x82082082,YN124,YN82,YN125,YN83,a,b,c⟩
def YK24 (a b c : Nat): W:= ⟨0x104104104,YN106,YN62,YN107,YN63,a,b,c⟩
def YK25 (a b c : Nat): W:= ⟨0x208208208,YN64,YN84,YN65,YN66,a,b,c⟩
def YK26 (a b c : Nat): W:= ⟨0x410410410,YN102,YN67,YN103,YN68,a,b,c⟩
def uwqcl: List W:= [YK18 YN169 0 YN169,YK19 YN175 0 YN175,YK20 YN164 0 YN164,YK21 YN172 0 YN172,YK22 YN165 0 YN165,YK23 0x1000000000001040001001001 0 0x1000000000001040001001001,YK24 YN170 0 YN170,YK25 YN166 0 YN166,YK26 YN173 0 YN173]
def usqcl : St := ⟨0,0x238e49668a6a229e59a68a69238e89659e89e38e8-sumC uwqcl,uwqcl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n0: StockBound 9052160 qaf 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n1: StockBound 36516274176 qaf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n2: StockBound 11182080 qaf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n3: StockBound 45108338688 qaf 7:= Yz [(9052160,4),(36516274176,5),(11182080,5)] (bc Y27n0 (bc Y27n1 (bc Y27n2 (bn)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n4: StockBound 10119552 qaf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n5: StockBound 8915072 qaf 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n6: StockBound 10117120 qaf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n7: StockBound 9054336 qaf 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n8: StockBound 10119590 qaf 8:= Yz [(10119552,7),(9052160,4),(8915072,4),(10117120,5),(9054336,5)] (bc Y27n4 (bc Y27n0 (bc Y27n5 (bc Y27n6 (bc Y27n7 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n9: StockBound 852172800 qaf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n10: StockBound 851971200 qaf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n11: StockBound 11184768 qaf 6:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n12: StockBound 15445632 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n13: StockBound 852176000 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n14: StockBound 988524160 qaf 9:= Yz [(852172800,7),(851971200,7),(11184768,7),(15445632,8),(852176000,8)] (bc Y27n9 (bc Y27n10 (bc Y27n11 (bc Y27n12 (bc Y27n13 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n15: StockBound 920128896 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n16: StockBound 851971250 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n17: StockBound 647498150 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n18: StockBound 886050100 qaf 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y27n19: StockBound 920128950 qaf 9:= Yz [(851971200,7),(920128896,8),(851971250,8),(647498150,8),(886050100,8)] (bc Y27n10 (bc Y27n15 (bc Y27n16 (bc Y27n17 (bc Y27n18 (bn)))))) (by decide +kernel)
def upqcl:Nat := YN23
def uqqcl:Nat := 0x20820820820820820820820820820820820820820
abbrev ufqcl (k:Nat) (s:St) := !noptF YN2 YN87 YN53 upqcl uqqcl k s.ls s.pz s.ws
abbrev ugqcl := kidsL YN2 upqcl uqqcl 12 usqcl
set_option maxRecDepth 100000 in
lemma ugqclp0 : (ugqcl.take 2).all (ufqcl 12) = true := by decide +kernel
abbrev ugqclp1g := (((ugqcl.drop 2).take 1).flatMap (kidsL YN2 upqcl uqqcl 11))
set_option maxRecDepth 100000 in
lemma ugqclp1gp0 : (ugqclp1g.take 3).all (ufqcl 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqclp1gp1 : ((ugqclp1g.drop 3).take 1).all (ufqcl 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqclp1gp2 : (ugqclp1g.drop 4).all (ufqcl 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqclp1 : ((ugqcl.drop 2).take 1).all (ufqcl 12) = true := splitStep YN2 YN87 YN53 upqcl uqqcl 9 ((ugqcl.drop 2).take 1) (by decide +kernel) (af ugqclp1g (ufqcl 11) 3 ugqclp1gp0 (an ugqclp1g (ufqcl 11) 3 1 ugqclp1gp1 (ugqclp1gp2)))
set_option maxRecDepth 100000 in
lemma ugqclp2 : ((ugqcl.drop 3).take 3).all (ufqcl 12) = true := by decide +kernel
abbrev ugqclp3g := (((ugqcl.drop 6).take 1).flatMap (kidsL YN2 upqcl uqqcl 11))
set_option maxRecDepth 100000 in
lemma ugqclp3gp0 : (ugqclp3g.take 5).all (ufqcl 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqclp3gp1 : (ugqclp3g.drop 5).all (ufqcl 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqclp3 : ((ugqcl.drop 6).take 1).all (ufqcl 12) = true := splitStep YN2 YN87 YN53 upqcl uqqcl 9 ((ugqcl.drop 6).take 1) (by decide +kernel) (af ugqclp3g (ufqcl 11) 5 ugqclp3gp0 (ugqclp3gp1))
set_option maxRecDepth 100000 in
lemma ugqclp4 : (ugqcl.drop 7).all (ufqcl 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqcl : ufqcl 13 usqcl = true := foldK YN2 YN87 YN53 upqcl uqqcl 10 usqcl (by decide +kernel) (af ugqcl (ufqcl 12) 2 ugqclp0 (an ugqcl (ufqcl 12) 2 1 ugqclp1 (an ugqcl (ufqcl 12) 3 3 ugqclp2 (an ugqcl (ufqcl 12) 6 1 ugqclp3 (ugqclp4)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcl : RootFree YN2 qaf 13 qaf := oneCert (d := Yd27) (state := usqcl) (Yu (L:= Yg27) (R:= Yl27) (liftL (A:= qaf) (bc lb178 (bc lb545 (bc lb557 (bc lb153 (bc lb131 (bc lb85 (bc lb513 (bc lb486 (bc lb177 (bc lb538 (bc lb540 (bc lb549 (bc lb203 (bc lb546 (bc lb283 (bc lb209 (bc lb485 (bc lb107 (bc lb548 (bc lb92 (bc lb282 (bc lb542 (bc lb281 (bn)))))))))))))))))))))))) (by decide +kernel)) (bc Y27n3 (bc Y27n8 (bc Y27n14 (bc Y27n19 (bn)))))) (by decide +kernel) rfl stepqcl
abbrev qai: SearchData:= {qhp with inputs:= qah}
def qcz: St:= ⟨0,0x8a38e48628e28608a28e28a48648618e38e18a28a28a1863922860821862860860820820,[w560_0,w560_1,w560_3,w560_4,w560_5,w560_7,w560_8,w560_9,w560_10]⟩
abbrev h56:= kidsL YN123 b404 b408 12 qcz
set_option maxRecDepth 100000 in
lemma h56p0: (h56.take 4).all (qhm 12) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h56p1: (h56.drop 4).all (qhm 12) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma qct: qhm 13 qcz = true:= foldK YN123 0x2160a1b6b 0xde9f5e494 b404 b408 10 qcz (by decide +kernel) (af h56 (qhm 12) 4 h56p0 (h56p1))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcm: RootFree YN2 qah 13 qah:= oneCert (d:= qai) (state:= qcz) (liftL (A:= qah) cmw560 (by decide +kernel)) (by decide +kernel) rfl qct
abbrev Yl29:List (Nat × Nat):= [(851971200,8),(738380588,8)]
abbrev Yd29: SearchData:= mkD YN2 13 (qhp.lanes++Yl29) qaj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n0: StockBound 805309440 qaj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n1: StockBound 570427520 qaj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n2: StockBound 8915072 qaj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n3: StockBound 838864000 qaj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n4: StockBound 817892352 qaj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n5: StockBound 851971200 qaj 7:= Yz [(805309440,4),(570427520,4),(8915072,4),(838864000,5),(817892352,5)] (bc Y29n0 (bc Y29n1 (bc Y29n2 (bc Y29n3 (bc Y29n4 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n6: StockBound 604129536 qaj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n7: StockBound 603982116 qaj 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n8: StockBound 738380544 qaj 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n9: StockBound 604129572 qaj 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n10: StockBound YN60 qaj 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y29n11: StockBound 738380588 qaj 7:= Yz [(604129536,5),(603982116,5),(738380544,6),(604129572,6),(YN60,4)] (bc Y29n6 (bc Y29n7 (bc Y29n8 (bc Y29n9 (bc Y29n10 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcn: RootFree YN2 qaj 13 qaj:= singleCompact (d:= Yd29) (Yu (L:= qhp.lanes) (R:= Yl29) (liftL (A:= qaj) cmw560 (by decide +kernel)) (bc Y29n5 (bc Y29n11 (bn)))) (by decide +kernel)
abbrev Yl30:List (Nat × Nat):= [(48536670253,8),(704817834,8),(62143041593,8),(YN128,8),(285212689,4)]
abbrev Yd30: SearchData:= mkD YN2 13 (qhp.lanes++Yl30) qal
def YK27 (a b c : Nat): W:= ⟨0xfc0000,YN132,YN88,YN133,YN89,a,b,c⟩
def uwqco: List W:= [YK19 YN71 0 YN71,YK20 YN72 0 YN72,YK27 YN73 0 YN73,YK21 YN32 0 YN32,YK22 YN74 0 YN74,YK23 YN75 0 YN75,YK24 YN76 0 YN76,YK25 YN77 0 YN77,YK26 YN90 0 YN90]
def usqco : St := ⟨0,0x299659659e79a89a7a26963968a269e6967963a26a258e8a269a39a49a69a38a49a58e38a38e28a2-sumC uwqco,uwqco⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n0: StockBound 48536670253 qal 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n1: StockBound 570564642 qal 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n2: StockBound 570427554 qal 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n3: StockBound 704815146 qal 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n4: StockBound 570566818 qal 5:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n5: StockBound YN130 qal 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n6: StockBound 704817834 qal 7:= Yz [(570564642,5),(570427554,5),(704815146,6),(570566818,6),(YN130,4)] (bc Y30n1 (bc Y30n2 (bc Y30n3 (bc Y30n4 (bc Y30n5 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n7: StockBound 62143041593 qal 7:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n8: StockBound YN129 qal 3:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n9: StockBound 637534246 qal 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n10: StockBound 603982116 qal 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n11: StockBound 2470 qal 4:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n12: StockBound YN128 qal 7:= Yz [(YN129,4),(637534246,5),(603982116,5),(570427554,5),(2470,5)] (bc Y30n8 (bc Y30n9 (bc Y30n10 (bc Y30n2 (bc Y30n11 (bn)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y30n13: StockBound 285212689 qal 3:= Yb (by decide +kernel)
def upqco:Nat := YN23
def uqqco:Nat := 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820
abbrev ufqco (k:Nat) (s:St) := !noptF YN2 YN87 YN53 upqco uqqco k s.ls s.pz s.ws
abbrev ugqco := kidsL YN2 upqco uqqco 12 usqco
abbrev ugqcop0g := ((ugqco.take 1).flatMap (kidsL YN2 upqco uqqco 11))
set_option maxRecDepth 100000 in
lemma ugqcop0gp0 : (ugqcop0g.take 5).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop0gp1 : (ugqcop0g.drop 5).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop0 : (ugqco.take 1).all (ufqco 12) = true := splitStep YN2 YN87 YN53 upqco uqqco 9 (ugqco.take 1) (by decide +kernel) (af ugqcop0g (ufqco 11) 5 ugqcop0gp0 (ugqcop0gp1))
abbrev ugqcop1g := (((ugqco.drop 1).take 1).flatMap (kidsL YN2 upqco uqqco 11))
set_option maxRecDepth 100000 in
lemma ugqcop1gp0 : (ugqcop1g.take 4).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop1gp1 : (ugqcop1g.drop 4).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop1 : ((ugqco.drop 1).take 1).all (ufqco 12) = true := splitStep YN2 YN87 YN53 upqco uqqco 9 ((ugqco.drop 1).take 1) (by decide +kernel) (af ugqcop1g (ufqco 11) 4 ugqcop1gp0 (ugqcop1gp1))
set_option maxRecDepth 100000 in
lemma ugqcop2 : ((ugqco.drop 2).take 2).all (ufqco 12) = true := by decide +kernel
abbrev ugqcop3g := (((ugqco.drop 4).take 1).flatMap (kidsL YN2 upqco uqqco 11))
set_option maxRecDepth 100000 in
lemma ugqcop3gp0 : (ugqcop3g.take 3).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop3gp1 : ((ugqcop3g.drop 3).take 1).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop3gp2 : ((ugqcop3g.drop 4).take 1).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop3gp3 : (ugqcop3g.drop 5).all (ufqco 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop3 : ((ugqco.drop 4).take 1).all (ufqco 12) = true := splitStep YN2 YN87 YN53 upqco uqqco 9 ((ugqco.drop 4).take 1) (by decide +kernel) (af ugqcop3g (ufqco 11) 3 ugqcop3gp0 (an ugqcop3g (ufqco 11) 3 1 ugqcop3gp1 (an ugqcop3g (ufqco 11) 4 1 ugqcop3gp2 (ugqcop3gp3))))
set_option maxRecDepth 100000 in
lemma ugqcop4 : ((ugqco.drop 5).take 4).all (ufqco 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma ugqcop5 : (ugqco.drop 9).all (ufqco 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma stepqco : ufqco 13 usqco = true := foldK YN2 YN87 YN53 upqco uqqco 10 usqco (by decide +kernel) (af ugqco (ufqco 12) 1 ugqcop0 (an ugqco (ufqco 12) 1 1 ugqcop1 (an ugqco (ufqco 12) 2 2 ugqcop2 (an ugqco (ufqco 12) 4 1 ugqcop3 (an ugqco (ufqco 12) 5 4 ugqcop4 (ugqcop5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qco : RootFree YN2 qal 13 qal := oneCert (d := Yd30) (state := usqco) (Yu (L:= qhp.lanes) (R:= Yl30) (liftL (A:= qal) cmw560 (by decide +kernel)) (bc Y30n0 (bc Y30n6 (bc Y30n7 (bc Y30n12 (bc Y30n13 (bn))))))) (by decide +kernel) rfl stepqco
abbrev qao: SearchData:= {qhp with inputs:= qan}
def qcC: St:= ⟨0,0x8a28a38628a28608a28a18a38638618a28a18628a28a18628e1860821861860820820820,[w560_0,w560_1,w560_2,w560_3,w560_4,w560_5,w560_7,w560_8,w560_9,w560_10]⟩
abbrev h58:= kidsL YN123 b404 b408 12 qcC
set_option maxRecDepth 100000 in
lemma h58p0: (h58.take 3).all (qhm 12) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h58p1: ((h58.drop 3).take 4).all (qhm 12) = true:= by decide +kernel
abbrev h58p2g:= (((h58.drop 7).take 1).flatMap (kidsL YN123 b404 b408 11))
set_option maxRecDepth 100000 in
lemma h58p2gp0: (h58p2g.take 5).all (qhm 11) = true:= by apply af _ _ 2 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma h58p2gp1: (h58p2g.drop 5).all (qhm 11) = true:= by decide +kernel
set_option maxRecDepth 100000 in
lemma h58p2: ((h58.drop 7).take 1).all (qhm 12) = true:= splitStep YN123 0x2160a1b6b 0xde9f5e494 b404 b408 9 ((h58.drop 7).take 1) (by decide +kernel) (af h58p2g (qhm 11) 5 h58p2gp0 (h58p2gp1))
set_option maxRecDepth 100000 in
lemma h58p3: (h58.drop 8).all (qhm 12) = true:= by apply af _ _ 1 <;> decide +kernel
set_option maxRecDepth 100000 in
lemma qcw: qhm 13 qcC = true:= foldK YN123 0x2160a1b6b 0xde9f5e494 b404 b408 10 qcC (by decide +kernel) (af h58 (qhm 12) 3 h58p0 (an h58 (qhm 12) 3 4 h58p1 (an h58 (qhm 12) 7 1 h58p2 (h58p3))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcp: RootFree YN2 qan 13 qan:= oneCert (d:= qao) (state:= qcC) (liftL (A:= qan) cmw560 (by decide +kernel)) (by decide +kernel) rfl qcw
abbrev Yl32:List (Nat × Nat):= [(27269633600,9),(511182750,9),(920128950,9)]
abbrev Yd32: SearchData:= mkD YN2 13 (qhp.lanes++Yl32) qap
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y32n0: StockBound 27269633600 qap 8:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y32n1: StockBound 511182750 qap 8:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y32n2: StockBound 920128950 qap 8:= Yb (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma qcq: RootFree YN2 qap 13 qap:= singleCompact (d:= Yd32) (Yu (L:= qhp.lanes) (R:= Yl32) (liftL (A:= qap) cmw560 (by decide +kernel)) (bc Y32n0 (bc Y32n1 (bc Y32n2 (bn))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mainLower: Bound YN2 13:= closeStocks (d:= qhp) (R:= mw560R) rfl (by decide +kernel) (by decide +kernel) cmw560 (bc qcj (bc qck (bc qcl (bc qcm (bc qcn (bc qco (bc qcp (bc qcq (bn)))))))))
theorem refute_core (C: Circuit) (hF: ∀ g ∈ C.gates,okGateN g) (hs: C.size ≤ 13)
    (hrep: PEqualNP.Represents.Represents (fun (u: Fin 6) (v: Fin 6) => (8959695723: ℕ).testBit (6 * u.val + v.val)) C): False:= by
  have hinv: ∀ i,inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i):= by
    intro i; by_cases h: i < 12
    · have hm:= List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0: beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1: beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u,hu,heq⟩:= List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin: beh (stepAll C.gates X_FULL) C.output = TARGET_FULL:= by
    rw [← hGOAL_eq,beh,stepAll_eq,List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb:= build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact mainLower hb
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower (C: Circuit) (hf: FanInTwo C)
    (_: NestedCover.ReadsBack 12 C)
    (hr: PEqualNP.Represents.Represents (fun (u v: Fin 6) =>
      (8959695723: ℕ).testBit (6 * u.val + v.val)) C): 14 ≤ C.size:= by
  by_contra h
  exact PEqualNP.Outside.V_meta_125373__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125373__k14_aux
namespace PEqualNP.Outside.V_meta_125373__k14_aux.Witness
open PEqualNP.CircuitLowerBounds
private def matrixCircuit: Circuit:=
  ⟨[⟨.or,[7,1]⟩,
    ⟨.or,[10,5]⟩,
    ⟨.or,[11,6]⟩,
    ⟨.or,[8,0]⟩,
    ⟨.or,[3,15]⟩,
    ⟨.and,[12,16]⟩,
    ⟨.or,[12,15]⟩,
    ⟨.or,[2,18]⟩,
    ⟨.or,[4,9]⟩,
    ⟨.and,[14,19]⟩,
    ⟨.or,[18,13]⟩,
    ⟨.and,[22,20]⟩,
    ⟨.or,[21,23]⟩,
    ⟨.or,[24,17]⟩],25⟩
theorem upper: (∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 0x2160a1b6b (6 * i.val + j.val)) C):= by
  refine ⟨matrixCircuit,?_,?_,by decide,by decide +kernel⟩
  · intro g hg
    simp [matrixCircuit] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 14 at hj
    have hjcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hjcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
end PEqualNP.Outside.V_meta_125373__k14_aux.Witness
theorem PEqualNP.Outside.V_meta_125373__k14: ((∃ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C) ∧
(∀ C: PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j: Fin 6) => Nat.testBit 8959695723 (6 * i.val + j.val)) C →
  14 ≤ C.size)):= by
  exact ⟨PEqualNP.Outside.V_meta_125373__k14_aux.Witness.upper,PEqualNP.Outside.V_meta_125373__k14_aux.lower⟩
