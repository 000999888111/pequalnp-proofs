import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115677

open Classical

inductive T (ι : Type) : Type
  | leaf : ι → T ι
  | bin : (Bool → Bool → Bool) → T ι → T ι → T ι

namespace T
variable {ι : Type}

def eval (e : ι → Bool) : T ι → Bool
  | leaf i => e i
  | bin f a b => f (eval e a) (eval e b)

noncomputable def gates : T ι → Finset (T ι)
  | leaf _ => ∅
  | bin f a b => insert (bin f a b) (gates a ∪ gates b)

noncomputable def size (t : T ι) : ℕ := (gates t).card

noncomputable def leaves : T ι → Finset ι
  | leaf i => {i}
  | bin _ a b => leaves a ∪ leaves b

noncomputable def kids : T ι → Finset (T ι)
  | leaf _ => ∅
  | bin _ a b => {a, b}

def sz : T ι → ℕ
  | leaf _ => 1
  | bin _ a b => sz a + sz b + 1

noncomputable def rd (t x : T ι) : Finset (T ι) := (gates t).filter (fun g => x ∈ kids g)

def Norm (t : T ι) : Prop := ∀ f a b, bin f a b ∈ gates t → a ≠ b

theorem self_mem (f : Bool → Bool → Bool) (a b : T ι) : bin f a b ∈ gates (bin f a b) := by
  simp [gates]

theorem leaf_not_mem (t : T ι) (i : ι) : leaf i ∉ gates t := by
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb => simp [gates, iha, ihb]

theorem sz_le {g : T ι} : ∀ {t : T ι}, g ∈ gates t → sz g ≤ sz t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · have := iha h; simp only [sz]; omega
    · have := ihb h; simp only [sz]; omega

theorem gates_trans {g : T ι} : ∀ {t : T ι}, g ∈ gates t → gates g ⊆ gates t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [gates]; intro x hx; simp [hx])
    · exact (ihb h).trans (by simp only [gates]; intro x hx; simp [hx])

theorem kid_gates {f : Bool → Bool → Bool} {a b t : T ι} (h : bin f a b ∈ gates t) :
    gates a ⊆ gates t ∧ gates b ⊆ gates t := by
  have := gates_trans h
  simp only [gates] at this
  constructor
  · intro x hx; exact this (by simp [hx])
  · intro x hx; exact this (by simp [hx])

theorem leaves_gate {g : T ι} : ∀ {t : T ι}, g ∈ gates t → leaves g ⊆ leaves t := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · rw [h]
    · exact (iha h).trans (by simp only [leaves]; exact Finset.subset_union_left)
    · exact (ihb h).trans (by simp only [leaves]; exact Finset.subset_union_right)

theorem exists_parent {g : T ι} : ∀ {t : T ι}, g ∈ gates t → g ≠ t →
    ∃ p ∈ gates t, g ∈ kids p := by
  intro t
  induction t with
  | leaf j => simp [gates]
  | bin f a b iha ihb =>
    intro h hne
    simp only [gates, Finset.mem_insert, Finset.mem_union] at h
    rcases h with h | h | h
    · exact absurd h hne
    · by_cases hga : g = a
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : g = b
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem leaf_parent (i : ι) : ∀ t : T ι, i ∈ leaves t → t ≠ leaf i →
    ∃ p ∈ gates t, leaf i ∈ kids p := by
  intro t
  induction t with
  | leaf j =>
    intro h hne
    simp only [leaves, Finset.mem_singleton] at h
    exact absurd (by rw [h]) hne
  | bin f a b iha ihb =>
    intro h _
    simp only [leaves, Finset.mem_union] at h
    rcases h with h | h
    · by_cases hga : a = leaf i
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hga]⟩
      · obtain ⟨p, hp, hk⟩ := iha h hga
        exact ⟨p, by simp [gates, hp], hk⟩
    · by_cases hgb : b = leaf i
      · exact ⟨bin f a b, self_mem f a b, by simp [kids, hgb]⟩
      · obtain ⟨p, hp, hk⟩ := ihb h hgb
        exact ⟨p, by simp [gates, hp], hk⟩

theorem kids_card (g : T ι) : (kids g).card ≤ 2 := by
  cases g with
  | leaf j => simp [kids]
  | bin f a b => simp only [kids]; exact Finset.card_le_two

theorem leaves_le (t : T ι) : (leaves t).card ≤ size t + 1 := by
  let U : Finset (T ι) := gates t ∪ (leaves t).image leaf
  let S : Finset (T ι) := (gates t).biUnion kids
  have hdisj : Disjoint (gates t) ((leaves t).image leaf) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact leaf_not_mem t i hx
  have hU : U.card = (gates t).card + (leaves t).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => by injection h)]
  have hsub : U.erase t ⊆ S := by
    intro x hx
    obtain ⟨hne, hxU⟩ := Finset.mem_erase.mp hx
    rcases Finset.mem_union.mp hxU with h | h
    · obtain ⟨p, hp, hc⟩ := exists_parent h hne
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp, hc⟩ := leaf_parent i t hi (fun h' => hne h'.symm)
      exact Finset.mem_biUnion.mpr ⟨p, hp, hc⟩
  have hS : S.card ≤ (gates t).card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun p _ => kids_card p)
  have h1 := Finset.card_le_card hsub
  have h2 : U.card - 1 ≤ (U.erase t).card := Finset.pred_card_le_card_erase
  unfold size
  omega

theorem eval_congr (t : T ι) (e e' : ι → Bool) (h : ∀ i ∈ leaves t, e i = e' i) :
    eval e t = eval e' t := by
  induction t with
  | leaf j => exact h j (by simp [leaves])
  | bin f a b iha ihb =>
    simp only [eval]
    rw [iha (fun i hi => h i (by simp [leaves, hi])), ihb (fun i hi => h i (by simp [leaves, hi]))]

def evalS (e : ι → Bool) : Bool ⊕ (Bool × T ι) → Bool
  | Sum.inl c => c
  | Sum.inr (s, t) => xor s (eval e t)

noncomputable def gatesS : Bool ⊕ (Bool × T ι) → Finset (T ι)
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => gates t

noncomputable def leavesS : Bool ⊕ (Bool × T ι) → Finset ι
  | Sum.inl _ => ∅
  | Sum.inr (_, t) => leaves t

def NormS (σ : Bool ⊕ (Bool × T ι)) : Prop := ∀ f a b, bin f a b ∈ gatesS σ → a ≠ b

def isC : Bool ⊕ (Bool × T ι) → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def und (d : T ι) : Bool ⊕ (Bool × T ι) → T ι
  | Sum.inl _ => d
  | Sum.inr (_, t) => t

noncomputable def una (u0 u1 : Bool) (t : T ι) : Bool ⊕ (Bool × T ι) :=
  if u0 = u1 then Sum.inl u0 else Sum.inr (u0, t)

theorem una_eval (e : ι → Bool) (u0 u1 : Bool) (t : T ι) :
    evalS e (una u0 u1 t) = if eval e t = true then u1 else u0 := by
  unfold una
  split_ifs with h1 h2 h2
  · simp [evalS, h1]
  · simp [evalS]
  · simp only [evalS, h2, Bool.xor_true]
    cases u0 <;> cases u1 <;> simp_all
  · simp only [evalS]
    have : eval e t = false := by simpa using h2
    simp [this]

theorem una_gates (u0 u1 : Bool) (t : T ι) : gatesS (una u0 u1 t) ⊆ gates t := by
  unfold una
  split_ifs <;> simp [gatesS]

theorem una_leaves (u0 u1 : Bool) (t : T ι) : leavesS (una u0 u1 t) ⊆ leaves t := by
  unfold una
  split_ifs <;> simp [leavesS]

noncomputable def mk (f : Bool → Bool → Bool) :
    Bool ⊕ (Bool × T ι) → Bool ⊕ (Bool × T ι) → Bool ⊕ (Bool × T ι)
  | Sum.inl a, Sum.inl b => Sum.inl (f a b)
  | Sum.inl a, Sum.inr (s, t) => una (f a s) (f a (!s)) t
  | Sum.inr (s, t), Sum.inl b => una (f s b) (f (!s) b) t
  | Sum.inr (s1, t1), Sum.inr (s2, t2) =>
      if t1 = t2 then una (f s1 s2) (f (!s1) (!s2)) t1
      else Sum.inr (false, bin (fun x y => f (xor s1 x) (xor s2 y)) t1 t2)

theorem mk_eval (e : ι → Bool) (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    evalS e (mk f A B) = f (evalS e A) (evalS e B) := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, evalS]
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t2 <;> simp
  · simp only [mk]
    rw [una_eval]
    simp only [evalS]
    cases h : eval e t1 <;> simp
  · simp only [mk]
    split_ifs with h
    · subst h
      rw [una_eval]
      simp only [evalS]
      cases h : eval e t1 <;> simp
    · simp [evalS, eval]

theorem mk_gates (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    ∀ g ∈ gatesS (mk f A B), g ∈ gatesS A ∨ g ∈ gatesS B ∨
      (¬ isC A ∧ ¬ isC B ∧ und g A ≠ und g B ∧ (∃ f', g = bin f' (und g A) (und g B)) ∧
        mk f A B = Sum.inr (false, g)) := by
  intro g hg
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, gatesS] at hg
  · right; left
    exact una_gates _ _ _ hg
  · left
    exact una_gates _ _ _ hg
  · simp only [mk] at hg ⊢
    split_ifs at hg ⊢ with h
    · left; exact una_gates _ _ _ hg
    · simp only [gatesS, gates, Finset.mem_insert, Finset.mem_union] at hg
      rcases hg with hg | hg | hg
      · right; right
        refine ⟨by simp [isC], by simp [isC], by simpa [und] using h, ⟨_, by simpa [und] using hg⟩, by rw [hg]⟩
      · left; exact hg
      · right; left; exact hg

theorem mk_leaves (f : Bool → Bool → Bool) (A B : Bool ⊕ (Bool × T ι)) :
    leavesS (mk f A B) ⊆ leavesS A ∪ leavesS B := by
  rcases A with a | ⟨s1, t1⟩ <;> rcases B with b | ⟨s2, t2⟩
  · simp [mk, leavesS]
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · exact (una_leaves _ _ _).trans (by simp [leavesS])
  · simp only [mk]
    split_ifs with h
    · exact (una_leaves _ _ _).trans (by simp [leavesS])
    · simp [leavesS, leaves]

noncomputable def sub (Z : Finset ι) : T ι → Bool ⊕ (Bool × T ι)
  | leaf i => if i ∈ Z then Sum.inl false else Sum.inr (false, leaf i)
  | bin f a b => mk f (sub Z a) (sub Z b)

theorem sub_eval (Z : Finset ι) (e : ι → Bool) (t : T ι) :
    evalS e (sub Z t) = eval (fun i => if i ∈ Z then false else e i) t := by
  induction t with
  | leaf j =>
    simp only [sub]
    split_ifs with h <;> simp [evalS, eval, h]
  | bin f a b iha ihb => simp only [sub, mk_eval, iha, ihb, eval]

theorem sub_leaves (Z : Finset ι) (t : T ι) : leavesS (sub Z t) ⊆ leaves t \ Z := by
  induction t with
  | leaf j =>
    simp only [sub]
    split_ifs with h <;> simp [leavesS, leaves, h]
  | bin f a b iha ihb =>
    simp only [sub]
    refine (mk_leaves _ _ _).trans ?_
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have := iha hi; simp only [Finset.mem_sdiff, leaves, Finset.mem_union] at this ⊢; exact ⟨Or.inl this.1, this.2⟩
    · have := ihb hi; simp only [Finset.mem_sdiff, leaves, Finset.mem_union] at this ⊢; exact ⟨Or.inr this.1, this.2⟩

theorem sub_norm (Z : Finset ι) (t : T ι) : NormS (sub Z t) := by
  induction t with
  | leaf j =>
    intro f a b h
    simp only [sub] at h
    split_ifs at h <;> simp [gatesS, gates] at h
  | bin f a b iha ihb =>
    intro f' a' b' h
    simp only [sub] at h
    rcases mk_gates _ _ _ _ h with h | h | ⟨-, -, hne, ⟨f'', hg⟩, -⟩
    · exact iha f' a' b' h
    · exact ihb f' a' b' h
    · injection hg with _ h1 h2
      intro hab
      exact hne (h1.symm.trans (hab.trans h2))

def Dead (Z : Finset ι) (g : T ι) : Prop := ∃ c ∈ kids g, isC (sub Z c)

theorem sub_gates (Z : Finset ι) (t : T ι) :
    gatesS (sub Z t) ⊆ ((gates t).filter (fun g => ¬ Dead Z g)).image (fun g => und g (sub Z g)) := by
  induction t with
  | leaf j =>
    simp only [sub]
    split_ifs <;> simp [gatesS, gates]
  | bin f a b iha ihb =>
    have hm : ∀ c : T ι, gates c ⊆ gates (bin f a b) →
        ((gates c).filter (fun g => ¬ Dead Z g)).image (fun g => und g (sub Z g)) ⊆
        ((gates (bin f a b)).filter (fun g => ¬ Dead Z g)).image (fun g => und g (sub Z g)) :=
      fun c hc => Finset.image_subset_image (Finset.filter_subset_filter _ hc)
    have ha := (kid_gates (self_mem f a b)).1
    have hb := (kid_gates (self_mem f a b)).2
    intro g hg
    simp only [sub] at hg
    rcases mk_gates _ _ _ _ hg with h | h | ⟨hA, hB, -, -, hmk⟩
    · exact hm a ha (iha h)
    · exact hm b hb (ihb h)
    · refine Finset.mem_image.mpr ⟨bin f a b, Finset.mem_filter.mpr ⟨self_mem f a b, ?_⟩, ?_⟩
      · rintro ⟨c, hc, hC⟩
        simp only [kids, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hA hC
        · exact hB hC
      · simp only [sub, hmk, und]

theorem sub_size (Z : Finset ι) (t : T ι) :
    (gatesS (sub Z t)).card + ((gates t).filter (fun g => Dead Z g)).card ≤ size t := by
  have h1 := (Finset.card_le_card (sub_gates Z t)).trans Finset.card_image_le
  have h2 := Finset.card_filter_add_card_filter_not (s := gates t) (fun g => Dead Z g)
  unfold size
  omega

end T

open Classical

namespace T
variable {ι : Type}

def Fac (t g : T ι) : Prop :=
  ∀ e1 e2 : ι → Bool, (∀ i, i ∉ leaves g → e1 i = e2 i) → eval e1 g = eval e2 g → eval e1 t = eval e2 t

theorem fac_aux (t g : T ι) (Dn : Finset (T ι)) (hleaf : ∀ i ∈ leaves g, leaf i ∈ Dn)
    (hcl : ∀ x ∈ Dn, ∀ p ∈ gates t, x ∈ kids p → p ∈ Dn ∨ p = g)
    (e1 e2 : ι → Bool) (hag : ∀ i, i ∉ leaves g → e1 i = e2 i) (hg : eval e1 g = eval e2 g) :
    ∀ s : T ι, gates s ⊆ gates t → s ∈ Dn ∨ eval e1 s = eval e2 s := by
  intro s
  induction s with
  | leaf j =>
    intro _
    by_cases hj : j ∈ leaves g
    · left; exact hleaf j hj
    · right; exact hag j hj
  | bin f a b iha ihb =>
    intro hs
    have hmem : bin f a b ∈ gates t := hs (self_mem f a b)
    have hk := kid_gates hmem
    rcases iha hk.1 with ha | ha
    · rcases hcl a ha _ hmem (by simp [kids]) with h | h
      · left; exact h
      · right; rw [h]; exact hg
    · rcases ihb hk.2 with hb | hb
      · rcases hcl b hb _ hmem (by simp [kids]) with h | h
        · left; exact h
        · right; rw [h]; exact hg
      · right; simp only [eval, ha, hb]

theorem fac_of (t g : T ι) (Dn : Finset (T ι)) (hleaf : ∀ i ∈ leaves g, leaf i ∈ Dn)
    (hcl : ∀ x ∈ Dn, ∀ p ∈ gates t, x ∈ kids p → p ∈ Dn ∨ p = g) (ht : t ∉ Dn) : Fac t g := by
  intro e1 e2 hag hg
  rcases fac_aux t g Dn hleaf hcl e1 e2 hag hg t (subset_refl _) with h | h
  · exact absurd h ht
  · exact h

theorem rd_unique (t x p q : T ι) (h : (rd t x).card ≤ 1) (hp : p ∈ gates t) (hpk : x ∈ kids p)
    (hq : q ∈ gates t) (hqk : x ∈ kids q) : p = q :=
  Finset.card_le_one.mp h p (by simp [rd, hp, hpk]) q (by simp [rd, hq, hqk])

theorem bottom_fac (t : T ι) (h1 : ∀ i ∈ leaves t, (rd t (leaf i)).card ≤ 1)
    (f : Bool → Bool → Bool) (a b : ι) (hg : bin f (leaf a) (leaf b) ∈ gates t) :
    Fac t (bin f (leaf a) (leaf b)) := by
  apply fac_of t _ ({leaf a, leaf b} : Finset (T ι))
  · intro i hi
    simp only [leaves, Finset.mem_union, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp
  · intro x hx p hp hk
    right
    have hx' : ∃ i, x = leaf i ∧ i ∈ leaves (bin f (leaf a) (leaf b)) ∧
        x ∈ kids (bin f (leaf a) (leaf b)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨a, rfl, by simp [leaves], by simp [kids]⟩
      · exact ⟨b, rfl, by simp [leaves], by simp [kids]⟩
    obtain ⟨i, rfl, hil, hik⟩ := hx'
    exact rd_unique t _ _ _ (h1 i (leaves_gate hg hil)) hp hk hg hik
  · intro ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [gates] at hg

def isLeaf : T ι → Prop
  | leaf _ => True
  | bin _ _ _ => False

theorem leaves_nonempty (t : T ι) : (leaves t).Nonempty := by
  induction t with
  | leaf j => simp [leaves]
  | bin f a b iha _ =>
    obtain ⟨i, hi⟩ := iha
    exact ⟨i, by simp [leaves, hi]⟩

theorem sz_kid {c g : T ι} (h : c ∈ kids g) : sz c < sz g := by
  cases g with
  | leaf j => simp [kids] at h
  | bin f a b =>
    simp only [kids, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp only [sz] <;> omega

theorem kid_mem {c g t : T ι} (hg : g ∈ gates t) (h : c ∈ kids g) (hc : ¬ isLeaf c) : c ∈ gates t := by
  cases g with
  | leaf j => simp [kids] at h
  | bin f a b =>
    have hk := kid_gates hg
    cases c with
    | leaf j => simp [isLeaf] at hc
    | bin f' x y =>
      simp only [kids, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hk.1 (by rw [← h]; exact self_mem f' x y)
      · exact hk.2 (by rw [← h]; exact self_mem f' x y)

theorem nonbottom (t : T ι) (hn : Norm t)
    (h1 : ∀ i ∈ leaves t, (rd t (leaf i)).card ≤ 1)
    (h2 : ∀ f a b, bin f (leaf a) (leaf b) ∈ gates t → (rd t (bin f (leaf a) (leaf b))).card ≤ 1)
    (ht : t ∈ gates t ∧ ∃ c ∈ kids t, ¬ isLeaf c) :
    ∃ g ∈ gates t, 3 ≤ (leaves g).card ∧ (leaves g).card ≤ 4 ∧ Fac t g := by
  let NB : Finset (T ι) := (gates t).filter (fun g => ∃ c ∈ kids g, ¬ isLeaf c)
  have hNB : NB.Nonempty := ⟨t, Finset.mem_filter.mpr ht⟩
  obtain ⟨g, hgNB, hmin⟩ := Finset.exists_min_image NB sz hNB
  obtain ⟨hg, c0, hc0, hc0n⟩ := Finset.mem_filter.mp hgNB
  have shape : ∀ c ∈ kids g, ¬ isLeaf c →
      c ∈ gates t ∧ ∃ f' j k, c = bin f' (leaf j) (leaf k) ∧ j ≠ k := by
    intro c hc hcn
    have hct := kid_mem hg hc hcn
    refine ⟨hct, ?_⟩
    have hnot : c ∉ NB := fun h => by
      have := hmin c h
      have := sz_kid hc
      omega
    cases c with
    | leaf j => simp [isLeaf] at hcn
    | bin f' x y =>
      have hxy : isLeaf x ∧ isLeaf y := by
        by_contra hcon
        apply hnot
        refine Finset.mem_filter.mpr ⟨hct, ?_⟩
        by_cases hx : isLeaf x
        · exact ⟨y, by simp [kids], fun hy => hcon ⟨hx, hy⟩⟩
        · exact ⟨x, by simp [kids], hx⟩
      cases x with
      | bin _ _ _ => simp [isLeaf] at hxy
      | leaf j =>
        cases y with
        | bin _ _ _ => simp [isLeaf] at hxy
        | leaf k =>
          refine ⟨f', j, k, rfl, ?_⟩
          intro hjk
          exact hn f' (leaf j) (leaf k) hct (by rw [hjk])
  have R1 : ∀ c ∈ kids g, ¬ isLeaf c → ∀ p ∈ gates t, c ∈ kids p → p = g := by
    intro c hc hcn p hp hk
    obtain ⟨hct, f', j, k, rfl, -⟩ := shape c hc hcn
    exact rd_unique t _ _ _ (h2 f' j k hct) hp hk hg hc
  have R2 : ∀ c ∈ kids g, ∀ i ∈ leaves c, ∃ r ∈ gates t, leaf i ∈ kids r ∧
      ((r = g ∧ c = leaf i) ∨ (r = c ∧ ¬ isLeaf c)) := by
    intro c hc i hi
    by_cases hcl : isLeaf c
    · cases c with
      | bin _ _ _ => simp [isLeaf] at hcl
      | leaf j =>
        simp only [leaves, Finset.mem_singleton] at hi
        subst hi
        exact ⟨g, hg, hc, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨hct, f', j, k, rfl, -⟩ := shape c hc hcl
      refine ⟨_, hct, ?_, Or.inr ⟨rfl, hcl⟩⟩
      simp only [leaves, Finset.mem_union, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [kids]
  have hgl : ∀ c ∈ kids g, leaves c ⊆ leaves g := by
    intro c hc
    cases g with
    | leaf j => simp [kids] at hc
    | bin f a b =>
      simp only [kids, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp [leaves]
  have hlg : ∀ i ∈ leaves g, ∃ c ∈ kids g, i ∈ leaves c := by
    intro i hi
    cases g with
    | leaf j => exact absurd hg (leaf_not_mem t j)
    | bin f a b =>
      simp only [leaves, Finset.mem_union] at hi
      rcases hi with hi | hi
      · exact ⟨a, by simp [kids], hi⟩
      · exact ⟨b, by simp [kids], hi⟩
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · obtain ⟨hct, f', j, k, hc0e, hjk⟩ := shape c0 hc0 hc0n
    have hother : ∃ c' ∈ kids g, c' ≠ c0 := by
      cases g with
      | leaf j => simp [kids] at hc0
      | bin f a b =>
        have hab := hn f a b hg
        simp only [kids, Finset.mem_insert, Finset.mem_singleton] at hc0
        rcases hc0 with rfl | rfl
        · exact ⟨b, by simp [kids], fun h => hab h.symm⟩
        · exact ⟨a, by simp [kids], hab⟩
    obtain ⟨c', hc', hne⟩ := hother
    obtain ⟨l, hl⟩ := leaves_nonempty c'
    have hl0 : ∀ i ∈ leaves c0, i ≠ l := by
      intro i hi hil
      subst hil
      obtain ⟨r0, hr0, hk0, hcase0⟩ := R2 c0 hc0 i hi
      obtain ⟨r', hr', hk', hcase'⟩ := R2 c' hc' i hl
      have heq := rd_unique t _ _ _ (h1 i (leaves_gate hg (hgl c' hc' hl))) hr0 hk0 hr' hk'
      rcases hcase0 with ⟨-, h0⟩ | ⟨h0, -⟩
      · rw [h0] at hc0n; simp [isLeaf] at hc0n
      · rcases hcase' with ⟨h', -⟩ | ⟨h', -⟩
        · have := sz_kid hc0
          rw [← h0, heq, h'] at this
          omega
        · exact hne (by rw [← h', ← heq, h0])
    have hj : j ∈ leaves c0 := by rw [hc0e]; simp [leaves]
    have hk : k ∈ leaves c0 := by rw [hc0e]; simp [leaves]
    have hsub : ({j, k, l} : Finset ι) ⊆ leaves g := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hgl c0 hc0 hj
      · exact hgl c0 hc0 hk
      · exact hgl c' hc' hl
    have h3 : ({j, k, l} : Finset ι).card = 3 :=
      Finset.card_eq_three.mpr ⟨j, k, l, hjk, hl0 j hj, hl0 k hk, rfl⟩
    have := Finset.card_le_card hsub
    omega
  · have hc2 : ∀ c ∈ kids g, (leaves c).card ≤ 2 := by
      intro c hc
      by_cases hcl : isLeaf c
      · cases c with
        | bin _ _ _ => simp [isLeaf] at hcl
        | leaf j => simp [leaves]
      · obtain ⟨-, f', j, k, rfl, -⟩ := shape c hc hcl
        simp only [leaves]
        exact Finset.card_le_two
    cases g with
    | leaf j => exact absurd hg (leaf_not_mem t j)
    | bin f a b =>
      have ha := hc2 a (by simp [kids])
      have hb := hc2 b (by simp [kids])
      have := Finset.card_union_le (leaves a) (leaves b)
      simp only [leaves]
      omega
  · apply fac_of t g ((leaves g).image leaf ∪ (kids g).filter (fun c => ¬ isLeaf c))
    · intro i hi
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    · intro x hx p hp hk
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨c, hc, hic⟩ := hlg i hi
        obtain ⟨r, hr, hkr, hcase⟩ := R2 c hc i hic
        have heq := rd_unique t _ _ _ (h1 i (leaves_gate hg hi)) hp hk hr hkr
        rcases hcase with ⟨h', -⟩ | ⟨h', hcn⟩
        · right; rw [heq, h']
        · left
          rw [heq, h']
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hcn⟩)
      · obtain ⟨hxk, hxn⟩ := Finset.mem_filter.mp hx
        right
        exact R1 x hxk hxn p hp hk
    · intro htD
      rcases Finset.mem_union.mp htD with h | h
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
        rw [← hi] at ht
        simp [gates] at ht
      · have := sz_kid (Finset.mem_filter.mp h).1
        have := sz_le hg
        omega

end T

open Classical
open T

variable {ι : Type}

noncomputable def ind (x z : Option ι) : ι → Bool := fun i => decide (x = some i) || decide (z = some i)

noncomputable def val (t : T ι) (x z : Option ι) : Bool := T.eval (ind x z) t

noncomputable def valS (σ : Bool ⊕ (Bool × T ι)) (x z : Option ι) : Bool := T.evalS (ind x z) σ

noncomputable def Dd (f : Option ι → Option ι → Bool) (B : Finset ι) (x x' : Option ι) : ℕ :=
  (B.filter (fun z => f x (some z) ≠ f x' (some z))).card

def Hyp (e : ℕ) (f : Option ι → Option ι → Bool) (P Q : Finset ι) (fr fc : Bool) : Prop :=
  e ≤ P.card ∧ e ≤ Q.card ∧
  (∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → e ≤ Dd f Q (some x) (some x')) ∧
  (∀ z ∈ Q, ∀ z' ∈ Q, z ≠ z' → e ≤ Dd f P (some z) (some z')) ∧
  (fr = true → ∀ x ∈ P, e ≤ Dd f Q (some x) none) ∧
  (fc = true → ∀ z ∈ Q, e ≤ Dd f P (some z) none)

def Kc (fr fc : Bool) : ℕ := 3 + (bif fr then 0 else 2) + (bif fc then 0 else 2)

def Claim (ι : Type) (e : ℕ) : Prop :=
  ∀ (σ : Bool ⊕ (Bool × T ι)) (P Q : Finset ι) (fr fc : Bool), T.NormS σ → Disjoint P Q →
    T.leavesS σ ⊆ P ∪ Q → Hyp e (valS σ) P Q fr fc →
    P.card + Q.card + e ≤ (T.gatesS σ).card + Kc fr fc

theorem Kc_comm (fr fc : Bool) : Kc fr fc = Kc fc fr := by
  cases fr <;> cases fc <;> simp [Kc]

theorem Kc_false (fc : Bool) : Kc false fc = Kc true fc + 2 := by
  cases fc <;> simp [Kc]

theorem Kc_ge (fr fc : Bool) : 3 ≤ Kc fr fc := by
  cases fr <;> cases fc <;> simp [Kc]

theorem Hyp_swap {e : ℕ} {f : Option ι → Option ι → Bool} {P Q : Finset ι} {fr fc : Bool}
    (h : Hyp e f P Q fr fc) : Hyp e f Q P fc fr := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h4, h3, h6, h5⟩

theorem Dd_congr (f f' : Option ι → Option ι → Bool) (B : Finset ι) (x x' : Option ι)
    (h : ∀ z ∈ B, (f x (some z) ≠ f x' (some z) ↔ f' x (some z) ≠ f' x' (some z))) :
    Dd f B x x' = Dd f' B x x' := by
  unfold Dd
  congr 1
  exact Finset.filter_congr h

theorem Dd_le_inter (f : Option ι → Option ι → Bool) (B X : Finset ι) (x x' : Option ι)
    (h : ∀ z ∈ B, z ∉ X → f x (some z) = f x' (some z)) : Dd f B x x' ≤ (B ∩ X).card := by
  unfold Dd
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hzB, hne⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_inter.mpr ⟨hzB, ?_⟩
  by_contra hzX
  exact hne (h z hzB hzX)

theorem Dd_zero (f : Option ι → Option ι → Bool) (B : Finset ι) (x x' : Option ι)
    (h : ∀ z ∈ B, f x (some z) = f x' (some z)) : Dd f B x x' = 0 := by
  have := Dd_le_inter f B ∅ x x' (fun z hz _ => h z hz)
  simpa using this

theorem Dd_tri (f : Option ι → Option ι → Bool) (B : Finset ι) (x x' x'' : Option ι) :
    Dd f B x x'' ≤ Dd f B x x' + Dd f B x' x'' := by
  unfold Dd
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro z hz
  obtain ⟨hzB, hne⟩ := Finset.mem_filter.mp hz
  by_cases h : f x (some z) = f x' (some z)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzB, fun h' => hne (h.trans h')⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzB, h⟩)

theorem Dd_symm (f : Option ι → Option ι → Bool) (B : Finset ι) (x x' : Option ι) :
    Dd f B x x' = Dd f B x' x := by
  unfold Dd
  congr 1
  exact Finset.filter_congr (fun z _ => ne_comm)

theorem Dd_sdiff (f : Option ι → Option ι → Bool) (B Z : Finset ι) (x x' : Option ι) :
    Dd f B x x' ≤ Dd f (B \ Z) x x' + (B ∩ Z).card := by
  unfold Dd
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro z hz
  obtain ⟨hzB, hne⟩ := Finset.mem_filter.mp hz
  by_cases h : z ∈ Z
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzB, h⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB, h⟩, hne⟩)

theorem Hyp_shrink {e : ℕ} {f : Option ι → Option ι → Bool} {P Q : Finset ι} {fr fc : Bool}
    (h : Hyp e f P Q fr fc) (Z : Finset ι) (k : ℕ)
    (hP : (P ∩ Z).card ≤ k) (hQ : (Q ∩ Z).card ≤ k) : Hyp (e - k) f (P \ Z) (Q \ Z) fr fc := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have cP := Finset.card_sdiff_add_card_inter P Z
  have cQ := Finset.card_sdiff_add_card_inter Q Z
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro x hx x' hx' hne
    have := h3 x (Finset.mem_sdiff.mp hx).1 x' (Finset.mem_sdiff.mp hx').1 hne
    have := Dd_sdiff f Q Z (some x) (some x')
    omega
  · intro z hz z' hz' hne
    have := h4 z (Finset.mem_sdiff.mp hz).1 z' (Finset.mem_sdiff.mp hz').1 hne
    have := Dd_sdiff f P Z (some z) (some z')
    omega
  · intro hfr x hx
    have := h5 hfr x (Finset.mem_sdiff.mp hx).1
    have := Dd_sdiff f Q Z (some x) none
    omega
  · intro hfc z hz
    have := h6 hfc z (Finset.mem_sdiff.mp hz).1
    have := Dd_sdiff f P Z (some z) none
    omega

theorem Hyp_setfr {e1 e2 : ℕ} {f : Option ι → Option ι → Bool} {P Q : Finset ι} {fr fc : Bool}
    (h : Hyp e1 f P Q fr fc) (he : e2 ≤ e1) (hn : ∀ x ∈ P, e2 ≤ Dd f Q (some x) none) :
    Hyp e2 f P Q true fc := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by omega, by omega, fun x hx x' hx' hne => le_trans he (h3 x hx x' hx' hne),
    fun z hz z' hz' hne => le_trans he (h4 z hz z' hz' hne), fun _ => hn,
    fun hfc z hz => le_trans he (h6 hfc z hz)⟩

theorem Hyp_rel {e : ℕ} {f f' : Option ι → Option ι → Bool} {P Q : Finset ι} {fr fc : Bool}
    (h : Hyp e f P Q fr fc)
    (hrel : ∀ (x x' : Option ι) (z : ι), (∀ a, x = some a → a ∈ P ∪ Q) →
      (∀ a, x' = some a → a ∈ P ∪ Q) → z ∈ P ∪ Q →
      (f x (some z) ≠ f x' (some z) ↔ f' x (some z) ≠ f' x' (some z))) :
    Hyp e f' P Q fr fc := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have key : ∀ B : Finset ι, B ⊆ P ∪ Q → ∀ x x' : Option ι, (∀ a, x = some a → a ∈ P ∪ Q) →
      (∀ a, x' = some a → a ∈ P ∪ Q) → Dd f B x x' = Dd f' B x x' :=
    fun B hB x x' hx hx' => Dd_congr f f' B x x' (fun z hz => hrel x x' z hx hx' (hB hz))
  have okP : ∀ x ∈ P, ∀ a, some x = some a → a ∈ P ∪ Q := by
    intro x hx a ha
    cases ha
    exact Finset.mem_union_left _ hx
  have okQ : ∀ x ∈ Q, ∀ a, some x = some a → a ∈ P ∪ Q := by
    intro x hx a ha
    cases ha
    exact Finset.mem_union_right _ hx
  have okN : ∀ a, (none : Option ι) = some a → a ∈ P ∪ Q := by
    intro a ha
    cases ha
  refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
  · intro x hx x' hx' hne
    rw [← key Q Finset.subset_union_right _ _ (okP x hx) (okP x' hx')]
    exact h3 x hx x' hx' hne
  · intro z hz z' hz' hne
    rw [← key P Finset.subset_union_left _ _ (okQ z hz) (okQ z' hz')]
    exact h4 z hz z' hz' hne
  · intro hfr x hx
    rw [← key Q Finset.subset_union_right _ _ (okP x hx) okN]
    exact h5 hfr x hx
  · intro hfc z hz
    rw [← key P Finset.subset_union_left _ _ (okQ z hz) okN]
    exact h6 hfc z hz

theorem val_unused (t : T ι) (a : ι) (ha : a ∉ leaves t) (z : Option ι) :
    val t (some a) z = val t none z := by
  unfold val
  apply eval_congr
  intro i hi
  have : a ≠ i := fun h => ha (h ▸ hi)
  simp [ind, this]

theorem valS_sub (t : T ι) (Z : Finset ι) (x z : Option ι) (hx : ∀ a, x = some a → a ∉ Z)
    (hz : ∀ a, z = some a → a ∉ Z) : valS (sub Z t) x z = val t x z := by
  unfold valS val
  rw [sub_eval]
  apply eval_congr
  intro i _
  by_cases hi : i ∈ Z
  · have h1 : x ≠ some i := fun h => hx i h hi
    have h2 : z ≠ some i := fun h => hz i h hi
    simp [hi, ind, h1, h2]
  · simp [hi]

theorem red (e' : ℕ) (hC : Claim ι e') (t : T ι) (Z P' Q' : Finset ι) (fr fc : Bool)
    (hd : Disjoint P' Q') (hl : leaves t \ Z ⊆ P' ∪ Q') (hZ : ∀ a ∈ P' ∪ Q', a ∉ Z)
    (hH : Hyp e' (val t) P' Q' fr fc) :
    P'.card + Q'.card + e' ≤ (gatesS (sub Z t)).card + Kc fr fc := by
  apply hC (sub Z t) P' Q' fr fc (sub_norm Z t) hd ((sub_leaves Z t).trans hl)
  apply Hyp_rel hH
  intro x x' z hx hx' hz
  rw [valS_sub t Z x (some z) (fun a ha => hZ a (hx a ha)) (fun a ha => by cases ha; exact hZ z hz),
    valS_sub t Z x' (some z) (fun a ha => hZ a (hx' a ha)) (fun a ha => by cases ha; exact hZ z hz)]

theorem two_parts (P Q L : Finset ι) (hd : Disjoint P Q) :
    (P ∩ L).card + (Q ∩ L).card ≤ L.card := by
  rw [← Finset.card_union_of_disjoint
    (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd)]
  exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

theorem cards (P Q Z : Finset ι) (hd : Disjoint P Q) :
    P.card + Q.card ≤ (P \ Z).card + (Q \ Z).card + Z.card := by
  have := Finset.card_sdiff_add_card_inter P Z
  have := Finset.card_sdiff_add_card_inter Q Z
  have := two_parts P Q Z hd
  omega

theorem red_side (P Q Z : Finset ι) (hd : Disjoint P Q) (t : T ι) (hl : leaves t ⊆ P ∪ Q) :
    Disjoint (P \ Z) (Q \ Z) ∧ leaves t \ Z ⊆ (P \ Z) ∪ (Q \ Z) ∧ ∀ a ∈ (P \ Z) ∪ (Q \ Z), a ∉ Z := by
  refine ⟨Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp (hl h1) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, h2⟩)
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact (Finset.mem_sdiff.mp h).2
    · exact (Finset.mem_sdiff.mp h).2

theorem unused_card (e : ℕ) (he : 1 ≤ e) (t : T ι) (P Q : Finset ι) (fr : Bool)
    (h3 : ∀ x ∈ P, ∀ x' ∈ P, x ≠ x' → e ≤ Dd (val t) Q (some x) (some x'))
    (h5 : fr = true → ∀ x ∈ P, e ≤ Dd (val t) Q (some x) none) :
    (P \ leaves t).card + (bif fr then 1 else 0) ≤ 1 := by
  cases fr with
  | true =>
    have : P \ leaves t = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haP, hat⟩ := Finset.mem_sdiff.mp ha
      have h := h5 rfl a haP
      rw [Dd_zero _ _ _ _ (fun z _ => val_unused t a hat (some z))] at h
      omega
    simp [this]
  | false =>
    have : (P \ leaves t).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha a' ha'
      obtain ⟨haP, hat⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨haP', hat'⟩ := Finset.mem_sdiff.mp ha'
      by_contra hne
      have h := h3 a haP a' haP' hne
      rw [Dd_zero _ _ _ _ (fun z _ => (val_unused t a hat (some z)).trans
        (val_unused t a' hat' (some z)).symm)] at h
      omega
    simpa using this

theorem base (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hH : Hyp e (val t) P Q fr fc) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hH
  have uP := unused_card e he1 t P Q fr h3 h5
  have uQ := unused_card e he1 t Q P fc h4 h6
  have cP := Finset.card_sdiff_add_card_inter P (leaves t)
  have cQ := Finset.card_sdiff_add_card_inter Q (leaves t)
  have h2 := two_parts P Q (leaves t) hd
  have hL := leaves_le t
  cases fr <;> cases fc <;> simp only [Kc, Bool.cond_true, Bool.cond_false] at uP uQ ⊢ <;> omega

theorem stepU (e : ℕ) (he : 2 ≤ e) (IH : Claim ι (e - 1)) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q) (hH : Hyp e (val t) P Q fr fc)
    (a : ι) (haP : a ∈ P) (hat : a ∉ leaves t) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  have hz : ∀ x : Option ι, Dd (val t) Q x (some a) = Dd (val t) Q x none :=
    fun x => by
      unfold Dd
      congr 1
      apply Finset.filter_congr
      intro z _
      rw [val_unused t a hat (some z)]
  cases fr with
  | true =>
    exfalso
    have h := hH.2.2.2.2.1 rfl a haP
    rw [Dd_zero _ _ _ _ (fun z _ => val_unused t a hat (some z))] at h
    omega
  | false =>
    have hPZ : (P ∩ {a}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hQZ : (Q ∩ {a}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hS := Hyp_shrink hH {a} 1 hPZ hQZ
    have hS' : Hyp (e - 1) (val t) (P \ {a}) (Q \ {a}) true fc := by
      apply Hyp_setfr hS (le_refl _)
      intro x hx
      obtain ⟨hxP, hxa⟩ := Finset.mem_sdiff.mp hx
      have hxa' : x ≠ a := fun h => hxa (by simp [h])
      have h1 := hH.2.2.1 x hxP a haP hxa'
      rw [hz] at h1
      have h2 := Dd_sdiff (val t) Q {a} (some x) none
      omega
    obtain ⟨r1, r2, r3⟩ := red_side P Q {a} hd t hl
    have hR := red (e - 1) IH t {a} (P \ {a}) (Q \ {a}) true fc r1 r2 r3 hS'
    have hsz := sub_size {a} t
    have hc := cards P Q {a} hd
    have hK := Kc_false fc
    simp only [Finset.card_singleton] at hc
    omega

theorem stepA (e : ℕ) (he : 2 ≤ e) (IH : Claim ι (e - 1)) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q) (hH : Hyp e (val t) P Q fr fc)
    (a : ι) (hr : 2 ≤ (rd t (leaf a)).card) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  have hPZ : (P ∩ {a}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have hQZ : (Q ∩ {a}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have hS := Hyp_shrink hH {a} 1 hPZ hQZ
  obtain ⟨r1, r2, r3⟩ := red_side P Q {a} hd t hl
  have hR := red (e - 1) IH t {a} (P \ {a}) (Q \ {a}) fr fc r1 r2 r3 hS
  have hsz := sub_size {a} t
  have hdead : (rd t (leaf a)).card ≤ ((gates t).filter (fun g => Dead {a} g)).card := by
    apply Finset.card_le_card
    intro g hg
    obtain ⟨hgt, hk⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hgt, leaf a, hk, by simp [sub, isC]⟩
  have hc := cards P Q {a} hd
  simp only [Finset.card_singleton] at hc
  omega

theorem stepB1 (e : ℕ) (he : 2 ≤ e) (IH : Claim ι (e - 1)) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q) (hH : Hyp e (val t) P Q fr fc)
    (f : Bool → Bool → Bool) (a b : ι) (haP : a ∈ P) (hbQ : b ∈ Q)
    (hg : bin f (leaf a) (leaf b) ∈ gates t)
    (hr : 2 ≤ (rd t (bin f (leaf a) (leaf b))).card) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  have hbP : b ∉ P := fun h => Finset.disjoint_left.mp hd h hbQ
  have haQ : a ∉ Q := fun h => Finset.disjoint_left.mp hd haP h
  have hPZ : (P ∩ {a, b}).card ≤ 1 := by
    have : P ∩ {a, b} ⊆ {a} := by
      intro x hx
      obtain ⟨hxP, hx2⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · simp
      · exact absurd hxP hbP
    exact (Finset.card_le_card this).trans (by simp)
  have hQZ : (Q ∩ {a, b}).card ≤ 1 := by
    have : Q ∩ {a, b} ⊆ {b} := by
      intro x hx
      obtain ⟨hxQ, hx2⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      rcases hx2 with rfl | rfl
      · exact absurd hxQ haQ
      · simp
    exact (Finset.card_le_card this).trans (by simp)
  have hS := Hyp_shrink hH {a, b} 1 hPZ hQZ
  obtain ⟨r1, r2, r3⟩ := red_side P Q {a, b} hd t hl
  have hR := red (e - 1) IH t {a, b} (P \ {a, b}) (Q \ {a, b}) fr fc r1 r2 r3 hS
  have hsz := sub_size {a, b} t
  have hnot : bin f (leaf a) (leaf b) ∉ rd t (bin f (leaf a) (leaf b)) := by
    intro h
    have := sz_kid (Finset.mem_filter.mp h).2
    omega
  have hdead : (insert (bin f (leaf a) (leaf b)) (rd t (bin f (leaf a) (leaf b)))).card ≤
      ((gates t).filter (fun g => Dead {a, b} g)).card := by
    apply Finset.card_le_card
    intro g hgm
    rcases Finset.mem_insert.mp hgm with rfl | hgm
    · exact Finset.mem_filter.mpr ⟨hg, leaf a, by simp [kids], by simp [sub, isC]⟩
    · obtain ⟨hgt, hk⟩ := Finset.mem_filter.mp hgm
      exact Finset.mem_filter.mpr ⟨hgt, _, hk, by simp [sub, mk, isC]⟩
  rw [Finset.card_insert_of_notMem hnot] at hdead
  have hc := cards P Q {a, b} hd
  have h2 : ({a, b} : Finset ι).card ≤ 2 := Finset.card_le_two
  omega

theorem close (t g : T ι) (hF : Fac t g) (P Q : Finset ι) (hd : Disjoint P Q)
    (h4 : (leaves g).card ≤ 4) (u u' : ι) (hne : u ≠ u') (hu : u ∈ leaves g) (hu' : u' ∈ leaves g)
    (huP : u ∈ P) (hu'P : u' ∈ P) :
    Dd (val t) Q (some u) (some u') ≤ 2 ∨ Dd (val t) Q (some u) none ≤ 2 ∨
      Dd (val t) Q (some u') none ≤ 2 := by
  have hQX : (Q ∩ leaves g).card ≤ 2 := by
    have hdis : Disjoint ({u, u'} : Finset ι) (Q ∩ leaves g) := by
      rw [Finset.disjoint_left]
      intro x hx hxQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxq := (Finset.mem_inter.mp hxQ).1
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp hd huP hxq
      · exact Finset.disjoint_left.mp hd hu'P hxq
    have hsub : ({u, u'} : Finset ι) ∪ (Q ∩ leaves g) ⊆ leaves g := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hu
        · exact hu'
      · exact (Finset.mem_inter.mp h).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_pair hne] at h1
    omega
  have key : ∀ x x' : Option ι, (∀ a, x = some a → a ∈ leaves g) →
      (∀ a, x' = some a → a ∈ leaves g) →
      eval (ind x none) g = eval (ind x' none) g → Dd (val t) Q x x' ≤ 2 := by
    intro x x' hx hx' hp
    refine (Dd_le_inter (val t) Q (leaves g) x x' ?_).trans hQX
    intro z hzQ hzX
    have hxz : ∀ y : Option ι, eval (ind y (some z)) g = eval (ind y none) g := by
      intro y
      apply eval_congr
      intro i hi
      have : z ≠ i := fun h => hzX (h ▸ hi)
      simp [ind, this]
    apply hF
    · intro i hi
      have h1 : x ≠ some i := fun h => hi (hx i h)
      have h2 : x' ≠ some i := fun h => hi (hx' i h)
      simp [ind, h1, h2]
    · rw [hxz, hxz]; exact hp
  have hsu : ∀ a, some u = some a → a ∈ leaves g := fun a ha => by cases ha; exact hu
  have hsu' : ∀ a, some u' = some a → a ∈ leaves g := fun a ha => by cases ha; exact hu'
  have hsn : ∀ a, (none : Option ι) = some a → a ∈ leaves g := fun a ha => by cases ha
  have h3 : eval (ind (some u) none) g = eval (ind (some u') none) g ∨
      eval (ind (some u) none) g = eval (ind none none) g ∨
      eval (ind (some u') none) g = eval (ind none none) g := by
    cases eval (ind (some u) none) g <;> cases eval (ind (some u') none) g <;>
      cases eval (ind none none) g <;> simp
  rcases h3 with h | h | h
  · left; exact key _ _ hsu hsu' h
  · right; left; exact key _ _ hsu hsn h
  · right; right; exact key _ _ hsu' hsn h

theorem exc (e : ℕ) (he : 3 ≤ e) (IH : Claim ι (e - 2)) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q) (hH : Hyp e (val t) P Q fr fc)
    (u : ι) (huP : u ∈ P) (hut : u ∈ leaves t) (hne : t ≠ leaf u)
    (hclose : Dd (val t) Q (some u) none ≤ 2) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  cases fr with
  | true =>
    exfalso
    have := hH.2.2.2.2.1 rfl u huP
    omega
  | false =>
    have hPZ : (P ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hQZ : (Q ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hQ0 : (Q ∩ {u}).card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hxQ, hxu⟩ := Finset.mem_inter.mp hx
      rw [Finset.mem_singleton] at hxu
      rw [hxu] at hxQ
      exact Finset.disjoint_left.mp hd huP hxQ
    have hS := Hyp_shrink hH {u} 1 hPZ hQZ
    have hS' : Hyp (e - 2) (val t) (P \ {u}) (Q \ {u}) true fc := by
      apply Hyp_setfr hS (by omega)
      intro x hx
      obtain ⟨hxP, hxu⟩ := Finset.mem_sdiff.mp hx
      have hxu' : x ≠ u := fun h => hxu (by simp [h])
      have h1 := hH.2.2.1 x hxP u huP hxu'
      have h2 := Dd_tri (val t) Q (some x) none (some u)
      have h3 := Dd_symm (val t) Q none (some u)
      have h4 := Dd_sdiff (val t) Q {u} (some x) none
      omega
    obtain ⟨r1, r2, r3⟩ := red_side P Q {u} hd t hl
    have hR := red (e - 2) IH t {u} (P \ {u}) (Q \ {u}) true fc r1 r2 r3 hS'
    have hsz := sub_size {u} t
    obtain ⟨p, hp, hk⟩ := leaf_parent u t hut hne
    have hdead : 1 ≤ ((gates t).filter (fun g => Dead {u} g)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, leaf u, hk, by simp [sub, isC]⟩⟩
    have hc := cards P Q {u} hd
    have hK := Kc_false fc
    simp only [Finset.card_singleton] at hc
    omega

theorem stepB2 (e : ℕ) (he : 3 ≤ e) (IH : Claim ι (e - 2)) (t : T ι) (P Q : Finset ι) (fr fc : Bool)
    (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q) (hH : Hyp e (val t) P Q fr fc)
    (htl : ∀ i, t ≠ leaf i) (g : T ι) (hg : g ∈ gates t) (hF : Fac t g)
    (h4 : (leaves g).card ≤ 4) (u u' : ι) (hne : u ≠ u') (hu : u ∈ leaves g) (hu' : u' ∈ leaves g)
    (huP : u ∈ P) (hu'P : u' ∈ P) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  rcases close t g hF P Q hd h4 u u' hne hu hu' huP hu'P with h | h | h
  · have := hH.2.2.1 u huP u' hu'P hne
    omega
  · exact exc e he IH t P Q fr fc hd hl hH u huP (leaves_gate hg hu) (htl u) h
  · exact exc e he IH t P Q fr fc hd hl hH u' hu'P (leaves_gate hg hu') (htl u') h

theorem tmain (e : ℕ) (he : 1 ≤ e) (IH : ∀ e' < e, 1 ≤ e' → Claim ι e') (t : T ι)
    (P Q : Finset ι) (fr fc : Bool) (hN : Norm t) (hd : Disjoint P Q) (hl : leaves t ⊆ P ∪ Q)
    (hH : Hyp e (val t) P Q fr fc) :
    P.card + Q.card + e ≤ size t + Kc fr fc := by
  by_cases he2 : e ≤ 2
  · exact base e he he2 t P Q fr fc hd hH
  have he3 : 3 ≤ e := by omega
  have IH1 := IH (e - 1) (by omega) (by omega)
  have IH2 := IH (e - 2) (by omega) (by omega)
  have hl' : leaves t ⊆ Q ∪ P := by rwa [Finset.union_comm]
  have hK := Kc_comm fr fc
  by_cases hU : ∃ a ∈ P ∪ Q, a ∉ leaves t
  · obtain ⟨a, ha, hat⟩ := hU
    rcases Finset.mem_union.mp ha with haP | haQ
    · exact stepU e (by omega) IH1 t P Q fr fc hd hl hH a haP hat
    · have := stepU e (by omega) IH1 t Q P fc fr hd.symm hl' (Hyp_swap hH) a haQ hat
      omega
  have hall : P ∪ Q ⊆ leaves t := by
    intro a ha
    by_contra hcon
    exact hU ⟨a, ha, hcon⟩
  have hleq : leaves t = P ∪ Q := Finset.Subset.antisymm hl hall
  have hcard : (leaves t).card = P.card + Q.card := by
    rw [hleq, Finset.card_union_of_disjoint hd]
  have hP := hH.1
  have hQ := hH.2.1
  have htl : ∀ i, t ≠ leaf i := by
    intro i hi
    rw [hi] at hcard
    simp [leaves] at hcard
    omega
  by_cases hA : ∃ a, 2 ≤ (rd t (leaf a)).card
  · obtain ⟨a, hr⟩ := hA
    exact stepA e (by omega) IH1 t P Q fr fc hd hl hH a hr
  have h1 : ∀ i ∈ leaves t, (rd t (leaf i)).card ≤ 1 := by
    intro i _
    by_contra hcon
    exact hA ⟨i, by omega⟩
  by_cases hB : ∃ f a b, bin f (leaf a) (leaf b) ∈ gates t ∧
      2 ≤ (rd t (bin f (leaf a) (leaf b))).card
  · obtain ⟨f, a, b, hg, hr⟩ := hB
    have hab : a ≠ b := fun h => hN f (leaf a) (leaf b) hg (by rw [h])
    have hla : a ∈ leaves (bin f (leaf a) (leaf b)) := by simp [leaves]
    have hlb : b ∈ leaves (bin f (leaf a) (leaf b)) := by simp [leaves]
    have h4 : (leaves (bin f (leaf a) (leaf b))).card ≤ 4 := by
      simp only [leaves]
      exact (Finset.card_le_two).trans (by omega)
    have hF := bottom_fac t h1 f a b hg
    rcases Finset.mem_union.mp (hl (leaves_gate hg hla)) with haP | haQ
    · rcases Finset.mem_union.mp (hl (leaves_gate hg hlb)) with hbP | hbQ
      · exact stepB2 e he3 IH2 t P Q fr fc hd hl hH htl _ hg hF h4 a b hab hla hlb haP hbP
      · exact stepB1 e (by omega) IH1 t P Q fr fc hd hl hH f a b haP hbQ hg hr
    · rcases Finset.mem_union.mp (hl (leaves_gate hg hlb)) with hbP | hbQ
      · have := stepB1 e (by omega) IH1 t Q P fc fr hd.symm hl' (Hyp_swap hH) f a b haQ hbP hg hr
        omega
      · have := stepB2 e he3 IH2 t Q P fc fr hd.symm hl' (Hyp_swap hH) htl _ hg hF h4 a b hab
          hla hlb haQ hbQ
        omega
  · have h2 : ∀ f a b, bin f (leaf a) (leaf b) ∈ gates t →
        (rd t (bin f (leaf a) (leaf b))).card ≤ 1 := by
      intro f a b hg
      by_contra hcon
      exact hB ⟨f, a, b, hg, by omega⟩
    have ht : t ∈ gates t ∧ ∃ c ∈ kids t, ¬ isLeaf c := by
      cases t with
      | leaf i => exact absurd rfl (htl i)
      | bin f a b =>
        refine ⟨self_mem f a b, ?_⟩
        by_contra hcon
        have hab : isLeaf a ∧ isLeaf b := by
          constructor
          · by_contra h; exact hcon ⟨a, by simp [kids], h⟩
          · by_contra h; exact hcon ⟨b, by simp [kids], h⟩
        cases a with
        | bin _ _ _ => simp [isLeaf] at hab
        | leaf i =>
          cases b with
          | bin _ _ _ => simp [isLeaf] at hab
          | leaf j =>
            have : (leaves (bin f (leaf i) (leaf j))).card ≤ 2 := by
              simp only [leaves]
              exact Finset.card_le_two
            omega
    obtain ⟨g, hg, h3, h4, hF⟩ := nonbottom t hN h1 h2 ht
    have hgl : leaves g ⊆ P ∪ Q := (leaves_gate hg).trans hl
    have hsplit : leaves g ⊆ (leaves g ∩ P) ∪ (leaves g ∩ Q) := by
      intro x hx
      rcases Finset.mem_union.mp (hgl hx) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
    have hsum := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    by_cases hbig : 2 ≤ (leaves g ∩ P).card
    · obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp hbig
      obtain ⟨hug, huP⟩ := Finset.mem_inter.mp hu
      obtain ⟨hug', huP'⟩ := Finset.mem_inter.mp hu'
      exact stepB2 e he3 IH2 t P Q fr fc hd hl hH htl g hg hF h4 u u' hne hug hug' huP huP'
    · have hbig' : 2 ≤ (leaves g ∩ Q).card := by omega
      obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp hbig'
      obtain ⟨hug, huP⟩ := Finset.mem_inter.mp hu
      obtain ⟨hug', huP'⟩ := Finset.mem_inter.mp hu'
      have := stepB2 e he3 IH2 t Q P fc fr hd.symm hl' (Hyp_swap hH) htl g hg hF h4 u u' hne
        hug hug' huP huP'
      omega

theorem main : ∀ e : ℕ, 1 ≤ e → Claim ι e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e IH =>
    intro he σ P Q fr fc hN hd hl hH
    rcases σ with c | ⟨s, t⟩
    · obtain ⟨h1, h2, h3, h4, -, -⟩ := hH
      have hK := Kc_ge fr fc
      have hP : P.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx x' hx'
        by_contra hne
        have h := h3 x hx x' hx' hne
        rw [Dd_zero (valS (Sum.inl c)) Q (some x) (some x') (fun z _ => rfl)] at h
        omega
      have hQ : Q.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx x' hx'
        by_contra hne
        have h := h4 x hx x' hx' hne
        rw [Dd_zero (valS (Sum.inl c)) P (some x) (some x') (fun z _ => rfl)] at h
        omega
      omega
    · have hH' : Hyp e (val t) P Q fr fc := by
        apply Hyp_rel hH
        intro x x' z _ _ _
        simp only [valS, evalS, val]
        cases s <;> simp
      exact tmain e he IH t P Q fr fc hN hd hl hH'

open Classical
open T
open PEqualNP.CircuitLowerBounds

noncomputable def gateS (W : List (Bool ⊕ (Bool × T ℕ))) (g : Gate) : Bool ⊕ (Bool × T ℕ) :=
  match g.inputs with
  | [] => Sum.inl (g.op.eval [])
  | [a] => mk (fun x _ => g.op.eval [x]) (W.getD a (Sum.inl false)) (Sum.inl false)
  | [a, b] => mk (fun x y => g.op.eval [x, y]) (W.getD a (Sum.inl false)) (W.getD b (Sum.inl false))
  | _ => Sum.inl false

noncomputable def wiresS (gs : List Gate) (W : List (Bool ⊕ (Bool × T ℕ))) :
    List (Bool ⊕ (Bool × T ℕ)) :=
  gs.foldl (fun w g => w ++ [gateS w g]) W

theorem getD_map_evalS (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × T ℕ))) (i : ℕ) :
    (W.map (evalS e)).getD i false = evalS e (W.getD i (Sum.inl false)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases W[i]? <;> simp [evalS]

theorem gateS_eval (e : ℕ → Bool) (W : List (Bool ⊕ (Bool × T ℕ))) (g : Gate)
    (hlen : g.inputs.length ≤ 2) :
    evalS e (gateS W g) = g.op.eval (g.inputs.map fun i => (W.map (evalS e)).getD i false) := by
  obtain ⟨op, ins⟩ := g
  simp only [getD_map_evalS]
  match ins, hlen with
  | [], _ => simp [gateS, evalS]
  | [a], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp [evalS]
  | [a, b], _ =>
    simp only [gateS]
    rw [mk_eval]
    simp

theorem wiresS_eval (e : ℕ → Bool) (gs : List Gate) (hF : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ W : List (Bool ⊕ (Bool × T ℕ)), (wiresS gs W).map (evalS e) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (W.map (evalS e)) := by
  induction gs with
  | nil => intro W; rfl
  | cons g gs ih =>
    intro W
    have h1 := hF g (by simp)
    have := ih (fun g' hg' => hF g' (by simp [hg'])) (W ++ [gateS W g])
    simp only [wiresS, List.foldl_cons] at this ⊢
    rw [this]
    simp [gateS_eval e W g h1]

def Cov (S : Finset (T ℕ)) (W : List (Bool ⊕ (Bool × T ℕ))) : Prop := ∀ σ ∈ W, gatesS σ ⊆ S

theorem cov_getD {S : Finset (T ℕ)} {W : List (Bool ⊕ (Bool × T ℕ))} (h : Cov S W) (a : ℕ) :
    gatesS (W.getD a (Sum.inl false)) ⊆ S := by
  rw [List.getD_eq_getElem?_getD]
  cases hq : W[a]? with
  | none => simp [gatesS]
  | some t => exact h t (List.mem_of_getElem? hq)

theorem gateS_gates {S : Finset (T ℕ)} {W : List (Bool ⊕ (Bool × T ℕ))} (h : Cov S W) (g : Gate) :
    ∃ S' : Finset (T ℕ), S'.card ≤ S.card + (if (g.inputs.length == 2) = true then 1 else 0) ∧
      S ⊆ S' ∧ gatesS (gateS W g) ⊆ S' := by
  obtain ⟨op, ins⟩ := g
  have h0 := cov_getD h
  match ins with
  | [] => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩
  | [a] =>
    refine ⟨S, by simp, subset_refl _, ?_⟩
    intro x hx
    simp only [gateS] at hx
    rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, h1, -⟩
    · exact h0 a h1
    · simp [gatesS] at h1
    · exact absurd trivial h1
  | [a, b] =>
    refine ⟨insert (und (leaf 0) (gateS W ⟨op, [a, b]⟩)) S, ?_, Finset.subset_insert _ _, ?_⟩
    · have := Finset.card_insert_le (und (leaf 0) (gateS W ⟨op, [a, b]⟩)) S
      simpa using this
    · intro x hx
      simp only [gateS] at hx ⊢
      rcases mk_gates _ _ _ x hx with h1 | h1 | ⟨-, -, -, -, h1⟩
      · exact Finset.mem_insert_of_mem (h0 a h1)
      · exact Finset.mem_insert_of_mem (h0 b h1)
      · rw [h1]
        simp [und]
  | _ :: _ :: _ :: _ => exact ⟨S, by simp, subset_refl _, by simp [gateS, gatesS]⟩

theorem wiresS_cov (gs : List Gate) : ∀ (W : List (Bool ⊕ (Bool × T ℕ))) (S : Finset (T ℕ)),
    Cov S W → ∃ S' : Finset (T ℕ),
      S'.card ≤ S.card + gs.countP (fun g => g.inputs.length == 2) ∧ Cov S' (wiresS gs W) := by
  induction gs with
  | nil => intro W S h; exact ⟨S, by simp, h⟩
  | cons g gs ih =>
    intro W S h
    obtain ⟨S1, hc1, hsub, hg⟩ := gateS_gates h g
    have hc : Cov S1 (W ++ [gateS W g]) := by
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact (h t ht).trans hsub
      · rw [List.mem_singleton.mp ht]; exact hg
    obtain ⟨S', hS', hcov⟩ := ih (W ++ [gateS W g]) _ hc
    refine ⟨S', ?_, hcov⟩
    rw [List.countP_cons]
    omega

theorem conv (m : ℕ) (C : Circuit) (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ σ : Bool ⊕ (Bool × T ℕ),
      (gatesS σ).card ≤ C.gates.countP (fun g => g.inputs.length == 2) ∧
      ∀ x : List Bool, x.length = m → evalS (fun i => x.getD i false) σ = C.eval x := by
  let W0 : List (Bool ⊕ (Bool × T ℕ)) := (List.range m).map (fun i => Sum.inr (false, leaf i))
  refine ⟨(wiresS C.gates W0).getD C.output (Sum.inl false), ?_, ?_⟩
  · obtain ⟨S, hS, hcov⟩ := wiresS_cov C.gates W0 ∅ (by
      intro t ht
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ht
      simp [gatesS, gates])
    have := Finset.card_le_card (cov_getD hcov C.output)
    simp only [Finset.card_empty, zero_add] at hS
    exact this.trans hS
  · intro x hx
    have h0 : W0.map (evalS fun i => x.getD i false) = x := by
      apply List.ext_getElem
      · simp [W0, hx]
      · intro i h1 h2
        simp [W0, evalS, eval, h2]
    have := wiresS_eval (fun i => x.getD i false) C.gates hF W0
    rw [h0] at this
    unfold Circuit.eval Circuit.wires
    rw [← this, getD_map_evalS]

theorem sub_leaves2 {ι : Type} (Z : Finset ι) (t : T ι) :
    ∀ i ∈ leavesS (sub Z t), i ∈ leaves t ∧ i ∉ Z :=
  fun _ hi => Finset.mem_sdiff.mp (sub_leaves Z t hi)

theorem sub_of_or {ι : Type} (L P Q : Finset ι) (h : ∀ i ∈ L, i ∈ P ∨ i ∈ Q) : L ⊆ P ∪ Q :=
  fun i hi => Finset.mem_union.mpr (h i hi)

noncomputable def subS (Z : Finset ℕ) : Bool ⊕ (Bool × T ℕ) → Bool ⊕ (Bool × T ℕ)
  | Sum.inl c => Sum.inl c
  | Sum.inr (s, t) =>
    match sub Z t with
    | Sum.inl c => Sum.inl (xor s c)
    | Sum.inr (s', t') => Sum.inr (xor s s', t')

theorem subS_spec (Z : Finset ℕ) (σ : Bool ⊕ (Bool × T ℕ)) :
    NormS (subS Z σ) ∧ (∀ i ∈ leavesS (subS Z σ), i ∈ leavesS σ ∧ i ∉ Z) ∧
      (gatesS (subS Z σ)).card ≤ (gatesS σ).card ∧
      ∀ e : ℕ → Bool, (∀ i ∈ Z, e i = false) → evalS e (subS Z σ) = evalS e σ := by
  rcases σ with c | ⟨s, t⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [subS, NormS, gatesS, leavesS, evalS]
  · have hn := sub_norm Z t
    have hl := sub_leaves2 Z t
    have hs := sub_size Z t
    have he : ∀ e : ℕ → Bool, (∀ i ∈ Z, e i = false) → evalS e (sub Z t) = eval e t := by
      intro e hz
      rw [sub_eval]
      congr 1
      funext i
      split_ifs with hi
      · exact (hz i hi).symm
      · rfl
    simp only [subS]
    cases h : sub Z t with
    | inl c =>
      refine ⟨by simp [NormS, gatesS], by simp [leavesS], by simp [gatesS], fun e hz => ?_⟩
      have := he e hz
      rw [h] at this
      simp only [evalS] at this ⊢
      rw [this]
    | inr p =>
      obtain ⟨s', t'⟩ := p
      rw [h] at hn hl hs
      refine ⟨hn, hl, ?_, fun e hz => ?_⟩
      · simp only [gatesS] at hs ⊢
        unfold size at hs
        omega
      · have := he e hz
        rw [h] at this
        simp only [evalS] at this ⊢
        rw [← this, Bool.xor_assoc]

theorem oneEach_getD {n m : ℕ} (u : Fin n) (v : Fin m) (i : ℕ) :
    (PEqualNP.Represents.oneEach u v).getD i false =
      ind (some u.val) (some (n + v.val)) i := by
  unfold PEqualNP.Represents.oneEach ind
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn,
    List.getElem?_ofFn]
  have hu := u.isLt
  have hv := v.isLt
  split_ifs with h1 h2
  · simp only [Option.getD_some, Option.some.injEq, Fin.ext_iff]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    omega
  · simp only [Option.getD_some, Option.some.injEq, Fin.ext_iff]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.or_eq_true]
    omega
  · simp only [Option.getD_none, Option.some.injEq]
    symm
    rw [Bool.eq_false_iff]
    simp only [ne_eq, Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem dist_size {α β : Type} (d : ℕ) (R : Finset α) (S : Finset β) (hd : 1 ≤ d)
    (h2 : 2 ≤ R.card ∨ 2 ≤ S.card)
    (hr : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d ≤ S.card)
    (hc : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ R.card) : d ≤ R.card ∧ d ≤ S.card := by
  by_cases hR : 2 ≤ R.card
  · obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp hR
    have hS := hr u hu u' hu' hne
    by_cases hS2 : 2 ≤ S.card
    · obtain ⟨v, hv, v', hv', hne'⟩ := Finset.one_lt_card.mp hS2
      exact ⟨hc v hv v' hv' hne', hS⟩
    · exact ⟨by omega, hS⟩
  · have hS2 : 2 ≤ S.card := by omega
    obtain ⟨v, hv, v', hv', hne'⟩ := Finset.one_lt_card.mp hS2
    have hRd := hc v hv v' hv' hne'
    exact ⟨hRd, by omega⟩

theorem core_obs (n m d : ℕ) (R : Finset (Fin n)) (S : Finset (Fin m)) (C : Circuit)
    (hd1 : 1 ≤ d) (h2 : 2 ≤ R.card ∨ 2 ≤ S.card)
    (hrow : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d ≤ (S.filter (fun v =>
      C.eval (PEqualNP.Represents.oneEach u v) ≠ C.eval (PEqualNP.Represents.oneEach u' v))).card)
    (hcol : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ (R.filter (fun u =>
      C.eval (PEqualNP.Represents.oneEach u v) ≠ C.eval (PEqualNP.Represents.oneEach u v'))).card)
    (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    R.card + S.card + d ≤ C.gates.countP (fun g => g.inputs.length == 2) + 7 := by
  obtain ⟨σ0, hsz0, hev0⟩ := conv (n + m) C hF
  let rw' : Fin n → ℕ := fun u => u.val
  let cw : Fin m → ℕ := fun v => n + v.val
  have hrinj : Function.Injective rw' := fun a b h => Fin.ext h
  have hcinj : Function.Injective cw := fun a b h => Fin.ext (by simpa [cw] using h)
  let P : Finset ℕ := R.image rw'
  let Q : Finset ℕ := S.image cw
  have hPc : P.card = R.card := Finset.card_image_of_injective _ hrinj
  have hQc : Q.card = S.card := Finset.card_image_of_injective _ hcinj
  have hdis : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hx'
    have := u.isLt
    simp only [cw, rw'] at hv
    omega
  let Z : Finset ℕ := leavesS σ0 \ (P ∪ Q)
  obtain ⟨hN, hl, hsz, hev⟩ := subS_spec Z σ0
  have hl' : ∀ i ∈ leavesS (subS Z σ0), i ∈ P ∨ i ∈ Q := by
    intro i hi
    have h1 := hl i hi
    by_contra hcon
    exact h1.2 (Finset.mem_sdiff.mpr ⟨h1.1, fun h => hcon (Finset.mem_union.mp h)⟩)
  have hval : ∀ u ∈ R, ∀ v ∈ S, valS (subS Z σ0) (some (rw' u)) (some (cw v)) =
      C.eval (PEqualNP.Represents.oneEach u v) := by
    intro u hu v hv
    unfold valS
    rw [hev, ← hev0 (PEqualNP.Represents.oneEach u v) (by simp [PEqualNP.Represents.oneEach])]
    · congr 1
      funext i
      rw [oneEach_getD]
    · intro i hi
      have hiPQ : i ∉ P ∪ Q := (Finset.mem_sdiff.mp hi).2
      have h1 : rw' u ≠ i := fun h => hiPQ (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem _ hu))
      have h2 : cw v ≠ i := fun h => hiPQ (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem _ hv))
      simp [ind, h1, h2]
  have hcomm : ∀ x z : Option ℕ, valS (subS Z σ0) x z = valS (subS Z σ0) z x := by
    intro x z
    unfold valS
    congr 1
    funext i
    simp [ind, Bool.or_comm]
  have hsizes := dist_size d R S hd1 h2
    (fun u hu u' hu' hne => (hrow u hu u' hu' hne).trans (Finset.card_filter_le _ _))
    (fun v hv v' hv' hne => (hcol v hv v' hv' hne).trans (Finset.card_filter_le _ _))
  have hH : Hyp d (valS (subS Z σ0)) P Q false false := by
    refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
    rotate_left 2
    · intro h; cases h
    · intro h; cases h
    · intro x hx x' hx' hne
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hx'
      have huu : u ≠ u' := fun h => hne (by rw [h])
      refine (hrow u hu u' hu' huu).trans ?_
      unfold Dd
      rw [Finset.filter_image, Finset.card_image_of_injective _ hcinj]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨hvS, hvne⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨hvS, ?_⟩
      rw [hval u hu v hvS, hval u' hu' v hvS]
      exact hvne
    · intro z hz z' hz' hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hz'
      have hvv : v ≠ v' := fun h => hne (by rw [h])
      refine (hcol v hv v' hv' hvv).trans ?_
      unfold Dd
      rw [Finset.filter_image, Finset.card_image_of_injective _ hrinj]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨huR, hune⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨huR, ?_⟩
      rw [hcomm (some (cw v)), hcomm (some (cw v')), hval u huR v hv, hval u huR v' hv']
      exact hune
  have hmain := main d hd1 (subS Z σ0) P Q false false hN hdis
    (sub_of_or _ P Q hl') hH
  have hK : Kc false false = 7 := by simp [Kc]
  omega

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

theorem tri {α : Type} [DecidableEq α] (T : Finset α) (a b a' b' : α → Bool) :
    (T.filter (fun v => a v ≠ b v)).card ≤ (T.filter (fun v => a' v ≠ b' v)).card +
      (T.filter (fun v => a' v ≠ a v)).card + (T.filter (fun v => b' v ≠ b v)).card := by
  have hsub : T.filter (fun v => a v ≠ b v) ⊆ (T.filter (fun v => a' v ≠ b' v) ∪
      T.filter (fun v => a' v ≠ a v)) ∪ T.filter (fun v => b' v ≠ b v) := by
    intro v hv
    obtain ⟨hvT, hne⟩ := Finset.mem_filter.mp hv
    simp only [Finset.mem_union, Finset.mem_filter, hvT, true_and]
    by_cases h1 : a' v = a v
    · by_cases h3 : b' v = b v
      · left; left; rw [h1, h3]; exact hne
      · right; exact h3
    · left; right; exact h1
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (T.filter (fun v => a' v ≠ b' v) ∪
    T.filter (fun v => a' v ≠ a v)) (T.filter (fun v => b' v ≠ b v))
  have h3 := Finset.card_union_le (T.filter (fun v => a' v ≠ b' v))
    (T.filter (fun v => a' v ≠ a v))
  omega

theorem errLine (n m d er ec : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n))
    (S : Finset (Fin m)) (C : Circuit) (hd : 1 ≤ d) (h2 : 2 ≤ R.card ∨ 2 ≤ S.card)
    (hrow : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d + 2 * er ≤ (S.filter (fun v => A u v ≠ A u' v)).card)
    (hcol : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d + 2 * ec ≤ (R.filter (fun u => A u v ≠ A u v')).card)
    (herow : ∀ u ∈ R, (S.filter (fun v => C.eval (oneEach u v) ≠ A u v)).card ≤ er)
    (hecol : ∀ v ∈ S, (R.filter (fun u => C.eval (oneEach u v) ≠ A u v)).card ≤ ec)
    (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    R.card + S.card + d ≤ C.gates.countP (fun g => g.inputs.length == 2) + 7 := by
  apply core_obs n m d R S C hd h2 ?_ ?_ hF
  · intro u hu u' hu' hne
    have h1 := hrow u hu u' hu' hne
    have h2' := tri S (fun v => A u v) (fun v => A u' v) (fun v => C.eval (oneEach u v))
      (fun v => C.eval (oneEach u' v))
    have h3 := herow u hu
    have h4 := herow u' hu'
    omega
  · intro v hv v' hv' hne
    have h1 := hcol v hv v' hv' hne
    have h2' := tri R (fun u => A u v) (fun u => A u v') (fun u => C.eval (oneEach u v))
      (fun u => C.eval (oneEach u v'))
    have h3 := hecol v hv
    have h4 := hecol v' hv'
    omega

theorem markov {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ) (c : ℕ) :
    (s.filter (fun x => c ≤ f x)).card * c ≤ ∑ x ∈ s, f x := by
  calc (s.filter (fun x => c ≤ f x)).card * c
      = ∑ _x ∈ s.filter (fun x => c ≤ f x), c := by simp
    _ ≤ ∑ x ∈ s.filter (fun x => c ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ s, f x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem sumRow {α β : Type} [DecidableEq α] [DecidableEq β] (R : Finset α) (S : Finset β)
    (p : α → β → Bool) :
    ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card =
      ∑ u ∈ R, (S.filter (fun v => p u v = true)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_filter]

theorem sumCol {α β : Type} [DecidableEq α] [DecidableEq β] (R : Finset α) (S : Finset β)
    (p : α → β → Bool) :
    ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card =
      ∑ v ∈ S, (R.filter (fun u => p u v = true)).card := by
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.card_filter]

theorem fewBad {α β : Type} [DecidableEq α] [DecidableEq β] (R : Finset α) (S : Finset β)
    (p : α → β → Bool) (c : ℕ) :
    R.card ≤ (R.filter (fun u => (S.filter (fun v => p u v = true)).card < c)).card +
      (R.filter (fun u => c ≤ (S.filter (fun v => p u v = true)).card)).card ∧
    (R.filter (fun u => c ≤ (S.filter (fun v => p u v = true)).card)).card * c ≤
      ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card := by
  constructor
  · have h := Finset.card_filter_add_card_filter_not (s := R)
      (fun u => (S.filter (fun v => p u v = true)).card < c)
    have h' : R.filter (fun u => ¬ (S.filter (fun v => p u v = true)).card < c) =
        R.filter (fun u => c ≤ (S.filter (fun v => p u v = true)).card) := by
      apply Finset.filter_congr
      intro u _
      exact not_lt
    rw [h'] at h
    omega
  · rw [sumRow]
    exact markov R (fun u => (S.filter (fun v => p u v = true)).card) c

theorem subDist {β : Type} [DecidableEq β] (S S' : Finset β) (hS : S' ⊆ S) (q : β → Prop)
    [DecidablePred q] : (S.filter q).card ≤ (S'.filter q).card + (S.card - S'.card) := by
  have hsub : S.filter q ⊆ S'.filter q ∪ (S \ S') := by
    intro v hv
    obtain ⟨hvS, hq⟩ := Finset.mem_filter.mp hv
    by_cases h : v ∈ S'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvS, h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (S'.filter q) (S \ S')
  have h3 := Finset.card_sdiff_of_subset hS
  omega

theorem peel {α β : Type} [DecidableEq α] [DecidableEq β] (p : α → β → Bool) (t : ℕ) :
    ∀ (N : ℕ) (R : Finset α) (S : Finset β), R.card + S.card = N →
    ∃ (R' : Finset α) (S' : Finset β), R' ⊆ R ∧ S' ⊆ S ∧
      (∀ u ∈ R', (S'.filter (fun v => p u v = true)).card ≤ t) ∧
      (∀ v ∈ S', (R'.filter (fun u => p u v = true)).card ≤ t) ∧
      ((R.card - R'.card) + (S.card - S'.card)) * (t + 1) ≤
        ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro R S hN
    by_cases hr : ∃ u ∈ R, t < (S.filter (fun v => p u v = true)).card
    · obtain ⟨u, hu, hbad⟩ := hr
      have hc : (R.erase u).card + 1 = R.card := Finset.card_erase_add_one hu
      obtain ⟨R', S', hR', hS', h1, h2, h3⟩ := ih ((R.erase u).card + S.card) (by omega)
        (R.erase u) S rfl
      refine ⟨R', S', hR'.trans (Finset.erase_subset _ _), hS', h1, h2, ?_⟩
      have hsum : ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card =
          (S.filter (fun v => p u v = true)).card +
          (((R.erase u) ×ˢ S).filter (fun z => p z.1 z.2 = true)).card := by
        rw [sumRow, sumRow]
        exact (Finset.add_sum_erase R (fun x => (S.filter (fun w => p x w = true)).card) hu).symm
      have hle := Finset.card_le_card hR'
      have e1 : (R.card - R'.card) + (S.card - S'.card) =
          ((R.erase u).card - R'.card) + (S.card - S'.card) + 1 := by omega
      rw [e1, hsum, Nat.add_mul]
      omega
    · by_cases hcn : ∃ v ∈ S, t < (R.filter (fun u => p u v = true)).card
      · obtain ⟨v, hv, hbad⟩ := hcn
        have hc : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hv
        obtain ⟨R', S', hR', hS', h1, h2, h3⟩ := ih (R.card + (S.erase v).card) (by omega)
          R (S.erase v) rfl
        refine ⟨R', S', hR', hS'.trans (Finset.erase_subset _ _), h1, h2, ?_⟩
        have hsum : ((R ×ˢ S).filter (fun z => p z.1 z.2 = true)).card =
            (R.filter (fun u => p u v = true)).card +
            ((R ×ˢ (S.erase v)).filter (fun z => p z.1 z.2 = true)).card := by
          rw [sumCol, sumCol]
          exact (Finset.add_sum_erase S (fun x => (R.filter (fun w => p w x = true)).card) hv).symm
        have hle := Finset.card_le_card hS'
        have e1 : (R.card - R'.card) + (S.card - S'.card) =
            (R.card - R'.card) + ((S.erase v).card - S'.card) + 1 := by omega
        rw [e1, hsum, Nat.add_mul]
        omega
      · refine ⟨R, S, Finset.Subset.refl _, Finset.Subset.refl _, ?_, ?_, by simp⟩
        · intro u hu
          by_contra hcon
          exact hr ⟨u, hu, by omega⟩
        · intro v hv
          by_contra hcon
          exact hcn ⟨v, hv, by omega⟩

theorem errThreshold (n m d t : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n))
    (S : Finset (Fin m)) (C : Circuit) (h2 : 2 ≤ R.card ∨ 2 ≤ S.card)
    (hrow : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d ≤ (S.filter (fun v => A u v ≠ A u' v)).card)
    (hcol : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ (R.filter (fun u => A u v ≠ A u v')).card)
    (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hk : ((R ×ˢ S).filter (fun z => C.eval (oneEach z.1 z.2) ≠ A z.1 z.2)).card / (t + 1) +
      2 * t + 1 ≤ d) :
    R.card + S.card + d ≤ C.gates.countP (fun g => g.inputs.length == 2) + 7 + 2 * t +
      2 * (((R ×ˢ S).filter (fun z => C.eval (oneEach z.1 z.2) ≠ A z.1 z.2)).card / (t + 1)) := by
  have he : ((R ×ˢ S).filter (fun z => C.eval (oneEach z.1 z.2) ≠ A z.1 z.2)) =
      ((R ×ˢ S).filter (fun z => (C.eval (oneEach z.1 z.2) != A z.1 z.2) = true)) := by
    apply Finset.filter_congr
    intro z _
    simp
  rw [he] at hk ⊢
  obtain ⟨R', S', hR'sub, hS'sub, hre, hce, hcnt⟩ :=
    peel (fun (u : Fin n) (v : Fin m) => C.eval (oneEach u v) != A u v) t _ R S rfl
  generalize ((R ×ˢ S).filter
    (fun z => (C.eval (oneEach z.1 z.2) != A z.1 z.2) = true)).card = e at hk hcnt ⊢
  have hpq : (R.card - R'.card) + (S.card - S'.card) ≤ e / (t + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr hcnt
  generalize e / (t + 1) = k at hk hpq ⊢
  have hcR := Finset.card_le_card hR'sub
  have hcS := Finset.card_le_card hS'sub
  by_cases hdeg : 2 ≤ R'.card ∨ 2 ≤ S'.card
  · have key := errLine n m (d - k - 2 * t) t t A R' S' C (by omega) hdeg ?_ ?_ ?_ ?_ hF
    · omega
    · intro u hu u' hu' hne
      have h1 := hrow u (hR'sub hu) u' (hR'sub hu') hne
      have h3 := subDist S S' hS'sub (fun v => A u v ≠ A u' v)
      omega
    · intro v hv v' hv' hne
      have h1 := hcol v (hS'sub hv) v' (hS'sub hv') hne
      have h3 := subDist R R' hR'sub (fun u => A u v ≠ A u v')
      omega
    · intro u hu
      have h1 := hre u hu
      have h3 : (S'.filter (fun v => C.eval (oneEach u v) ≠ A u v)) =
          (S'.filter (fun v => (C.eval (oneEach u v) != A u v) = true)) := by
        apply Finset.filter_congr; intro v _; simp
      rw [h3]
      exact h1
    · intro v hv
      have h1 := hce v hv
      have h3 : (R'.filter (fun u => C.eval (oneEach u v) ≠ A u v)) =
          (R'.filter (fun u => (C.eval (oneEach u v) != A u v) = true)) := by
        apply Finset.filter_congr; intro u _; simp
      rw [h3]
      exact h1
  · have hdS : 2 ≤ R.card → d ≤ S.card := by
      intro h
      obtain ⟨u, hu, u', hu', hne⟩ := Finset.one_lt_card.mp h
      have h1 := hrow u hu u' hu' hne
      have h3 := Finset.card_filter_le S (fun v => A u v ≠ A u' v)
      omega
    have hdR : 2 ≤ S.card → d ≤ R.card := by
      intro h
      obtain ⟨v, hv, v', hv', hne⟩ := Finset.one_lt_card.mp h
      have h1 := hcol v hv v' hv' hne
      have h3 := Finset.card_filter_le R (fun u => A u v ≠ A u v')
      omega
    rcases h2 with h | h
    · have := hdS h
      omega
    · have := hdR h
      omega

theorem reps {α β : Type} [DecidableEq α] (O : α → β → Bool) (S : Finset β) (R : Finset α) :
    ∃ R0 : Finset α, R0 ⊆ R ∧ (∀ u ∈ R, ∃ u0 ∈ R0, ∀ v ∈ S, O u0 v = O u v) ∧
      (∀ u ∈ R0, ∀ u' ∈ R0, u ≠ u' → ∃ v ∈ S, O u v ≠ O u' v) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  | insert a R _ ih =>
    obtain ⟨R0, hsub, hrep, hdist⟩ := ih
    by_cases hex : ∃ u0 ∈ R0, ∀ v ∈ S, O u0 v = O a v
    · refine ⟨R0, hsub.trans (Finset.subset_insert _ _), ?_, hdist⟩
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hex
      · exact hrep u hu
    · refine ⟨insert a R0, Finset.insert_subset_insert _ hsub, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨u, Finset.mem_insert_self _ _, fun _ _ => rfl⟩
        · obtain ⟨u0, hu0, h⟩ := hrep u hu
          exact ⟨u0, Finset.mem_insert_of_mem hu0, h⟩
      · have hnew : ∀ u ∈ R0, ∃ v ∈ S, O u v ≠ O a v := by
          intro u hu
          by_contra hcon
          apply hex
          refine ⟨u, hu, fun v hv => ?_⟩
          by_contra hne
          exact hcon ⟨v, hv, hne⟩
        intro u hu u' hu' hne
        rcases Finset.mem_insert.mp hu with h1 | h1
        · rcases Finset.mem_insert.mp hu' with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · obtain ⟨v, hv, h⟩ := hnew u' h2
            rw [h1]
            exact ⟨v, hv, fun h' => h h'.symm⟩
        · rcases Finset.mem_insert.mp hu' with h2 | h2
          · rw [h2]
            exact hnew u h1
          · exact hdist u h1 u' h2 hne

theorem goodLe {α β : Type} [DecidableEq α] [DecidableEq β] (O A : α → β → Bool) (S : Finset β)
    (R R0 : Finset α) (d : ℕ)
    (hrep : ∀ u ∈ R, ∃ u0 ∈ R0, ∀ v ∈ S, O u0 v = O u v)
    (hrow : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d ≤ (S.filter (fun v => A u v ≠ A u' v)).card) :
    (R.filter (fun u => (S.filter (fun v => (O u v != A u v) = true)).card < (d + 1) / 2)).card ≤
      R0.card := by
  have hrep' : ∀ u : α, ∃ u0 : α, u ∈ R → (u0 ∈ R0 ∧ ∀ v ∈ S, O u0 v = O u v) := by
    intro u
    by_cases hu : u ∈ R
    · obtain ⟨u0, h0, h1⟩ := hrep u hu
      exact ⟨u0, fun _ => ⟨h0, h1⟩⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose f hf using hrep'
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    exact (hf u (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).1).1
  · intro u hu1 u' hu1' hff
    have hu1 := Finset.mem_coe.mp hu1
    have hu1' := Finset.mem_coe.mp hu1'
    obtain ⟨huR, hue⟩ := Finset.mem_filter.mp hu1
    obtain ⟨huR', hue'⟩ := Finset.mem_filter.mp hu1'
    have hu2 := (hf u huR).2
    have hu2' := (hf u' huR').2
    rw [← hff] at hu2'
    by_contra hne
    have h1 := hrow u huR u' huR' hne
    have h2 := tri S (fun v => A u v) (fun v => A u' v) (fun v => O u v) (fun v => O u' v)
    have h3 : (S.filter (fun v => O u v ≠ O u' v)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      rw [not_not, ← hu2 v hv, ← hu2' v hv]
    have h4 : (S.filter (fun v => O u v ≠ A u v)) =
        (S.filter (fun v => (O u v != A u v) = true)) := by
      apply Finset.filter_congr; intro v _; simp
    have h5 : (S.filter (fun v => O u' v ≠ A u' v)) =
        (S.filter (fun v => (O u' v != A u' v) = true)) := by
      apply Finset.filter_congr; intro v _; simp
    rw [h3, h4, h5] at h2
    omega

theorem errDistinct (n m d : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n))
    (S : Finset (Fin m)) (C : Circuit)
    (hrow : ∀ u ∈ R, ∀ u' ∈ R, u ≠ u' → d ≤ (S.filter (fun v => A u v ≠ A u' v)).card)
    (hcol : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → d ≤ (R.filter (fun u => A u v ≠ A u v')).card)
    (hF : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    d * (R.card + S.card) ≤ d * (C.gates.countP (fun g => g.inputs.length == 2) + 6) +
      4 * ((R ×ˢ S).filter (fun z => C.eval (oneEach z.1 z.2) ≠ A z.1 z.2)).card := by
  have he : ((R ×ˢ S).filter (fun z => C.eval (oneEach z.1 z.2) ≠ A z.1 z.2)) =
      ((R ×ˢ S).filter (fun z => (C.eval (oneEach z.1 z.2) != A z.1 z.2) = true)) := by
    apply Finset.filter_congr
    intro z _
    simp
  rw [he]
  generalize hedef : ((R ×ˢ S).filter
    (fun z => (C.eval (oneEach z.1 z.2) != A z.1 z.2) = true)).card = e
  generalize hbdef : C.gates.countP (fun g => g.inputs.length == 2) = b
  obtain ⟨hR1, hR2⟩ := fewBad R S (fun u v => C.eval (oneEach u v) != A u v) ((d + 1) / 2)
  obtain ⟨hS1, hS2⟩ := fewBad S R (fun v u => C.eval (oneEach u v) != A u v) ((d + 1) / 2)
  have hsw : ((S ×ˢ R).filter (fun z => (C.eval (oneEach z.2 z.1) != A z.2 z.1) = true)).card = e := by
    rw [← hedef, sumRow S R (fun v u => C.eval (oneEach u v) != A u v),
      sumCol R S (fun u v => C.eval (oneEach u v) != A u v)]
  rw [hedef] at hR2
  rw [hsw] at hS2
  obtain ⟨R0, hR0sub, hR0rep, hR0dist⟩ := reps (fun u v => C.eval (oneEach u v)) S R
  obtain ⟨S0, hS0sub, hS0rep, hS0dist⟩ := reps (fun v u => C.eval (oneEach u v)) R S
  have hgR := goodLe (fun u v => C.eval (oneEach u v)) A S R R0 d hR0rep hrow
  have hgS := goodLe (fun v u => C.eval (oneEach u v)) (fun v u => A u v) R S S0 d hS0rep hcol
  generalize (R.filter (fun u => (d + 1) / 2 ≤
    (S.filter (fun v => (C.eval (oneEach u v) != A u v) = true)).card)).card = bR at hR1 hR2
  generalize (S.filter (fun v => (d + 1) / 2 ≤
    (R.filter (fun u => (C.eval (oneEach u v) != A u v) = true)).card)).card = bS at hS1 hS2
  have hRle : R.card ≤ R0.card + bR := by omega
  have hSle : S.card ≤ S0.card + bS := by omega
  have hbRd : d * bR ≤ 2 * e := by
    have : bR * d ≤ bR * (2 * ((d + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hbSd : d * bS ≤ 2 * e := by
    have : bS * d ≤ bS * (2 * ((d + 1) / 2)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h0 : R0.card + S0.card ≤ b + 6 := by
    by_cases hdeg : 2 ≤ R0.card ∨ 2 ≤ S0.card
    · have key := core_obs n m 1 R0 S0 C (le_refl 1) hdeg ?_ ?_ hF
      · rw [hbdef] at key; omega
      · intro u hu u' hu' hne
        obtain ⟨v, hv, hdiff⟩ := hR0dist u hu u' hu' hne
        obtain ⟨v0, hv0, hagree⟩ := hS0rep v hv
        apply Finset.card_pos.mpr
        refine ⟨v0, Finset.mem_filter.mpr ⟨hv0, ?_⟩⟩
        have e1 := hagree u (hR0sub hu)
        have e2 := hagree u' (hR0sub hu')
        rw [e1, e2]
        exact hdiff
      · intro v hv v' hv' hne
        obtain ⟨u, hu, hdiff⟩ := hS0dist v hv v' hv' hne
        obtain ⟨u0, hu0, hagree⟩ := hR0rep u hu
        apply Finset.card_pos.mpr
        refine ⟨u0, Finset.mem_filter.mpr ⟨hu0, ?_⟩⟩
        have e1 := hagree v (hS0sub hv)
        have e2 := hagree v' (hS0sub hv')
        rw [e1, e2]
        exact hdiff
    · omega
  have hmain : d * (R.card + S.card) ≤ d * (R0.card + S0.card) + d * bR + d * bS := by
    have : R.card + S.card ≤ R0.card + S0.card + bR + bS := by omega
    calc d * (R.card + S.card) ≤ d * (R0.card + S0.card + bR + bS) := Nat.mul_le_mul_left _ this
      _ = d * (R0.card + S0.card) + d * bR + d * bS := by ring
  have h0' : d * (R0.card + S0.card) ≤ d * (b + 6) := Nat.mul_le_mul_left _ h0
  omega

end PEqualNP.Outside.L_meta_115677


theorem PEqualNP.Outside.L_meta_115677 : ∀ (n m : ℕ) (F : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (R : Finset (Fin n)) (S : Finset (Fin m)) (er ec d : ℕ),
  (∀ g ∈ C.gates, g.inputs.length ≤ 2) →
  (2 ≤ R.card ∨ 2 ≤ S.card) → 1 ≤ d →
  (∀ r ∈ R, (S.filter (fun s => C.eval (PEqualNP.Represents.oneEach r s) ≠ F r s)).card ≤ er) →
  (∀ s ∈ S, (R.filter (fun r => C.eval (PEqualNP.Represents.oneEach r s) ≠ F r s)).card ≤ ec) →
  (∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → d + 2 * er ≤ (S.filter (fun s => F r s ≠ F r' s)).card) →
  (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → d + 2 * ec ≤ (R.filter (fun r => F r s ≠ F r s')).card) →
  R.card + S.card + d ≤ C.gates.countP (fun gate => gate.inputs.length == 2) + 7 := by
  intro n m F C R S er ec d hF h2 hd herow hecol hrow hcol
  exact PEqualNP.Outside.L_meta_115677.errLine n m d er ec F R S C hd h2 hrow hcol herow hecol hF
