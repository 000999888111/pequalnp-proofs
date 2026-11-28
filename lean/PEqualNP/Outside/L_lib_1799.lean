import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1799

section Helpers

private def parSum {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S : Finset α) : Finset (Fin h) :=
  Finset.univ.filter (fun j : Fin h => (S.filter (fun x => j ∈ f x)).card % 2 = 1)

private lemma mem_parSum {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S : Finset α) (j : Fin h) :
    j ∈ parSum f S ↔ (S.filter (fun x => j ∈ f x)).card % 2 = 1 := by
  simp [parSum]

private lemma parSum_eq_empty_iff {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S : Finset α) :
    parSum f S = ∅ ↔ ∀ j : Fin h, (S.filter (fun x => j ∈ f x)).card % 2 = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h0 j
    have hj := h0 j
    rw [mem_parSum] at hj
    omega
  · intro h0 j hj
    rw [mem_parSum] at hj
    have := h0 j
    omega

private lemma parSum_empty {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) : parSum f ∅ = ∅ := by
  rw [parSum_eq_empty_iff]
  intro j
  simp

private lemma parSum_singleton {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (x : α) : parSum f {x} = f x := by
  ext j
  rw [mem_parSum, Finset.filter_singleton]
  by_cases hj : j ∈ f x <;> simp [hj]

private lemma parSum_union_disjoint {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) {S T : Finset α} (hdisj : Disjoint S T) (j : Fin h) :
    j ∈ parSum f (S ∪ T) ↔ (j ∈ parSum f S ↔ j ∉ parSum f T) := by
  rw [mem_parSum, mem_parSum, mem_parSum]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  omega

private lemma parSum_insert {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) {S : Finset α} {x : α} (hx : x ∉ S) (j : Fin h) :
    j ∈ parSum f (insert x S) ↔ (j ∈ f x ↔ j ∉ parSum f S) := by
  have h1 : insert x S = {x} ∪ S := by simp
  rw [h1, parSum_union_disjoint f (by simp [hx]), parSum_singleton]

private lemma parSum_insert_pair {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) {S : Finset α} {x y : α}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) (heq : f x = f y) :
    parSum f (insert x (insert y S)) = parSum f S := by
  ext j
  have hx' : x ∉ insert y S := by simp [hxy, hx]
  rw [parSum_insert f hx', parSum_insert f hy, heq]
  tauto

private lemma parSum_sdiff {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) {S T : Finset α} (hTS : T ⊆ S) (j : Fin h) :
    j ∈ parSum f (S \ T) ↔ (j ∈ parSum f S ↔ j ∉ parSum f T) := by
  have hdisj : Disjoint (S \ T) T := Finset.sdiff_disjoint
  have hun : (S \ T) ∪ T = S := Finset.sdiff_union_of_subset hTS
  have h := parSum_union_disjoint f hdisj j
  rw [hun] at h
  tauto

private lemma parSum_sdiff_of_eq_empty {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) {S T : Finset α} (hTS : T ⊆ S) (hS : parSum f S = ∅) :
    parSum f (S \ T) = parSum f T := by
  ext j
  rw [parSum_sdiff f hTS, hS]
  simp

private lemma parSum_eq_iff_symmDiff {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S T : Finset α) :
    parSum f S = parSum f T ↔ parSum f (symmDiff S T) = ∅ := by
  have hS : S = (S \ T) ∪ (S ∩ T) := (Finset.sdiff_union_inter S T).symm
  have hT : T = (T \ S) ∪ (S ∩ T) := by
    rw [Finset.inter_comm]
    exact (Finset.sdiff_union_inter T S).symm
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
  have hd2 : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter T S
  have hd3 : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hsym : symmDiff S T = (S \ T) ∪ (T \ S) := by
    ext x
    simp [Finset.mem_symmDiff]
  rw [Finset.ext_iff, parSum_eq_empty_iff]
  constructor
  · intro heq j
    have h1 := parSum_union_disjoint f hd1 j
    rw [← hS] at h1
    have h2 := parSum_union_disjoint f hd2 j
    rw [← hT] at h2
    have h3 := parSum_union_disjoint f hd3 j
    rw [← hsym] at h3
    have hj := heq j
    have h4 : j ∉ parSum f (symmDiff S T) := by tauto
    rw [mem_parSum] at h4
    omega
  · intro h0 j
    have h1 := parSum_union_disjoint f hd1 j
    rw [← hS] at h1
    have h2 := parSum_union_disjoint f hd2 j
    rw [← hT] at h2
    have h3 := parSum_union_disjoint f hd3 j
    rw [← hsym] at h3
    have h4 : j ∉ parSum f (symmDiff S T) := by
      rw [mem_parSum]
      have := h0 j
      omega
    tauto

private lemma parSum_congr_bij {α β : Type*} [DecidableEq α] [DecidableEq β] {h : Nat}
    (f : α → Finset (Fin h)) (g : β → Finset (Fin h))
    (S : Finset α) (T : Finset β) (i : ∀ a ∈ S, β)
    (hi : ∀ a ha, i a ha ∈ T)
    (i_inj : ∀ a1 ha1 a2 ha2, i a1 ha1 = i a2 ha2 → a1 = a2)
    (i_surj : ∀ b ∈ T, ∃ a, ∃ ha : a ∈ S, i a ha = b)
    (hf : ∀ a ha, f a = g (i a ha)) :
    parSum f S = parSum g T := by
  ext j
  rw [mem_parSum, mem_parSum]
  have hcard : (S.filter (fun x => j ∈ f x)).card = (T.filter (fun y => j ∈ g y)).card := by
    refine Finset.card_bij (fun a ha => i a (Finset.mem_filter.mp ha).1) ?_ ?_ ?_
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haS, hj⟩
      rw [Finset.mem_filter]
      exact ⟨hi a haS, by rwa [← hf a haS]⟩
    · intro a1 ha1 a2 ha2 heq
      exact i_inj a1 (Finset.mem_filter.mp ha1).1 a2 (Finset.mem_filter.mp ha2).1 heq
    · intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbT, hj⟩
      rcases i_surj b hbT with ⟨a, haS, rfl⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨haS, ?_⟩, rfl⟩
      rwa [hf a haS]
  rw [hcard]

private lemma sum_mod_two_eq_filter_odd_card {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → Nat) :
    (∑ x ∈ S, w x) % 2 = (S.filter (fun x => w x % 2 = 1)).card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    have ha' : a ∉ s.filter (fun x => w x % 2 = 1) := fun h => ha (Finset.mem_filter.mp h).1
    by_cases hodd : w a % 2 = 1
    · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem ha']
      omega
    · simp only [hodd, ↓reduceIte]
      omega

private lemma parSum_eq_odd_fibers {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S : Finset α) :
    parSum f S = parSum id ((S.image f).filter (fun a => (S.filter (fun x => f x = a)).card % 2 = 1)) := by
  ext j
  rw [mem_parSum, mem_parSum]
  have hpart : S.filter (fun x => j ∈ f x) =
      ((S.image f).filter (fun a => j ∈ a)).biUnion (fun a => S.filter (fun x => f x = a)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hxS, hj⟩
      exact ⟨f x, ⟨⟨x, hxS, rfl⟩, hj⟩, hxS, rfl⟩
    · rintro ⟨a, ⟨_, hja⟩, hxS, rfl⟩
      exact ⟨hxS, hja⟩
  have hdisj : Set.PairwiseDisjoint (↑((S.image f).filter (fun a => j ∈ a)))
      (fun a => S.filter (fun x => f x = a)) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hab ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  rw [hpart, Finset.card_biUnion hdisj, sum_mod_two_eq_filter_odd_card]
  have hfilt : ((S.image f).filter (fun a => j ∈ a)).filter (fun a => (S.filter (fun x => f x = a)).card % 2 = 1) =
      ((S.image f).filter (fun a => (S.filter (fun x => f x = a)).card % 2 = 1)).filter (fun a => j ∈ id a) := by
    ext a
    simp only [Finset.mem_filter, id_eq]
    tauto
  rw [hfilt]

private lemma card_mod_two_eq_odd_fibers {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (S : Finset α) :
    S.card % 2 = ((S.image f).filter (fun a => (S.filter (fun x => f x = a)).card % 2 = 1)).card % 2 := by
  have hpart : S = (S.image f).biUnion (fun a => S.filter (fun x => f x = a)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩
    · rintro ⟨a, _, hx, _⟩
      exact hx
  have hdisj : Set.PairwiseDisjoint (↑(S.image f)) (fun a => S.filter (fun x => f x = a)) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hab ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  conv_lhs => rw [hpart, Finset.card_biUnion hdisj]
  exact sum_mod_two_eq_filter_odd_card (S.image f) (fun a => (S.filter (fun x => f x = a)).card)

private lemma filter_xor_card_mod_two {α : Type*} [DecidableEq α]
    (U : Finset α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] :
    ((U.filter p).card + (U.filter q).card) % 2 =
      (U.filter (fun x => ¬ (p x ↔ q x))).card % 2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
    have ha1 : a ∉ s.filter p := fun h => ha (Finset.mem_filter.mp h).1
    have ha2 : a ∉ s.filter q := fun h => ha (Finset.mem_filter.mp h).1
    have ha3 : a ∉ s.filter (fun x => ¬ (p x ↔ q x)) := fun h => ha (Finset.mem_filter.mp h).1
    by_cases hp : p a <;> by_cases hq : q a <;>
      simp [hp, hq, ha1, ha2, ha3] <;> omega

private lemma cycle_no_fixed {n : Nat} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (x : Fin n) : σ x ≠ x := by
  intro hfix
  have hiter : ∀ j : Nat, (σ^[j]) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hfix]
  have hy : ∃ y : Fin n, y ≠ x := by
    by_cases h0 : x = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  rcases hy with ⟨y, hyx⟩
  rcases hσ x y with ⟨j, hj⟩
  rw [hiter j] at hj
  exact hyx hj.symm

private lemma good_iff_one_or_sigma {n : Nat} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) (π : Equiv.Perm (Fin n)) :
    (∀ i, π i = i ∨ π i = σ i) ↔ π = 1 ∨ π = σ := by
  constructor
  · intro hgood
    by_cases h1 : π = 1
    · exact Or.inl h1
    · right
      have hex : ∃ x : Fin n, π x ≠ x := by
        by_contra hall
        push Not at hall
        exact h1 (Equiv.ext (fun x => hall x))
      rcases hex with ⟨x, hpx⟩
      have hx : π x = σ x := (hgood x).resolve_left hpx
      have hiter : ∀ j : Nat, π ((σ^[j]) x) = σ ((σ^[j]) x) := by
        intro j
        induction j with
        | zero => exact hx
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          set y := (σ^[j]) x
          rcases hgood (σ y) with heq | heq
          · exfalso
            have hiny : σ y = y := π.injective (heq.trans ih.symm)
            exact cycle_no_fixed hn σ hσ y hiny
          · exact heq
      refine Equiv.ext (fun z => ?_)
      rcases hσ x z with ⟨j, rfl⟩
      exact hiter j
  · rintro (rfl | rfl)
    · intro i; left; rfl
    · intro i; right; rfl

private lemma image_sigma_ne_self {n : Nat} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (U : Finset (Fin n)) (hpos : 0 < U.card) (hlt : U.card < n) :
    U ≠ U.image (fun i => σ i) := by
  intro heq
  rcases Finset.card_pos.mp hpos with ⟨x, hxU⟩
  have hiter : ∀ j : Nat, (σ^[j]) x ∈ U := by
    intro j
    induction j with
    | zero => exact hxU
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [heq]
      exact Finset.mem_image_of_mem _ ih
  have huniv : U = Finset.univ := by
    ext y
    simp only [Finset.mem_univ, iff_true]
    rcases hσ x y with ⟨j, rfl⟩
    exact hiter j
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt
  omega

private lemma parity_eq_iff_parSum_empty {n h : Nat} (σ : Equiv.Perm (Fin n))
    (P : Fin h → Finset (Fin n)) (U : Finset (Fin n)) :
    (∀ j : Fin h, (U ∩ P j).card % 2 = ((U.image (fun i => σ i)) ∩ P j).card % 2) ↔
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U = ∅ := by
  rw [parSum_eq_empty_iff]
  refine forall_congr' (fun j => ?_)
  have h1 : (U ∩ P j).card = (U.filter (fun x => x ∈ P j)).card := rfl
  have h2 : ((U.image (fun i => σ i)) ∩ P j).card = (U.filter (fun x => σ x ∈ P j)).card := by
    have himg : (U.image (fun i => σ i)) ∩ P j = (U.filter (fun x => σ x ∈ P j)).image (fun i => σ i) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, hy⟩
    rw [himg, Finset.card_image_of_injective _ σ.injective]
  have h3 : (U.filter (fun x => j ∈ Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j)))).card =
      (U.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).card := by
    congr 1
    ext x
    simp
  rw [h1, h2, h3, ← filter_xor_card_mod_two U (fun x => x ∈ P j) (fun x => σ x ∈ P j)]
  omega

private lemma works_iff_no_parSum_empty {n h : Nat} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (P : Fin h → Finset (Fin n)) {s : Nat} (hspos : 0 < s) (hslt : s < n) :
    (∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = s →
      (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
      (∀ j, (U.image (fun i => π i) ∩ P j).card % 2 = (U.image (fun i => ρ i) ∩ P j).card % 2) →
      U.image (fun i => π i) = U.image (fun i => ρ i)) ↔
    (∀ U : Finset (Fin n), U.card = s →
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅) := by
  constructor
  · intro hworks U hUcard hzero
    have hpar := (parity_eq_iff_parSum_empty σ P U).mpr hzero
    have heq := hworks U 1 σ hUcard (by intro i; left; rfl) (by intro i; right; rfl) (by
      intro j
      simpa using hpar j)
    have himg1 : U.image (fun i => (1 : Equiv.Perm (Fin n)) i) = U := by simp
    rw [himg1] at heq
    exact image_sigma_ne_self σ hσ U (by omega) (by omega) heq
  · intro hno U π ρ hUcard hπ hρ hpar
    rcases (good_iff_one_or_sigma hn σ hσ π).mp hπ with hπ1 | hπ2 <;>
    rcases (good_iff_one_or_sigma hn σ hσ ρ).mp hρ with hρ1 | hρ2
    · rw [hπ1, hρ1]
    · exfalso
      rw [hπ1, hρ2] at hpar
      apply hno U hUcard
      rw [← parity_eq_iff_parSum_empty σ P U]
      intro j
      simpa using hpar j
    · exfalso
      rw [hπ2, hρ1] at hpar
      apply hno U hUcard
      rw [← parity_eq_iff_parSum_empty σ P U]
      intro j
      simpa using (hpar j).symm
    · rw [hπ2, hρ2]

private lemma parSum_step_univ {n h : Nat} (σ : Equiv.Perm (Fin n))
    (P : Fin h → Finset (Fin n)) :
    parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) Finset.univ = ∅ := by
  rw [← parity_eq_iff_parSum_empty σ P Finset.univ]
  intro j
  have himg : (Finset.univ : Finset (Fin n)).image (fun i => σ i) = Finset.univ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm y, by simp⟩
  rw [himg]

private lemma cycle_equiv {n : Nat} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ e : Fin n ≃ Fin n,
      ∀ m : Fin n, σ (e m) = if hlt : m.val + 1 < n then e ⟨m.val + 1, hlt⟩ else e ⟨0, hn⟩ := by
  let x0 : Fin n := ⟨0, hn⟩
  let g : Fin n → Fin n := fun m => (σ^[m.val]) x0
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hlt : a.val < b.val ∨ b.val < a.val := by
      have : a.val ≠ b.val := fun h => hne (Fin.ext h)
      omega
    have hperiod : ∀ u v : Fin n, u.val < v.val → g u = g v → False := by
      intro u v huv heq
      set d := v.val - u.val
      have hdpos : 0 < d := by omega
      have hdlt : d < n := by omega
      have hdv : u.val + d = v.val := by omega
      have hfix : (σ^[d]) x0 = x0 := by
        have h1 : (σ^[u.val]) ((σ^[d]) x0) = (σ^[u.val]) x0 := by
          rw [← Function.iterate_add_apply, hdv]
          exact heq.symm
        exact (σ.injective.iterate u.val) h1
      have hmul : ∀ q : Nat, (σ^[d * q]) x0 = x0 := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, Function.iterate_add_apply, hfix, ih]
      have hmod : ∀ j : Nat, (σ^[j]) x0 = (σ^[j % d]) x0 := by
        intro j
        have hdm : j = j % d + d * (j / d) := (Nat.mod_add_div j d).symm
        conv_lhs => rw [hdm, Function.iterate_add_apply, hmul (j / d)]
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range d).image (fun r => (σ^[r]) x0) := by
        intro y _
        rcases hσ x0 y with ⟨j, rfl⟩
        rw [hmod j]
        exact Finset.mem_image.mpr ⟨j % d, Finset.mem_range.mpr (Nat.mod_lt j hdpos), rfl⟩
      have hcard := Finset.card_le_card hsub
      have himg : ((Finset.range d).image (fun r => (σ^[r]) x0)).card ≤ d := by
        calc ((Finset.range d).image (fun r => (σ^[r]) x0)).card
            ≤ (Finset.range d).card := Finset.card_image_le
          _ = d := Finset.card_range d
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hlt with h1 | h1
    · exact hperiod a b h1 hab
    · exact hperiod b a h1 hab.symm
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective g hg_bij
  have hsn : (σ^[n]) x0 = x0 := by
    have hsurj := hg_bij.2 ((σ^[n]) x0)
    rcases hsurj with ⟨m, hm⟩
    by_cases hm0 : m.val = 0
    · have : m = ⟨0, hn⟩ := Fin.ext hm0
      rw [this] at hm
      exact hm.symm
    · exfalso
      have h1 : σ ((σ^[m.val - 1]) x0) = σ ((σ^[n - 1]) x0) := by
        have hm1 : (m.val - 1).succ = m.val := by omega
        have hn1 : (n - 1).succ = n := by omega
        rw [← Function.iterate_succ_apply' σ (m.val - 1) x0, hm1,
          ← Function.iterate_succ_apply' σ (n - 1) x0, hn1]
        exact hm
      have h2 := σ.injective h1
      have h3 : g ⟨m.val - 1, by omega⟩ = g ⟨n - 1, by omega⟩ := h2
      have h4 := hg_inj h3
      have h5 := congrArg Fin.val h4
      dsimp at h5
      omega
  refine ⟨e, fun m => ?_⟩
  change σ ((σ^[m.val]) x0) = _
  rw [← Function.iterate_succ_apply' σ m.val x0]
  split_ifs with hlt
  · rfl
  · have hmn : m.val.succ = n := by omega
    rw [hmn, hsn]
    rfl

private lemma realize_step {n h : Nat} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y)
    (f : Fin n → Finset (Fin h)) (hf0 : parSum f Finset.univ = ∅) :
    ∃ P : Fin h → Finset (Fin n),
      ∀ x : Fin n, Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j)) = f x := by
  rcases cycle_equiv hn σ hσ with ⟨e, he⟩
  let pref : Fin n → Fin h → Nat := fun m j =>
    ((Finset.range m.val).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩))).card
  let P : Fin h → Finset (Fin n) := fun j =>
    Finset.univ.filter (fun x => pref (e.symm x) j % 2 = 1)
  refine ⟨P, fun x => ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
  set m : Fin n := e.symm x
  have hxm : e m = x := e.apply_symm_apply x
  have hsm : σ x = if hlt : m.val + 1 < n then e ⟨m.val + 1, hlt⟩ else e ⟨0, hn⟩ := by
    rw [← hxm]
    exact he m
  have hcond : (∃ hr : m.val < n, j ∈ f (e ⟨m.val, hr⟩)) ↔ j ∈ f x := by
    constructor
    · rintro ⟨hr, hj⟩
      have : (⟨m.val, hr⟩ : Fin n) = m := Fin.ext rfl
      rwa [this, hxm] at hj
    · intro hj
      refine ⟨m.isLt, ?_⟩
      have : (⟨m.val, m.isLt⟩ : Fin n) = m := Fin.ext rfl
      rwa [this, hxm]
  by_cases hlt : m.val + 1 < n
  · simp only [hlt, ↓reduceDIte] at hsm
    have hesm : e.symm (σ x) = ⟨m.val + 1, hlt⟩ := by
      rw [hsm, e.symm_apply_apply]
    change ¬ (pref m j % 2 = 1 ↔ pref (e.symm (σ x)) j % 2 = 1) ↔ j ∈ f x
    rw [hesm]
    have hstep : pref ⟨m.val + 1, hlt⟩ j =
        pref m j + (if j ∈ f x then 1 else 0) := by
      simp only [pref, Finset.range_add_one, Finset.filter_insert]
      have hnotmem : m.val ∉ (Finset.range m.val).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩)) := by
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      by_cases hj : j ∈ f x
      · have hc : ∃ hr : m.val < n, j ∈ f (e ⟨m.val, hr⟩) := hcond.mpr hj
        simp only [hc, hj, ↓reduceIte, Finset.card_insert_of_notMem hnotmem]
      · have hc : ¬ ∃ hr : m.val < n, j ∈ f (e ⟨m.val, hr⟩) := fun h => hj (hcond.mp h)
        simp only [hc, hj, ↓reduceIte, Nat.add_zero]
    rw [hstep]
    by_cases hj : j ∈ f x
    · simp [hj]; omega
    · simp [hj]
  · simp only [hlt, ↓reduceDIte] at hsm
    have hesm : e.symm (σ x) = ⟨0, hn⟩ := by
      rw [hsm, e.symm_apply_apply]
    change ¬ (pref m j % 2 = 1 ↔ pref (e.symm (σ x)) j % 2 = 1) ↔ j ∈ f x
    rw [hesm]
    have hp0 : pref ⟨0, hn⟩ j = 0 := by simp [pref]
    rw [hp0]
    have hmn : m.val + 1 = n := by omega
    have htot : ((Finset.range n).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩))).card % 2 = 0 := by
      have h0 := (parSum_eq_empty_iff f Finset.univ).mp hf0 j
      have hbij : ((Finset.range n).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩))).card =
          (Finset.univ.filter (fun y : Fin n => j ∈ f y)).card := by
        refine Finset.card_bij (fun r hr => e ⟨r, Finset.mem_range.mp (Finset.mem_filter.mp hr).1⟩) ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨_, ⟨hrlt, hj⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        · intro r1 hr1 r2 hr2 heq
          have hfin := e.injective heq
          exact congrArg Fin.val hfin
        · intro y hy
          rcases Finset.mem_filter.mp hy with ⟨_, hj⟩
          refine ⟨(e.symm y).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (e.symm y).isLt, ?_⟩, ?_⟩
          · exact ⟨(e.symm y).isLt, by simpa using hj⟩
          · simp
      rw [hbij]
      exact h0
    have hrange : Finset.range n = insert m.val (Finset.range m.val) := by
      rw [← Finset.range_add_one, hmn]
    have hsplit : ((Finset.range n).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩))).card =
        pref m j + (if j ∈ f x then 1 else 0) := by
      rw [hrange, Finset.filter_insert]
      have hnotmem : m.val ∉ (Finset.range m.val).filter (fun r => ∃ hr : r < n, j ∈ f (e ⟨r, hr⟩)) := by
        intro hmem
        have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        omega
      by_cases hj : j ∈ f x
      · have hc : ∃ hr : m.val < n, j ∈ f (e ⟨m.val, hr⟩) := hcond.mpr hj
        simp only [hc, hj, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, pref]
      · have hc : ¬ ∃ hr : m.val < n, j ∈ f (e ⟨m.val, hr⟩) := fun h => hj (hcond.mp h)
        simp only [hc, hj, ↓reduceIte, Nat.add_zero, pref]
    rw [hsplit] at htot
    by_cases hj : j ∈ f x <;> simp [hj] at htot ⊢ <;> omega

private lemma exists_even_zero_subset {α : Type*} [DecidableEq α] {h : Nat}
    (f : α → Finset (Fin h)) (m : Nat) :
    ∀ V : Finset α,
      2 * m + ((V.image f).filter (fun a => (V.filter (fun x => f x = a)).card % 2 = 1)).card ≤ V.card →
      ∃ W ⊆ V, W.card = 2 * m ∧ parSum f W = ∅ := by
  induction m with
  | zero =>
    intro V _
    exact ⟨∅, Finset.empty_subset V, by simp, parSum_empty f⟩
  | succ m ih =>
    intro V hle
    have hgt : ((V.image f).filter (fun a => (V.filter (fun x => f x = a)).card % 2 = 1)).card < V.card := by
      omega
    have hex_fiber : ∃ a ∈ V.image f, 1 < (V.filter (fun x => f x = a)).card := by
      by_contra hall
      push Not at hall
      have hpart : V = (V.image f).biUnion (fun a => V.filter (fun x => f x = a)) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · intro hx
          exact ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩
        · rintro ⟨a, _, hx, _⟩
          exact hx
      have hdisj : Set.PairwiseDisjoint (↑(V.image f)) (fun a => V.filter (fun x => f x = a)) := by
        intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hab ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
      have hall1 : ∀ a ∈ V.image f, (V.filter (fun x => f x = a)).card = 1 := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨x, hxV, rfl⟩
        have hpos : 0 < (V.filter (fun y => f y = f x)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxV, rfl⟩⟩
        have hle1 := hall (f x) ha
        omega
      have hVcard : V.card = (V.image f).card := by
        conv_lhs => rw [hpart, Finset.card_biUnion hdisj]
        calc ∑ a ∈ V.image f, (V.filter (fun x => f x = a)).card
            = ∑ _a ∈ V.image f, 1 := Finset.sum_congr rfl (fun a ha => hall1 a ha)
          _ = (V.image f).card := by simp
      have hodd_eq : (V.image f).filter (fun a => (V.filter (fun x => f x = a)).card % 2 = 1) = V.image f := by
        ext a
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro ha
        rw [hall1 a ha]
      rw [hodd_eq, ← hVcard] at hgt
      omega
    rcases hex_fiber with ⟨a, _, hfa⟩
    rcases Finset.one_lt_card.mp hfa with ⟨x, hxF, y, hyF, hxy⟩
    rcases Finset.mem_filter.mp hxF with ⟨hxV, hfx⟩
    rcases Finset.mem_filter.mp hyF with ⟨hyV, hfy⟩
    let V' := (V.erase x).erase y
    have hyVx : y ∈ V.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxy, hyV⟩
    have hV'card : V'.card + 2 = V.card := by
      have h1 : V'.card + 1 = (V.erase x).card := Finset.card_erase_add_one hyVx
      have h2 : (V.erase x).card + 1 = V.card := Finset.card_erase_add_one hxV
      omega
    have hodd_eq : ((V'.image f).filter (fun b => (V'.filter (fun z => f z = b)).card % 2 = 1)) =
        ((V.image f).filter (fun b => (V.filter (fun z => f z = b)).card % 2 = 1)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_image]
      by_cases hba : b = a
      · subst hba
        have hfilt : V'.filter (fun z => f z = b) = ((V.filter (fun z => f z = b)).erase x).erase y := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, V']
          tauto
        have hcard_b : (V'.filter (fun z => f z = b)).card + 2 = (V.filter (fun z => f z = b)).card := by
          rw [hfilt]
          have h1 : (((V.filter (fun z => f z = b)).erase x).erase y).card + 1 =
              ((V.filter (fun z => f z = b)).erase x).card :=
            Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hxy, hyF⟩)
          have h2 : ((V.filter (fun z => f z = b)).erase x).card + 1 =
              (V.filter (fun z => f z = b)).card := Finset.card_erase_add_one hxF
          omega
        constructor
        · rintro ⟨_, hodd⟩
          exact ⟨⟨x, hxV, hfx⟩, by omega⟩
        · rintro ⟨_, hodd⟩
          have hpos : 0 < (V'.filter (fun z => f z = b)).card := by omega
          rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
          rcases Finset.mem_filter.mp hz with ⟨hzV', hfz⟩
          exact ⟨⟨z, hzV', hfz⟩, by omega⟩
      · have hfilt : V'.filter (fun z => f z = b) = V.filter (fun z => f z = b) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, V']
          constructor
          · rintro ⟨⟨_, _, hz⟩, hfz⟩; exact ⟨hz, hfz⟩
          · rintro ⟨hz, hfz⟩
            refine ⟨⟨?_, ?_, hz⟩, hfz⟩
            · intro hzy; subst hzy; exact hba (hfz.symm.trans hfy)
            · intro hzx; subst hzx; exact hba (hfz.symm.trans hfx)
        rw [hfilt]
        constructor
        · rintro ⟨⟨z, hzV', hfz⟩, hodd⟩
          have hzV : z ∈ V := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzV')
          exact ⟨⟨z, hzV, hfz⟩, hodd⟩
        · rintro ⟨⟨z, hzV, hfz⟩, hodd⟩
          have hzV' : z ∈ V' := by
            simp only [V', Finset.mem_erase]
            refine ⟨?_, ?_, hzV⟩
            · intro hzy; subst hzy; exact hba (hfz.symm.trans hfy)
            · intro hzx; subst hzx; exact hba (hfz.symm.trans hfx)
          exact ⟨⟨z, hzV', hfz⟩, hodd⟩
    have hle' : 2 * m + ((V'.image f).filter (fun b => (V'.filter (fun z => f z = b)).card % 2 = 1)).card ≤ V'.card := by
      rw [hodd_eq]
      omega
    rcases ih V' hle' with ⟨W', hW'sub, hW'card, hW'0⟩
    have hxW' : x ∉ W' := fun hx' => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hW'sub hx'))).1 rfl
    have hyW' : y ∉ W' := fun hy' => (Finset.mem_erase.mp (hW'sub hy')).1 rfl
    refine ⟨insert x (insert y W'), ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hxV
      · exact hyV
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hW'sub hz))
    · rw [Finset.card_insert_of_notMem (by simp [hxy, hxW']), Finset.card_insert_of_notMem hyW', hW'card]
      omega
    · rw [parSum_insert_pair f hxW' hyW' hxy (hfx.trans hfy.symm), hW'0]

private lemma circuit_card_le {h : Nat} {C : Finset (Finset (Fin h))}
    (hne : C.Nonempty) (hcirc : ∀ D ⊆ C, parSum id D = ∅ → D = ∅ ∨ D = C) :
    C.card ≤ h + 1 := by
  rcases hne with ⟨c0, hc0⟩
  let C' := C.erase c0
  have hinj : Set.InjOn (fun D : Finset (Finset (Fin h)) => parSum id D) (↑C'.powerset) := by
    intro D1 hD1 D2 hD2 heq
    have h1 : D1 ⊆ C' := Finset.mem_powerset.mp hD1
    have h2 : D2 ⊆ C' := Finset.mem_powerset.mp hD2
    have hsym_sub : symmDiff D1 D2 ⊆ C' := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · exact h1 hx1
      · exact h2 hx2
    have hsym0 : parSum id (symmDiff D1 D2) = ∅ := (parSum_eq_iff_symmDiff id D1 D2).mp heq
    have hsym_subC : symmDiff D1 D2 ⊆ C := hsym_sub.trans (Finset.erase_subset c0 C)
    rcases hcirc (symmDiff D1 D2) hsym_subC hsym0 with hemp | hfull
    · exact Finset.symmDiff_eq_empty.mp hemp
    · exfalso
      have hc0_in : c0 ∈ symmDiff D1 D2 := hfull ▸ hc0
      exact (Finset.mem_erase.mp (hsym_sub hc0_in)).1 rfl
  have hcard_le : C'.powerset.card ≤ (Finset.univ : Finset (Finset (Fin h))).card := by
    have himg_sub : C'.powerset.image (fun D => parSum id D) ⊆ Finset.univ := Finset.subset_univ _
    calc C'.powerset.card
        = (C'.powerset.image (fun D => parSum id D)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Finset (Fin h))).card := Finset.card_le_card himg_sub
  rw [Finset.card_powerset, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hcard_le
  have hle : C'.card ≤ h := by
    by_contra hgt
    push Not at hgt
    have : 2 ^ h < 2 ^ C'.card := Nat.pow_lt_pow_right (by omega) hgt
    omega
  have hC' : C'.card + 1 = C.card := Finset.card_erase_add_one hc0
  omega

private lemma circuit_surj_even {h : Nat} {C : Finset (Finset (Fin h))}
    (hcard : C.card = h + 1) (hodd : C.card % 2 = 1) (hC0 : parSum id C = ∅)
    (hcirc : ∀ D ⊆ C, parSum id D = ∅ → D = ∅ ∨ D = C) (w : Finset (Fin h)) :
    ∃ F ⊆ C, F.card % 2 = 0 ∧ parSum id F = w := by
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨c0, hc0⟩
  let C' := C.erase c0
  have hC'add : C'.card + 1 = C.card := Finset.card_erase_add_one hc0
  have hC'card : C'.card = h := by omega
  have hinj : Set.InjOn (fun D : Finset (Finset (Fin h)) => parSum id D) (↑C'.powerset) := by
    intro D1 hD1 D2 hD2 heq
    have h1 : D1 ⊆ C' := Finset.mem_powerset.mp hD1
    have h2 : D2 ⊆ C' := Finset.mem_powerset.mp hD2
    have hsym_sub : symmDiff D1 D2 ⊆ C' := by
      intro x hx
      rw [Finset.mem_symmDiff] at hx
      rcases hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · exact h1 hx1
      · exact h2 hx2
    have hsym0 : parSum id (symmDiff D1 D2) = ∅ := (parSum_eq_iff_symmDiff id D1 D2).mp heq
    rcases hcirc (symmDiff D1 D2) (hsym_sub.trans (Finset.erase_subset c0 C)) hsym0 with hemp | hfull
    · exact Finset.symmDiff_eq_empty.mp hemp
    · exfalso
      exact (Finset.mem_erase.mp (hsym_sub (hfull ▸ hc0))).1 rfl
  have himg_eq : C'.powerset.image (fun D => parSum id D) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset, hC'card,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hw_mem : w ∈ C'.powerset.image (fun D => parSum id D) := by
    rw [himg_eq]
    exact Finset.mem_univ w
  rcases Finset.mem_image.mp hw_mem with ⟨E, hEpow, hEw⟩
  have hEC : E ⊆ C := (Finset.mem_powerset.mp hEpow).trans (Finset.erase_subset c0 C)
  by_cases hEeven : E.card % 2 = 0
  · exact ⟨E, hEC, hEeven, hEw⟩
  · refine ⟨C \ E, Finset.sdiff_subset, ?_, ?_⟩
    · have hadd : (C \ E).card + E.card = C.card := Finset.card_sdiff_add_card_eq_card hEC
      omega
    · rw [parSum_sdiff_of_eq_empty id hEC hC0, hEw]

private lemma exists_min_odd_zero {h : Nat} {B : Finset (Finset (Fin h))}
    (hex : ∃ D ⊆ B, D.card % 2 = 1 ∧ parSum id D = ∅) :
    ∃ C ⊆ B, C.card % 2 = 1 ∧ parSum id C = ∅ ∧
      (∀ D ⊆ C, parSum id D = ∅ → D = ∅ ∨ D = C) := by
  let S := B.powerset.filter (fun D => D.card % 2 = 1 ∧ parSum id D = ∅)
  have hSne : S.Nonempty := by
    rcases hex with ⟨D, hDB, hodd, h0⟩
    exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hDB, hodd, h0⟩⟩
  rcases Finset.exists_min_image S Finset.card hSne with ⟨C, hCS, hCmin⟩
  rcases Finset.mem_filter.mp hCS with ⟨hCB, hCodd, hC0⟩
  have hCB' : C ⊆ B := Finset.mem_powerset.mp hCB
  refine ⟨C, hCB', hCodd, hC0, fun D hDC hD0 => ?_⟩
  by_contra hne
  push Not at hne
  rcases hne with ⟨hDne, hDneC⟩
  have hDpos : 0 < D.card := Finset.card_pos.mpr hDne
  have hDlt : D.card < C.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hDC, hDneC⟩)
  by_cases hDodd : D.card % 2 = 1
  · have hDS : D ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hDC.trans hCB'), hDodd, hD0⟩
    have := hCmin D hDS
    omega
  · have hadd : (C \ D).card + D.card = C.card := Finset.card_sdiff_add_card_eq_card hDC
    have hCDodd : (C \ D).card % 2 = 1 := by omega
    have hCD0 : parSum id (C \ D) = ∅ := by
      rw [parSum_sdiff_of_eq_empty id hDC hC0, hD0]
    have hCDS : C \ D ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hCB'), hCDodd, hCD0⟩
    have hle := hCmin (C \ D) hCDS
    omega

private lemma exists_subset_of_labels {n h : Nat} (f : Fin n → Finset (Fin h))
    {D : Finset (Finset (Fin h))} (hD : D ⊆ Finset.univ.image f) :
    ∃ U : Finset (Fin n), U.card = D.card ∧ parSum f U = parSum id D := by
  have hchoose : ∀ a ∈ D, ∃ x : Fin n, f x = a := by
    intro a ha
    rcases Finset.mem_image.mp (hD ha) with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩
  choose g hg using fun (a : {a // a ∈ D}) => hchoose a.1 a.2
  let U : Finset (Fin n) := D.attach.image g
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have := congrArg f hab
    rwa [hg a, hg b] at this
  refine ⟨U, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]
  · refine parSum_congr_bij f id U D (fun x _ => f x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rw [hg a]
      exact a.2
    · intro x1 hx1 x2 hx2 heq
      rcases Finset.mem_image.mp hx1 with ⟨a1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨a2, _, rfl⟩
      rw [hg a1, hg a2] at heq
      have : a1 = a2 := Subtype.ext heq
      rw [this]
    · intro a ha
      refine ⟨g ⟨a, ha⟩, Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, hg ⟨a, ha⟩⟩

private lemma part1_core {n k h : Nat} (hk_odd : k % 2 = 1) (hk_lt : k < n)
    (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (hle : k + (Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j)))).card ≤ n + 1)
    (hwk : ∀ U : Finset (Fin n), U.card = k →
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅) :
    ∀ s ≤ k, s % 2 = 1 → ∀ U : Finset (Fin n), U.card = s →
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅ := by
  let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
  intro s hsle hsodd U hUcard hU0
  let V := Finset.univ \ U
  have hVadd : V.card + U.card = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  rw [Finset.card_univ, Fintype.card_fin, hUcard] at hVadd
  have hVcard : V.card = n - s := by omega
  let oddF := (V.image f).filter (fun a => (V.filter (fun x => f x = a)).card % 2 = 1)
  have hodd_le_B : oddF.card ≤ (Finset.univ.image f).card := by
    refine Finset.card_le_card ?_
    exact (Finset.filter_subset _ _).trans (Finset.image_subset_image (Finset.subset_univ V))
  have hle' : k + (Finset.univ.image f).card ≤ n + 1 := hle
  have hodd_par : oddF.card % 2 = V.card % 2 := (card_mod_two_eq_odd_fibers f V).symm
  have hodd_le : oddF.card ≤ n - k := by omega
  set m := (k - s) / 2
  have h2m : 2 * m = k - s := by omega
  have hcond : 2 * m + oddF.card ≤ V.card := by omega
  rcases exists_even_zero_subset f m V hcond with ⟨W, hWV, hWcard, hW0⟩
  have hdisj : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    exact (Finset.mem_sdiff.mp (hWV hxW)).2 hxU
  have hUWcard : (U ∪ W).card = k := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard, hWcard]
    omega
  have hUW0 : parSum f (U ∪ W) = ∅ := by
    ext j
    rw [parSum_union_disjoint f hdisj j, hU0, hW0]
    simp
  exact hwk (U ∪ W) hUWcard hUW0

private lemma part2_backward {n k h : Nat} (P : Fin h → Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hBcard : (Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j)))).card = k + 2)
    (hcirc : ∀ D ⊆ Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))),
      parSum id D = ∅ → D = ∅ ∨ D = Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j)))) :
    ∀ s ≤ k, s % 2 = 1 → ∀ U : Finset (Fin n), U.card = s →
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅ := by
  let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
  intro s hsle hsodd U hUcard hU0
  let D := (U.image f).filter (fun a => (U.filter (fun x => f x = a)).card % 2 = 1)
  have hDB : D ⊆ Finset.univ.image f :=
    (Finset.filter_subset _ _).trans (Finset.image_subset_image (Finset.subset_univ U))
  have hD0 : parSum id D = ∅ := by
    rw [← parSum_eq_odd_fibers f U, hU0]
  have hDpar : D.card % 2 = 1 := by
    rw [← card_mod_two_eq_odd_fibers f U, hUcard]
    exact hsodd
  have hDle : D.card ≤ s := by
    calc D.card ≤ (U.image f).card := Finset.card_filter_le _ _
      _ ≤ U.card := Finset.card_image_le
      _ = s := hUcard
  rcases hcirc D hDB hD0 with hemp | hfull
  · rw [hemp] at hDpar
    simp at hDpar
  · rw [hfull, hBcard] at hDle
    omega

private lemma part2_forward {n k h : Nat} (hk_odd : k % 2 = 1) (hn_odd : n % 2 = 1)
    (hh : h = k + 1) (σ : Equiv.Perm (Fin n)) (P : Fin h → Finset (Fin n))
    (hall : ∀ s ≤ k, s % 2 = 1 → ∀ U : Finset (Fin n), U.card = s →
      parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅) :
    let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
    let B := Finset.univ.image f
    B.card = k + 2 ∧ parSum id B = ∅ ∧ (∀ D ⊆ B, parSum id D = ∅ → D = ∅ ∨ D = B) ∧
      ∀ a ∈ B, (Finset.univ.filter (fun x => f x = a)).card % 2 = 1 := by
  let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
  let B := Finset.univ.image f
  let Bodd := B.filter (fun a => (Finset.univ.filter (fun x => f x = a)).card % 2 = 1)
  have hBodd_sub : Bodd ⊆ B := Finset.filter_subset _ _
  have hBodd_par : Bodd.card % 2 = 1 := by
    have hcm := card_mod_two_eq_odd_fibers f (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hcm
    change n % 2 = Bodd.card % 2 at hcm
    omega
  have hBodd_0 : parSum id Bodd = ∅ := by
    change parSum id ((Finset.univ.image f).filter (fun a => (Finset.univ.filter (fun x => f x = a)).card % 2 = 1)) = ∅
    rw [← parSum_eq_odd_fibers f Finset.univ]
    exact parSum_step_univ σ P
  rcases exists_min_odd_zero ⟨Bodd, hBodd_sub, hBodd_par, hBodd_0⟩ with ⟨C, hCB, hCodd, hC0, hCcirc⟩
  have hCge : k + 2 ≤ C.card := by
    by_contra hlt
    push Not at hlt
    have hCle : C.card ≤ k := by omega
    rcases exists_subset_of_labels f hCB with ⟨U, hUcard, hUsum⟩
    rw [hC0] at hUsum
    exact hall C.card hCle hCodd U hUcard hUsum
  have hCle : C.card ≤ k + 2 := by
    have h1 := circuit_card_le (Finset.card_pos.mp (by omega)) hCcirc
    omega
  have hCcard : C.card = k + 2 := by omega
  have hBC : B = C := by
    apply Finset.Subset.antisymm _ hCB
    intro w hwB
    by_contra hwC
    have hCcard_h : C.card = h + 1 := by omega
    rcases circuit_surj_even hCcard_h hCodd hC0 hCcirc w with ⟨F, hFC, hFeven, hFw⟩
    have hFlt : F.card < k + 1 := by
      have hFle : F.card ≤ k + 2 := by
        calc F.card ≤ C.card := Finset.card_le_card hFC
          _ = k + 2 := hCcard
      by_cases hFeq : F.card = k + 1
      · exfalso
        have hadd : (C \ F).card + F.card = C.card := Finset.card_sdiff_add_card_eq_card hFC
        have hCFcard : (C \ F).card = 1 := by omega
        rcases Finset.card_eq_one.mp hCFcard with ⟨c, hc⟩
        have hcC : c ∈ C := by
          have : c ∈ C \ F := by rw [hc]; simp
          exact (Finset.mem_sdiff.mp this).1
        have hwc : w = c := by
          calc w = parSum id F := hFw.symm
            _ = parSum id (C \ F) := (parSum_sdiff_of_eq_empty id hFC hC0).symm
            _ = parSum id {c} := by rw [hc]
            _ = c := parSum_singleton id c
        rw [hwc] at hwC
        exact hwC hcC
      · omega
    let F' := insert w F
    have hwF : w ∉ F := fun hw => hwC (hFC hw)
    have hF'sub : F' ⊆ B := Finset.insert_subset hwB (hFC.trans hCB)
    have hF'card : F'.card = F.card + 1 := Finset.card_insert_of_notMem hwF
    have hF'le : F'.card ≤ k := by omega
    have hF'odd : F'.card % 2 = 1 := by omega
    have hF'0 : parSum id F' = ∅ := by
      ext j
      rw [parSum_insert id hwF, hFw]
      simp
    rcases exists_subset_of_labels f hF'sub with ⟨U, hUcard, hUsum⟩
    rw [hF'0] at hUsum
    exact hall F'.card hF'le hF'odd U hUcard hUsum
  have hBodd_eq : Bodd = B := by
    have hne : Bodd ≠ ∅ := by
      intro hemp
      rw [hemp] at hBodd_par
      simp at hBodd_par
    rcases hCcirc Bodd (hBC ▸ hBodd_sub) hBodd_0 with hemp | hfull
    · exact (hne hemp).elim
    · rw [hfull, ← hBC]
  change B.card = k + 2 ∧ parSum id B = ∅ ∧ (∀ D ⊆ B, parSum id D = ∅ → D = ∅ ∨ D = B) ∧
    ∀ a ∈ B, (Finset.univ.filter (fun x => f x = a)).card % 2 = 1
  refine ⟨hBC.symm ▸ hCcard, hBC.symm ▸ hC0, hBC.symm ▸ hCcirc, fun a haB => ?_⟩
  rw [← hBodd_eq] at haB
  exact (Finset.mem_filter.mp haB).2

private lemma part3_construct {n k h : Nat} (hk_odd : k % 2 = 1) (hk_lt : k < n) (hn_odd : n % 2 = 1)
    (hh : k + 1 ≤ h) (σ : Equiv.Perm (Fin n)) (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ P : Fin h → Finset (Fin n),
      ∀ U : Finset (Fin n), U.card = k →
        parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅ := by
  have hk1 : 1 ≤ k := by omega
  have hkn2 : k + 2 ≤ n := by omega
  let wAll : Finset (Fin h) := Finset.univ.filter (fun j : Fin h => j.val < k + 1)
  let wOf : Nat → Finset (Fin h) := fun r =>
    if hr : r < k + 1 then {⟨r, by omega⟩}
    else if r = k + 1 then wAll
    else {⟨0, by omega⟩}
  let f : Fin n → Finset (Fin h) := fun x => wOf x.val
  have hwAll_card : wAll.card = k + 1 := by
    have hbij : wAll.card = (Finset.range (k + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ heq
        exact Fin.ext heq
      · intro r hr
        have hlt : r < k + 1 := Finset.mem_range.mp hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hf0 : parSum f Finset.univ = ∅ := by
    rw [parSum_eq_empty_iff]
    intro j
    by_cases hj : j.val < k + 1
    · by_cases hj0 : j.val = 0
      · have hfilt : Finset.univ.filter (fun x : Fin n => j ∈ f x) =
            Finset.univ.filter (fun x : Fin n => x.val = 0 ∨ k + 1 ≤ x.val) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, wOf]
          split_ifs with h1 h2
          · simp only [Finset.mem_singleton, Fin.ext_iff]
            omega
          · simp only [wAll, Finset.mem_filter, Finset.mem_univ, true_and, hj, true_iff]
            omega
          · simp only [Finset.mem_singleton, Fin.ext_iff, hj0, true_iff]
            omega
        rw [hfilt]
        have hcomp : (Finset.univ.filter (fun x : Fin n => x.val = 0 ∨ k + 1 ≤ x.val)).card +
            (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val < k + 1)).card = n := by
          have hdisj : Disjoint (Finset.univ.filter (fun x : Fin n => x.val = 0 ∨ k + 1 ≤ x.val))
              (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val < k + 1)) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have h1 := (Finset.mem_filter.mp hx1).2
            have h2 := (Finset.mem_filter.mp hx2).2
            omega
          have hun : (Finset.univ.filter (fun x : Fin n => x.val = 0 ∨ k + 1 ≤ x.val)) ∪
              (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val < k + 1)) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            omega
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
        have hmid : (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val < k + 1)).card = k := by
          have hbij : (Finset.univ.filter (fun x : Fin n => 0 < x.val ∧ x.val < k + 1)).card =
              (Finset.range k).card := by
            refine Finset.card_bij (fun x _ => x.val - 1) ?_ ?_ ?_
            · intro x hx
              have := (Finset.mem_filter.mp hx).2
              exact Finset.mem_range.mpr (by omega)
            · intro x1 hx1 x2 hx2 heq
              have h1 := (Finset.mem_filter.mp hx1).2
              have h2 := (Finset.mem_filter.mp hx2).2
              exact Fin.ext (by omega)
            · intro r hr
              have hrlt : r < k := Finset.mem_range.mp hr
              refine ⟨⟨r + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change 0 < r + 1 ∧ r + 1 < k + 1; omega
              · change (r + 1) - 1 = r; omega
          rw [hbij, Finset.card_range]
        omega
      · have hfilt : Finset.univ.filter (fun x : Fin n => j ∈ f x) =
            {⟨j.val, by omega⟩, ⟨k + 1, by omega⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, f, wOf]
          split_ifs with h1 h2
          · simp only [Finset.mem_singleton, Fin.ext_iff]
            omega
          · simp only [wAll, Finset.mem_filter, Finset.mem_univ, true_and, hj, true_iff]
            omega
          · simp only [Finset.mem_singleton, Fin.ext_iff]
            omega
        rw [hfilt, Finset.card_pair]
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
    · have hfilt : Finset.univ.filter (fun x : Fin n => j ∈ f x) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, f, wOf]
        split_ifs with h1 h2
        · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
        · simp only [wAll, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hfilt]
      simp
  rcases realize_step (by omega) σ hσ f hf0 with ⟨P, hP⟩
  refine ⟨P, fun U hUcard hU0 => ?_⟩
  have hPeq : (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) = f := funext hP
  rw [hPeq] at hU0
  let B := Finset.univ.image f
  have hwOf_lt : ∀ r (hr : r < k + 1), wOf r = {⟨r, by omega⟩} := by
    intro r hr
    simp only [wOf, hr, ↓reduceDIte]
  have hwOf_eq : wOf (k + 1) = wAll := by
    simp only [wOf, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hwOf_gt : ∀ r, ¬ r < k + 1 → r ≠ k + 1 → wOf r = {⟨0, by omega⟩} := by
    intro r h1 h2
    simp only [wOf, h1, h2, ↓reduceDIte, ↓reduceIte]
  have hBcard : B.card = k + 2 := by
    have hB_eq : B = (Finset.range (k + 2)).image wOf := by
      ext w
      simp only [B, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, f]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x.val < k + 2
        · exact ⟨x.val, hx, rfl⟩
        · refine ⟨0, by omega, ?_⟩
          rw [hwOf_lt 0 (by omega), hwOf_gt x.val (by omega) (by omega)]
      · rintro ⟨r, hr, rfl⟩
        exact ⟨⟨r, by omega⟩, rfl⟩
    rw [hB_eq, Finset.card_image_of_injOn]
    · exact Finset.card_range (k + 2)
    · intro r1 hr1 r2 hr2 heq
      have h1 : r1 < k + 2 := Finset.mem_range.mp hr1
      have h2 : r2 < k + 2 := Finset.mem_range.mp hr2
      by_cases ha : r1 < k + 1 <;> by_cases hb : r2 < k + 1
      · rw [hwOf_lt r1 ha, hwOf_lt r2 hb] at heq
        simp only [Finset.singleton_inj, Fin.ext_iff] at heq
        exact heq
      · exfalso
        have hr2e : r2 = k + 1 := by omega
        rw [hwOf_lt r1 ha, hr2e, hwOf_eq] at heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton, hwAll_card] at hc
        omega
      · exfalso
        have hr1e : r1 = k + 1 := by omega
        rw [hr1e, hwOf_eq, hwOf_lt r2 hb] at heq
        have hc := congrArg Finset.card heq
        rw [Finset.card_singleton, hwAll_card] at hc
        omega
      · omega
  have hBcirc : ∀ D ⊆ B, parSum id D = ∅ → D = ∅ ∨ D = B := by
    intro D hDB hD0
    have hD0' := (parSum_eq_empty_iff id D).mp hD0
    have hmem_iff : ∀ r (hr : r < k + 1), wOf r ∈ D ↔ wAll ∈ D := by
      intro r hr
      let j : Fin h := ⟨r, by omega⟩
      have hsub : D.filter (fun w => j ∈ w) ⊆ {wOf r, wAll} := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwD, hjw⟩
        rcases Finset.mem_image.mp (hDB hwD) with ⟨x, _, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hx1 : x.val < k + 1
        · left
          change wOf x.val = wOf r
          rw [hwOf_lt x.val hx1, hwOf_lt r hr]
          change j ∈ wOf x.val at hjw
          rw [hwOf_lt x.val hx1] at hjw
          simp only [Finset.mem_singleton, Fin.ext_iff, j] at hjw
          congr 1
          exact Fin.ext hjw.symm
        · by_cases hx2 : x.val = k + 1
          · right
            change wOf x.val = wAll
            rw [hx2, hwOf_eq]
          · left
            change wOf x.val = wOf r
            rw [hwOf_gt x.val hx1 hx2, hwOf_lt r hr]
            change j ∈ wOf x.val at hjw
            rw [hwOf_gt x.val hx1 hx2] at hjw
            simp only [Finset.mem_singleton, Fin.ext_iff, j] at hjw
            congr 1
            exact Fin.ext hjw.symm
      have hjr : j ∈ wOf r := by
        rw [hwOf_lt r hr]
        exact Finset.mem_singleton_self j
      have hjA : j ∈ wAll := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hr⟩
      have hcard_even : (D.filter (fun w => j ∈ w)).card % 2 = 0 := hD0' j
      by_cases h1 : wOf r ∈ D <;> by_cases h2 : wAll ∈ D
      · simp [h1, h2]
      · exfalso
        have hfilt_eq : D.filter (fun w => j ∈ w) = {wOf r} := by
          apply Finset.Subset.antisymm
          · intro w hw
            have hmem := hsub hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact Finset.mem_singleton_self _
            · exact (h2 (Finset.mem_filter.mp hw).1).elim
          · intro w hw
            rw [Finset.mem_singleton.mp hw]
            exact Finset.mem_filter.mpr ⟨h1, hjr⟩
        rw [hfilt_eq, Finset.card_singleton] at hcard_even
        omega
      · exfalso
        have hfilt_eq : D.filter (fun w => j ∈ w) = {wAll} := by
          apply Finset.Subset.antisymm
          · intro w hw
            have hmem := hsub hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact (h1 (Finset.mem_filter.mp hw).1).elim
            · exact Finset.mem_singleton_self _
          · intro w hw
            rw [Finset.mem_singleton.mp hw]
            exact Finset.mem_filter.mpr ⟨h2, hjA⟩
        rw [hfilt_eq, Finset.card_singleton] at hcard_even
        omega
      · simp [h1, h2]
    by_cases hwA : wAll ∈ D
    · right
      apply Finset.Subset.antisymm hDB
      intro w hwB
      rcases Finset.mem_image.mp hwB with ⟨x, _, rfl⟩
      by_cases hx1 : x.val < k + 1
      · exact (hmem_iff x.val hx1).mpr hwA
      · by_cases hx2 : x.val = k + 1
        · change wOf x.val ∈ D
          rw [hx2, hwOf_eq]
          exact hwA
        · have heq : f x = wOf 0 := by
            change wOf x.val = wOf 0
            rw [hwOf_gt x.val hx1 hx2, hwOf_lt 0 (by omega)]
          rw [heq]
          exact (hmem_iff 0 (by omega)).mpr hwA
    · left
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hwD
      rcases Finset.mem_image.mp (hDB hwD) with ⟨x, _, rfl⟩
      by_cases hx1 : x.val < k + 1
      · exact hwA ((hmem_iff x.val hx1).mp hwD)
      · by_cases hx2 : x.val = k + 1
        · change wOf x.val ∈ D at hwD
          rw [hx2, hwOf_eq] at hwD
          exact hwA hwD
        · have heq : f x = wOf 0 := by
            change wOf x.val = wOf 0
            rw [hwOf_gt x.val hx1 hx2, hwOf_lt 0 (by omega)]
          rw [heq] at hwD
          exact hwA ((hmem_iff 0 (by omega)).mp hwD)
  have hback := part2_backward P σ (by rw [hPeq]; exact hBcard) (by rw [hPeq]; exact hBcirc)
    k le_rfl hk_odd U hUcard
  rw [hPeq] at hback
  exact hback hU0

private lemma part4_construct {n h t : Nat} (ht : 2 ≤ t)
    (hn : n = 2 ^ t + 2) (hh : h = t + 1)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ P : Fin h → Finset (Fin n),
      let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
      (∀ U : Finset (Fin n), U.card = 3 → parSum f U ≠ ∅) ∧
      (∃ U : Finset (Fin n), U.card = 1 ∧ parSum f U = ∅) ∧
      (Finset.univ.image f).card = 2 ^ t + 1 := by
  subst hn hh
  let H : Finset (Finset (Fin (t + 1))) := Finset.univ.filter (fun w => (0 : Fin (t + 1)) ∈ w)
  let lift : Finset (Fin t) → Finset (Fin (t + 1)) := fun u =>
    insert (0 : Fin (t + 1)) (u.image Fin.succ)
  have hlift_inj : Function.Injective lift := by
    intro u1 u2 heq
    ext i
    have hi : Fin.succ i ∈ lift u1 ↔ Fin.succ i ∈ lift u2 := by rw [heq]
    simp only [lift, Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero, false_or] at hi
    constructor
    · intro h1
      rcases hi.mp ⟨i, h1, rfl⟩ with ⟨i', hi', hsucc⟩
      exact Fin.succ_injective t hsucc ▸ hi'
    · intro h2
      rcases hi.mpr ⟨i, h2, rfl⟩ with ⟨i', hi', hsucc⟩
      exact Fin.succ_injective t hsucc ▸ hi'
  have hH_eq : H = (Finset.univ : Finset (Finset (Fin t))).image lift := by
    ext w
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj0
      refine ⟨Finset.univ.filter (fun i : Fin t => Fin.succ i ∈ w), ?_⟩
      ext j
      simp only [lift, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine Fin.cases ?_ ?_ j
      · simp [hj0]
      · intro i
        simp only [Fin.succ_ne_zero, false_or]
        constructor
        · rintro ⟨i', hi', hsucc⟩
          exact Fin.succ_injective t hsucc ▸ hi'
        · intro hi
          exact ⟨i, hi, rfl⟩
    · rintro ⟨u, rfl⟩
      exact Finset.mem_insert_self 0 _
  have hH_card : H.card = 2 ^ t := by
    rw [hH_eq, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hH_zero : parSum id H = ∅ := by
    rw [parSum_eq_empty_iff]
    intro j
    refine Fin.cases ?_ ?_ j
    · have hfilt : H.filter (fun w => (0 : Fin (t + 1)) ∈ id w) = H := by
        ext w
        simp only [Finset.mem_filter, id_eq, and_iff_left_iff_imp, H, Finset.mem_univ, true_and]
        intro hw
        exact hw
      rw [hfilt, hH_card]
      have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
        have ht1 : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht1, pow_succ, mul_comm]
      omega
    · intro i
      have hfilt : H.filter (fun w => Fin.succ i ∈ id w) =
          ((Finset.univ : Finset (Finset (Fin t))).filter (fun u => i ∈ u)).image lift := by
        ext w
        simp only [Finset.mem_filter, id_eq, Finset.mem_image, Finset.mem_univ, true_and, hH_eq]
        constructor
        · rintro ⟨⟨u, rfl⟩, hmem⟩
          refine ⟨u, ?_, rfl⟩
          simp only [lift, Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero, false_or] at hmem
          rcases hmem with ⟨i', hi', hsucc⟩
          exact Fin.succ_injective t hsucc ▸ hi'
        · rintro ⟨u, hi, rfl⟩
          exact ⟨⟨u, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)⟩
      rw [hfilt, Finset.card_image_of_injective _ hlift_inj]
      have hcard_i : ((Finset.univ : Finset (Finset (Fin t))).filter (fun u => i ∈ u)).card = 2 ^ (t - 1) := by
        have himg : ((Finset.univ : Finset (Finset (Fin t))).filter (fun u => i ∈ u)) =
            ((Finset.univ : Finset (Fin t)).erase i).powerset.image (insert i) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
          constructor
          · intro hiu
            refine ⟨u.erase i, ?_, Finset.insert_erase hiu⟩
            intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          · rintro ⟨v, _, rfl⟩
            exact Finset.mem_insert_self i v
        rw [himg, Finset.card_image_of_injOn]
        · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        · intro v1 hv1 v2 hv2 heq
          have h1 : i ∉ v1 := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hv1 hi)).1 rfl
          have h2 : i ∉ v2 := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hv2 hi)).1 rfl
          have h3 := congrArg (fun s => Finset.erase s i) heq
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at h3
      rw [hcard_i]
      have h2t1 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
        have ht2 : t - 1 = (t - 2) + 1 := by omega
        conv_lhs => rw [ht2, pow_succ, mul_comm]
      omega
  have hH_card_type : Fintype.card {w : Finset (Fin (t + 1)) // w ∈ H} = 2 ^ t := by
    rw [Fintype.card_coe, hH_card]
  let eH : Fin (2 ^ t) ≃ {w : Finset (Fin (t + 1)) // w ∈ H} :=
    (Fintype.equivFinOfCardEq hH_card_type).symm
  let f : Fin (2 ^ t + 2) → Finset (Fin (t + 1)) := fun x =>
    if hx : x.val < 2 then ∅ else (eH ⟨x.val - 2, by omega⟩).val
  have hf_ge2 : ∀ (x : Fin (2 ^ t + 2)) (hx : 2 ≤ x.val), f x = (eH ⟨x.val - 2, by omega⟩).val := by
    intro x hx
    have hnot : ¬ x.val < 2 := by omega
    simp only [f, hnot, ↓reduceDIte]
  have hf_zero_iff : ∀ x : Fin (2 ^ t + 2), f x = ∅ ↔ x.val < 2 := by
    intro x
    simp only [f]
    split_ifs with hx
    · simp [hx]
    · simp only [hx, iff_false]
      intro hemp
      have hmem : (eH ⟨x.val - 2, by omega⟩).val ∈ H := (eH ⟨x.val - 2, by omega⟩).property
      rw [hemp] at hmem
      simp [H] at hmem
  have hf_j0_iff : ∀ x : Fin (2 ^ t + 2), (0 : Fin (t + 1)) ∈ f x ↔ 2 ≤ x.val := by
    intro x
    simp only [f]
    split_ifs with hx
    · simp only [Finset.notMem_empty, false_iff]; omega
    · have hmem : (eH ⟨x.val - 2, by omega⟩).val ∈ H := (eH ⟨x.val - 2, by omega⟩).property
      have hj0 : (0 : Fin (t + 1)) ∈ (eH ⟨x.val - 2, by omega⟩).val := (Finset.mem_filter.mp hmem).2
      simp only [hj0, true_iff]; omega
  have hf_inj_ge2 : ∀ x y : Fin (2 ^ t + 2), 2 ≤ x.val → 2 ≤ y.val → f x = f y → x = y := by
    intro x y hx hy heq
    rw [hf_ge2 x hx, hf_ge2 y hy] at heq
    have hsub : eH ⟨x.val - 2, by omega⟩ = eH ⟨y.val - 2, by omega⟩ := Subtype.ext heq
    have hfin := eH.injective hsub
    have hval := congrArg Fin.val hfin
    dsimp at hval
    exact Fin.ext (by omega)
  have hf_surj_H : ∀ w ∈ H, ∃ x : Fin (2 ^ t + 2), 2 ≤ x.val ∧ f x = w := by
    intro w hwH
    let idx : Fin (2 ^ t) := eH.symm ⟨w, hwH⟩
    let x : Fin (2 ^ t + 2) := ⟨idx.val + 2, by omega⟩
    have hx2 : 2 ≤ x.val := by change 2 ≤ idx.val + 2; omega
    refine ⟨x, hx2, ?_⟩
    rw [hf_ge2 x hx2]
    have hidx : (⟨x.val - 2, by omega⟩ : Fin (2 ^ t)) = idx := by
      apply Fin.ext
      change (idx.val + 2) - 2 = idx.val
      omega
    rw [hidx]
    exact congrArg Subtype.val (eH.apply_symm_apply ⟨w, hwH⟩)
  have hf0 : parSum f Finset.univ = ∅ := by
    let S0 := (Finset.univ : Finset (Fin (2 ^ t + 2))).filter (fun x => x.val < 2)
    let S1 := (Finset.univ : Finset (Fin (2 ^ t + 2))).filter (fun x => 2 ≤ x.val)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hun : S0 ∪ S1 = Finset.univ := by
      ext x
      simp only [Finset.mem_union, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hS0 : parSum f S0 = ∅ := by
      rw [parSum_eq_empty_iff]
      intro j
      have hfilt : S0.filter (fun x => j ∈ f x) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, S0, Finset.mem_univ, true_and]
        rintro ⟨hx, hj⟩
        rw [(hf_zero_iff x).mpr hx] at hj
        simp at hj
      rw [hfilt]
      simp
    have hS1 : parSum f S1 = parSum id H := by
      refine parSum_congr_bij f id S1 H (fun x _ => f x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        have hx2 : 2 ≤ x.val := (Finset.mem_filter.mp hx).2
        rw [hf_ge2 x hx2]
        exact (eH ⟨x.val - 2, by omega⟩).property
      · intro x1 hx1 x2 hx2 heq
        exact hf_inj_ge2 x1 x2 (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2 heq
      · intro w hwH
        rcases hf_surj_H w hwH with ⟨x, hx2, hfx⟩
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx2⟩, hfx⟩
    ext j
    rw [← hun, parSum_union_disjoint f hdisj j, hS0, hS1, hH_zero]
    simp
  rcases realize_step (by omega) σ hσ f hf0 with ⟨P, hP⟩
  have hPeq : (fun x => Finset.univ.filter (fun j : Fin (t + 1) => ¬ (x ∈ P j ↔ σ x ∈ P j))) = f := funext hP
  refine ⟨P, ?_, ?_, ?_⟩
  · intro U hUcard hU0
    rw [hPeq] at hU0
    let U1 := U.filter (fun x => 2 ≤ x.val)
    let U0 := U.filter (fun x => x.val < 2)
    have hU1_even : U1.card % 2 = 0 := by
      have h0 := (parSum_eq_empty_iff f U).mp hU0 (0 : Fin (t + 1))
      have heq : U.filter (fun x => (0 : Fin (t + 1)) ∈ f x) = U1 := by
        ext x
        simp only [Finset.mem_filter, U1, hf_j0_iff]
      rwa [heq] at h0
    have hdisj : Disjoint U0 U1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0 := (Finset.mem_filter.mp hx0).2
      have h1 := (Finset.mem_filter.mp hx1).2
      omega
    have hun : U0 ∪ U1 = U := by
      ext x
      simp only [Finset.mem_union, U0, U1, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h2 : x.val < 2
        · left; exact ⟨hx, h2⟩
        · right; exact ⟨hx, by omega⟩
    have hsum : U0.card + U1.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisj, hun, hUcard]
    have hU0_le : U0.card ≤ 2 := by
      have hsub : U0 ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        omega
      calc U0.card ≤ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 ^ t + 2))).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hU1_eq2 : U1.card = 2 := by omega
    rcases Finset.card_eq_two.mp hU1_eq2 with ⟨x, y, hxy, hU1xy⟩
    have hU0_sum : parSum f U0 = ∅ := by
      rw [parSum_eq_empty_iff]
      intro j
      have hfilt : U0.filter (fun z => j ∈ f z) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, U0]
        rintro ⟨⟨_, hz⟩, hj⟩
        rw [(hf_zero_iff z).mpr hz] at hj
        simp at hj
      rw [hfilt]
      simp
    have hU1_sum : parSum f U1 = ∅ := by
      ext j
      have h := parSum_union_disjoint f hdisj j
      rw [hun, hU0, hU0_sum] at h
      simpa using h
    rw [hU1xy] at hU1_sum
    have hfxy : f x = f y := by
      ext j
      have h := parSum_insert f (by simp [hxy] : x ∉ ({y} : Finset (Fin (2 ^ t + 2)))) j
      rw [parSum_singleton] at h
      have h1 : j ∉ parSum f (insert x {y}) := by rw [hU1_sum]; simp
      rw [h] at h1
      tauto
    have hxU1 : x ∈ U1 := by rw [hU1xy]; simp
    have hyU1 : y ∈ U1 := by rw [hU1xy]; simp
    exact hxy (hf_inj_ge2 x y (Finset.mem_filter.mp hxU1).2 (Finset.mem_filter.mp hyU1).2 hfxy)
  · refine ⟨{⟨0, by omega⟩}, Finset.card_singleton _, ?_⟩
    rw [hPeq, parSum_singleton]
    exact (hf_zero_iff ⟨0, by omega⟩).mpr (by change 0 < 2; omega)
  · rw [hPeq]
    have himg : Finset.univ.image f = insert ∅ H := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x.val < 2
        · left; exact (hf_zero_iff x).mpr hx
        · right
          rw [hf_ge2 x (by omega)]
          exact (eH ⟨x.val - 2, by omega⟩).property
      · rintro (rfl | hwH)
        · exact ⟨⟨0, by omega⟩, (hf_zero_iff ⟨0, by omega⟩).mpr (by change 0 < 2; omega)⟩
        · rcases hf_surj_H w hwH with ⟨x, _, hfx⟩
          exact ⟨x, hfx⟩
    rw [himg, Finset.card_insert_of_notMem (by simp [H]), hH_card]

private lemma main_theorem :
    ∀ (n k h : Nat) (σ : Equiv.Perm (Fin n)), k % 2 = 1 → k < n →
      (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
      let Col := Finset (Fin n)
      let Word := Finset (Fin h)
      let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
      let works := fun (P : Fin h → Col) (s : Nat) =>
        ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), U.card = s → good π → good ρ →
          let S := U.image (fun i => π i)
          let T := U.image (fun i => ρ i)
          (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
      let allOdd := fun (P : Fin h → Col) => ∀ s ≤ k, s % 2 = 1 → works P s
      let zero := fun (D : Finset Word) => ∀ j : Fin h, (D.filter (fun word => j ∈ word)).card % 2 = 0
      let step := fun (P : Fin h → Col) (x : Fin n) => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
      let labels := fun (P : Fin h → Col) => Finset.univ.image (step P)
      (∀ P : Fin h → Col,
        let B := labels P
        (k + B.card ≤ n + 1 → (works P k ↔ allOdd P)) ∧
        (n % 2 = 1 → h = k + 1 → (allOdd P ↔
          B.card = k + 2 ∧ zero B ∧ (∀ D ⊆ B, zero D → D = ∅ ∨ D = B) ∧
          ∀ a ∈ B, (Finset.univ.filter (fun x => step P x = a)).card % 2 = 1))) ∧
      (n % 2 = 1 → k + 2^k ≤ n → ((∃ P, works P k) ↔ k + 1 ≤ h)) ∧
      (∀ t : Nat, 2 ≤ t → k = 3 → n = 2^t + 2 → h = t + 1 →
        ∃ P, works P 3 ∧ ¬ works P 1 ∧ (labels P).card = 2^t + 1) := by
  intro n k h σ hk_odd hk_lt hσ
  have hn2 : 2 ≤ n := by omega
  have hworks_iff : ∀ (P : Fin h → Finset (Fin n)) (s : Nat), 0 < s → s < n →
      ((∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), U.card = s →
        (∀ i, π i = i ∨ π i = σ i) → (∀ i, ρ i = i ∨ ρ i = σ i) →
        (∀ j, (U.image (fun i => π i) ∩ P j).card % 2 = (U.image (fun i => ρ i) ∩ P j).card % 2) →
        U.image (fun i => π i) = U.image (fun i => ρ i)) ↔
      (∀ U : Finset (Fin n), U.card = s →
        parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅)) :=
    fun P s hs0 hsn => works_iff_no_parSum_empty hn2 σ hσ P hs0 hsn
  refine ⟨?_, ?_, ?_⟩
  · intro P
    refine ⟨?_, ?_⟩
    · intro hle
      constructor
      · intro hwk s hsle hsodd
        have hwk' := (hworks_iff P k (by omega) hk_lt).mp hwk
        exact (hworks_iff P s (by omega) (by omega)).mpr
          (part1_core hk_odd hk_lt σ P hle hwk' s hsle hsodd)
      · intro hall
        exact hall k le_rfl hk_odd
    · intro hn_odd hh
      constructor
      · intro hall
        have hall' : ∀ s ≤ k, s % 2 = 1 → ∀ U : Finset (Fin n), U.card = s →
            parSum (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) U ≠ ∅ :=
          fun s hsle hsodd => (hworks_iff P s (by omega) (by omega)).mp (hall s hsle hsodd)
        rcases part2_forward hk_odd hn_odd hh σ P hall' with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, (parSum_eq_empty_iff id _).mp h2, ?_, h4⟩
        intro D hDB hD0
        exact h3 D hDB ((parSum_eq_empty_iff id D).mpr hD0)
      · rintro ⟨h1, _, h3, _⟩ s hsle hsodd
        have h3' : ∀ D ⊆ Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))),
            parSum id D = ∅ →
            D = ∅ ∨ D = Finset.univ.image (fun x => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))) :=
          fun D hDB hD0 => h3 D hDB ((parSum_eq_empty_iff id D).mp hD0)
        exact (hworks_iff P s (by omega) (by omega)).mpr
          (part2_backward P σ h1 h3' s hsle hsodd)
  · intro hn_odd h2k
    constructor
    · rintro ⟨P, hwk⟩
      by_contra hlt
      push Not at hlt
      let f := fun x : Fin n => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
      let B := Finset.univ.image f
      have hB_le : B.card ≤ 2 ^ k := by
        calc B.card ≤ (Finset.univ : Finset (Finset (Fin h))).card := Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ h := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : k + B.card ≤ n + 1 := by omega
      have hwk' := (hworks_iff P k (by omega) hk_lt).mp hwk
      have hall' := part1_core hk_odd hk_lt σ P hle hwk'
      let Bodd := B.filter (fun a => (Finset.univ.filter (fun x => f x = a)).card % 2 = 1)
      have hBodd_par : Bodd.card % 2 = 1 := by
        have hcm := card_mod_two_eq_odd_fibers f (Finset.univ : Finset (Fin n))
        rw [Finset.card_univ, Fintype.card_fin] at hcm
        change n % 2 = Bodd.card % 2 at hcm
        omega
      have hBodd_0 : parSum id Bodd = ∅ := by
        change parSum id ((Finset.univ.image f).filter (fun a => (Finset.univ.filter (fun x => f x = a)).card % 2 = 1)) = ∅
        rw [← parSum_eq_odd_fibers f Finset.univ]
        exact parSum_step_univ σ P
      rcases exists_min_odd_zero ⟨Bodd, Finset.filter_subset _ _, hBodd_par, hBodd_0⟩ with
        ⟨C, hCB, hCodd, hC0, hCcirc⟩
      have hCge : k + 2 ≤ C.card := by
        by_contra hClt
        push Not at hClt
        rcases exists_subset_of_labels f hCB with ⟨U, hUcard, hUsum⟩
        rw [hC0] at hUsum
        exact hall' C.card (by omega) hCodd U hUcard hUsum
      have hCle : C.card ≤ h + 1 :=
        circuit_card_le (Finset.card_pos.mp (by omega)) hCcirc
      omega
    · intro hh
      rcases part3_construct hk_odd hk_lt hn_odd hh σ hσ with ⟨P, hP⟩
      exact ⟨P, (hworks_iff P k (by omega) hk_lt).mpr hP⟩
  · intro t ht hk hn hh
    rcases part4_construct ht hn hh σ hσ with ⟨P, h3, ⟨U1, hU1c, hU10⟩, hcard⟩
    refine ⟨P, (hworks_iff P 3 (by omega) (by omega)).mpr h3, ?_, hcard⟩
    intro hw1
    exact (hworks_iff P 1 (by omega) (by omega)).mp hw1 U1 hU1c hU10

end Helpers

end PEqualNP.Outside.L_lib_1799

theorem PEqualNP.Outside.L_lib_1799 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n k h : Nat) (σ : Equiv.Perm (Fin n)), k % 2 = 1 → k < n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let Word := Finset (Fin h)
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, π i = i ∨ π i = σ i
  let works := fun (P : Fin h → Col) (s : Nat) =>
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), U.card = s → good π → good ρ →
      let S := U.image (fun i => π i)
      let T := U.image (fun i => ρ i)
      (∀ j, (S ∩ P j).card % 2 = (T ∩ P j).card % 2) → S = T
  let allOdd := fun (P : Fin h → Col) => ∀ s ≤ k, s % 2 = 1 → works P s
  let zero := fun (D : Finset Word) => ∀ j : Fin h, (D.filter (fun word => j ∈ word)).card % 2 = 0
  let step := fun (P : Fin h → Col) (x : Fin n) => Finset.univ.filter (fun j : Fin h => ¬ (x ∈ P j ↔ σ x ∈ P j))
  let labels := fun (P : Fin h → Col) => Finset.univ.image (step P)
  (∀ P : Fin h → Col,
    let B := labels P
    (k + B.card ≤ n + 1 → (works P k ↔ allOdd P)) ∧
    (n % 2 = 1 → h = k + 1 → (allOdd P ↔
      B.card = k + 2 ∧ zero B ∧ (∀ D ⊆ B, zero D → D = ∅ ∨ D = B) ∧
      ∀ a ∈ B, (Finset.univ.filter (fun x => step P x = a)).card % 2 = 1))) ∧
  (n % 2 = 1 → k + 2^k ≤ n → ((∃ P, works P k) ↔ k + 1 ≤ h)) ∧
  (∀ t : Nat, 2 ≤ t → k = 3 → n = 2^t + 2 → h = t + 1 →
    ∃ P, works P 3 ∧ ¬ works P 1 ∧ (labels P).card = 2^t + 1)) := by
  intro n k h σ hk_odd hk_lt hσ
  have hmain := PEqualNP.Outside.L_lib_1799.main_theorem n k h σ hk_odd hk_lt hσ
  dsimp only at hmain ⊢
  convert hmain using 30
