import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3053

def Ok {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : Nat) : Prop :=
  ∃ q : Nat, q + d = S.card ∧
    ∃ f : ↥S → Fin q, ∀ u v : ↥S, G.Adj u.val v.val → f u ≠ f v

def Mt {n : Nat} (G : SimpleGraph (Fin n)) (t : Nat) : Prop :=
  ∃ a b : Fin t → Fin n, Function.Injective (Sum.elim a b) ∧ ∀ i, ¬ G.Adj (a i) (b i)

theorem ok_of_img {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : Nat)
    {β : Type} [DecidableEq β] (g : ↥S → β)
    (hg : ∀ u v : ↥S, H.Adj u.val v.val → g u ≠ g v)
    (hc : (Finset.univ.image g).card + d ≤ S.card) : Ok H S d := by
  refine ⟨S.card - d, by omega, ?_⟩
  have hk : (Finset.univ.image g).card ≤ S.card - d := by omega
  let e := (Finset.univ.image g).equivFin
  refine ⟨fun u => Fin.castLE hk (e ⟨g u, Finset.mem_image_of_mem g (Finset.mem_univ u)⟩), ?_⟩
  intro u v huv heq
  apply hg u v huv
  have h1 := Fin.castLE_injective hk heq
  have h2 := e.injective h1
  exact congrArg Subtype.val h2

theorem ok_mono {n : Nat} (H : SimpleGraph (Fin n)) (S T : Finset (Fin n)) (d : Nat)
    (hST : S ⊆ T) (h : Ok H S d) : Ok H T d := by
  classical
  obtain ⟨q, hq, f, hf⟩ := h
  let g : ↥T → Fin q ⊕ Fin n := fun v =>
    if hv : v.val ∈ S then Sum.inl (f ⟨v.val, hv⟩) else Sum.inr v.val
  refine ok_of_img H T d g ?_ ?_
  · intro u v huv heq
    by_cases hu : u.val ∈ S <;> by_cases hv : v.val ∈ S <;>
      simp only [g, hu, hv, dite_true, dite_false, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at heq
    · exact hf _ _ huv heq
    · rw [heq] at huv; exact H.irrefl huv
  · have hsub : Finset.univ.image g ⊆
        (Finset.univ : Finset (Fin q)).image Sum.inl ∪ (T \ S).image Sum.inr := by
      intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hv : v.val ∈ S
      · simp only [g, hv, dite_true]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · simp only [g, hv, dite_false]
        exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨v.2, hv⟩))
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Finset.univ : Finset (Fin q)).image (Sum.inl (β := Fin n)))
      ((T \ S).image (Sum.inr (α := Fin q)))
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := (Sum.inl (β := Fin n)))
    have h4 := Finset.card_image_le (s := T \ S) (f := (Sum.inr (α := Fin q)))
    have h5 := Finset.card_sdiff_of_subset hST
    have h6 := Finset.card_le_card hST
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    omega

theorem inj_elim {n t : Nat} {a b : Fin t → Fin n} :
    Function.Injective (Sum.elim a b) ↔
      (∀ i j, a i = a j → i = j) ∧ (∀ i j, b i = b j → i = j) ∧ (∀ i j, a i ≠ b j) := by
  constructor
  · intro h
    refine ⟨fun i j e => ?_, fun i j e => ?_, fun i j e => ?_⟩
    · have := @h (Sum.inl i) (Sum.inl j) e
      exact Sum.inl_injective this
    · have := @h (Sum.inr i) (Sum.inr j) e
      exact Sum.inr_injective this
    · have := @h (Sum.inl i) (Sum.inr j) e
      exact Sum.inl_ne_inr this
  · rintro ⟨h1, h2, h3⟩
    exact Function.Injective.sumElim (fun i j e => h1 i j e) (fun i j e => h2 i j e) h3

theorem extend {n t : Nat} (G : SimpleGraph (Fin n)) (a b : Fin t → Fin n)
    (hinj : Function.Injective (Sum.elim a b)) (hne : ∀ i, ¬ G.Adj (a i) (b i))
    (x y : Fin n) (hx : ∀ i, a i ≠ x ∧ b i ≠ x) (hy : ∀ i, a i ≠ y ∧ b i ≠ y) (hxy : x ≠ y)
    (h : ¬ G.Adj x y) : Mt G (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := inj_elim.1 hinj
  refine ⟨Fin.snoc (α := fun _ => Fin n) a x, Fin.snoc (α := fun _ => Fin n) b y,
    inj_elim.2 ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j e
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact absurd e.symm (hx j).1
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact absurd e (hx i).1
      | cast j => simp only [Fin.snoc_castSucc] at e; rw [h1 i j e]
  · intro i j e
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact absurd e.symm (hy j).2
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact absurd e (hy i).2
      | cast j => simp only [Fin.snoc_castSucc] at e; rw [h2 i j e]
  · intro i j e
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last] at e; exact hxy e
      | cast j => simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact (hx j).2 e.symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at e; exact (hy i).1 e
      | cast j => simp only [Fin.snoc_castSucc] at e; exact h3 i j e
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact h
    | cast i => simp only [Fin.snoc_castSucc]; exact hne i

theorem swap_pair {n t : Nat} (G : SimpleGraph (Fin n)) (a b : Fin t → Fin n)
    (hinj : Function.Injective (Sum.elim a b)) (hne : ∀ i, ¬ G.Adj (a i) (b i))
    (i : Fin t) (x y : Fin n) (hx : ∀ j, a j ≠ x ∧ b j ≠ x) (hy : ∀ j, a j ≠ y ∧ b j ≠ y)
    (hxy : x ≠ y) (hxa : ¬ G.Adj x (a i)) (hyb : ¬ G.Adj y (b i)) : Mt G (t + 1) := by
  obtain ⟨h1, h2, h3⟩ := inj_elim.1 hinj
  have hab : a i ≠ b i := h3 i i
  refine extend G (Function.update a i x) (Function.update b i (a i)) ?_ ?_ y (b i) ?_ ?_
    (fun e => (hy i).2 e.symm) hyb
  · refine inj_elim.2 ⟨?_, ?_, ?_⟩
    · intro j k e
      simp only [Function.update_apply] at e
      split_ifs at e with hj hk hk
      · rw [hj, hk]
      · exact absurd e (hx k).1.symm
      · exact absurd e (hx j).1
      · exact h1 j k e
    · intro j k e
      simp only [Function.update_apply] at e
      split_ifs at e with hj hk hk
      · rw [hj, hk]
      · exact absurd e (h3 i k)
      · exact absurd e.symm (h3 i j)
      · exact h2 j k e
    · intro j k e
      simp only [Function.update_apply] at e
      split_ifs at e with hj hk hk
      · exact (hx i).1 e.symm
      · exact (hx k).2 e.symm
      · exact hj (h1 j i e)
      · exact h3 j k e
  · intro j
    simp only [Function.update_apply]
    split_ifs with hj
    · subst hj; exact hxa
    · exact hne j
  · intro j
    simp only [Function.update_apply]
    constructor
    · split_ifs with hj
      · exact hxy
      · exact (hy j).1
    · split_ifs with hj
      · exact (hy i).1
      · exact (hy j).2
  · intro j
    simp only [Function.update_apply]
    constructor
    · split_ifs with hj
      · exact (hx i).2.symm
      · exact h3 j i
    · split_ifs with hj
      · exact hab
      · exact fun e => hj (h2 j i e)

def Tri (t : Nat) : SimpleGraph (Fin (3 * t)) where
  Adj u v := u.val / 3 ≠ v.val / 3
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem part2 (t : Nat) : ∃ G : SimpleGraph (Fin (3 * t)),
    Mt G t ∧ ¬ Mt G (t + 1) ∧ Ok G Finset.univ (2 * t) ∧
    ∀ R : Finset (Fin (3 * t)), Ok G R (2 * t) → R.card = 3 * t := by
  classical
  refine ⟨Tri t, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => ⟨3 * i.val, by omega⟩, fun i => ⟨3 * i.val + 1, by omega⟩,
      inj_elim.2 ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j e; simp only [Fin.mk.injEq] at e; exact Fin.ext (by omega)
    · intro i j e; simp only [Fin.mk.injEq] at e; exact Fin.ext (by omega)
    · intro i j e; simp only [Fin.mk.injEq] at e; omega
    · intro i; simp only [Tri, ne_eq, not_not]; omega
  · rintro ⟨a, b, hinj, hne⟩
    obtain ⟨h1, h2, h3⟩ := inj_elim.1 hinj
    have hne' : ∀ i, (a i).val / 3 = (b i).val / 3 := by
      intro i; have := hne i; simp only [Tri, ne_eq, not_not] at this; exact this
    let m : Fin (t + 1) → Fin t := fun i => ⟨(a i).val / 3, by have := (a i).isLt; omega⟩
    have hm : Function.Injective m := by
      intro i j e
      simp only [m, Fin.mk.injEq] at e
      by_contra hij
      have e1 : (a i).val ≠ (a j).val := fun h => hij (h1 i j (Fin.ext h))
      have e2 : (b i).val ≠ (b j).val := fun h => hij (h2 i j (Fin.ext h))
      have e3 : (a i).val ≠ (b i).val := fun h => h3 i i (Fin.ext h)
      have e4 : (a i).val ≠ (b j).val := fun h => h3 i j (Fin.ext h)
      have e5 : (a j).val ≠ (b i).val := fun h => h3 j i (Fin.ext h)
      have e6 : (a j).val ≠ (b j).val := fun h => h3 j j (Fin.ext h)
      have := hne' i
      have := hne' j
      omega
    have := Fintype.card_le_of_injective m hm
    simp only [Fintype.card_fin] at this
    omega
  · refine ⟨t, by simp only [Finset.card_univ, Fintype.card_fin]; omega,
      fun v => ⟨v.val.val / 3, by have := v.val.isLt; omega⟩, ?_⟩
    intro u v huv e
    simp only [Tri, Fin.mk.injEq] at huv e
    exact huv e
  · intro R ⟨q, hq, f, hf⟩
    let blk : Fin (3 * t) → ℕ := fun v => v.val / 3
    have hfac : ∀ u v : ↥R, f u = f v → blk u.val = blk v.val := by
      intro u v e
      by_contra h
      exact hf u v h e
    let φ : Fin q → ℕ := fun c =>
      if h : ∃ u : ↥R, f u = c then blk (Classical.choose h).val else 0
    have hφ : ∀ v (hv : v ∈ R), φ (f ⟨v, hv⟩) = blk v := by
      intro v hv
      have h : ∃ u : ↥R, f u = f ⟨v, hv⟩ := ⟨_, rfl⟩
      simp only [φ, h, dite_true]
      exact hfac _ _ (Classical.choose_spec h)
    have hk1 : (R.image blk).card ≤ q := by
      have hsub : R.image blk ⊆ (Finset.univ : Finset (Fin q)).image φ := by
        intro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        rw [← hφ v hv]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := φ)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hk2 : (R.image blk).card ≤ t := by
      have hsub : R.image blk ⊆ Finset.range t := by
        intro x hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_range, blk]
        have := v.isLt; omega
      have := Finset.card_le_card hsub
      simp only [Finset.card_range] at this
      exact this
    have hk3 : R.card ≤ 3 * (R.image blk).card := by
      apply Finset.card_le_mul_card_image
      intro k _
      have : (R.filter (fun x => blk x = k)).card ≤ (Finset.range 3).card := by
        apply Finset.card_le_card_of_injOn (fun x => x.val % 3)
        · intro x _
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro x hx y hy e
          simp only [Finset.coe_filter, Set.mem_setOf_eq, blk] at hx hy
          simp only at e
          exact Fin.ext (by omega)
      simpa using this
    have hR : R.card ≤ 3 * t := by
      have := Finset.card_le_univ R
      simp only [Fintype.card_fin] at this
      exact this
    omega

end PEqualNP.Outside.L_lib_3053

namespace PEqualNP.Outside.L_lib_3053

theorem pigeon {n t : Nat} (G : SimpleGraph (Fin n)) (a b : Fin t → Fin n)
    (hinj : Function.Injective (Sum.elim a b)) (hne : ∀ i, ¬ G.Adj (a i) (b i))
    (hmax : ¬ Mt G (t + 1)) (C : Finset (Fin n)) (hC : ∀ v, v ∈ C ↔ ∃ i, a i = v ∨ b i = v)
    (ι : Type) [Fintype ι] (c p : ι → Fin n) (hc : Function.Injective c)
    (hp : Function.Injective p)
    (hcC : ∀ i, c i ∈ C) (hpC : ∀ i, p i ∉ C) (hcp : ∀ i, ¬ G.Adj (p i) (c i)) :
    Fintype.card ι ≤ t := by
  by_contra hlt
  have hnot : ∀ v, v ∉ C → ∀ j, a j ≠ v ∧ b j ≠ v := by
    intro v hv j
    constructor
    · intro e; exact hv ((hC v).2 ⟨j, Or.inl e⟩)
    · intro e; exact hv ((hC v).2 ⟨j, Or.inr e⟩)
  choose idx hidx using fun i => (hC (c i)).1 (hcC i)
  obtain ⟨i, i', hii, he⟩ := Fintype.exists_ne_map_eq_of_card_lt idx
    (by simp only [Fintype.card_fin]; omega)
  have hc' : c i ≠ c i' := fun e => hii (hc e)
  have hp' : p i ≠ p i' := fun e => hii (hp e)
  have h1 := hidx i
  have h2 := hidx i'
  rw [he] at h1
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hc' (h1.symm.trans h2)
  · apply hmax
    refine swap_pair G a b hinj hne (idx i') (p i) (p i') (hnot _ (hpC i)) (hnot _ (hpC i'))
      hp' ?_ ?_
    · rw [h1]; exact hcp i
    · rw [h2]; exact hcp i'
  · apply hmax
    refine swap_pair G a b hinj hne (idx i') (p i') (p i) (hnot _ (hpC i')) (hnot _ (hpC i))
      hp'.symm ?_ ?_
    · rw [h2]; exact hcp i'
    · rw [h1]; exact hcp i
  · exact hc' (h1.symm.trans h2)

theorem shrink {n : Nat} (H : SimpleGraph (Fin n)) (A NA A2 R : Finset (Fin n))
    (back : Fin n → Fin n)
    (hR : ∀ v, v ∈ R ↔ v ∉ A ∨ v ∈ A2)
    (hA2 : A2 ⊆ A) (hcard : A2.card = NA.card)
    (hback : ∀ v ∈ A2, back v ∈ NA ∧ ¬ H.Adj (back v) v)
    (hbinj : ∀ u ∈ A2, ∀ v ∈ A2, back u = back v → u = v)
    (hclA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y)
    (hW : ∀ x ∈ A, ∀ w, w ∉ A → w ∉ NA → H.Adj x w) (d : Nat) :
    Ok H Finset.univ d → Ok H R d := by
  classical
  rintro ⟨q, hq, f, hf⟩
  let F : Fin n → Fin q := fun v => f ⟨v, Finset.mem_univ v⟩
  have hF : ∀ u v, H.Adj u v → F u ≠ F v := fun u v h => hf _ _ h
  let key : Fin n → Fin n := fun v => if v ∈ NA then v else back v
  let g : ↥R → Fin q ⊕ Fin n := fun v =>
    if v.val ∉ A ∧ v.val ∉ NA then Sum.inl (F v.val) else Sum.inr (key v.val)
  have gW : ∀ v : ↥R, (v.val ∉ A ∧ v.val ∉ NA) → g v = Sum.inl (F v.val) :=
    fun v h => if_pos h
  have gN : ∀ v : ↥R, ¬ (v.val ∉ A ∧ v.val ∉ NA) → g v = Sum.inr (key v.val) :=
    fun v h => if_neg h
  have hcase : ∀ v ∈ R, ¬ (v ∉ A ∧ v ∉ NA) → (v ∈ NA ∧ key v = v) ∨
      (v ∉ NA ∧ v ∈ A2 ∧ key v = back v) := by
    intro v hv hn
    by_cases h : v ∈ NA
    · exact Or.inl ⟨h, if_pos h⟩
    · have hvA : v ∈ A := by by_contra h'; exact hn ⟨h', h⟩
      have : v ∈ A2 := by
        rcases (hR v).1 hv with h' | h'
        · exact absurd hvA h'
        · exact h'
      exact Or.inr ⟨h, this, if_neg h⟩
  refine ok_of_img H R d g ?_ ?_
  · intro u v huv heq
    by_cases hu : u.val ∉ A ∧ u.val ∉ NA <;> by_cases hv : v.val ∉ A ∧ v.val ∉ NA
    · rw [gW u hu, gW v hv] at heq
      exact hF _ _ huv (Sum.inl_injective heq)
    · rw [gW u hu, gN v hv] at heq
      exact Sum.inl_ne_inr heq
    · rw [gN u hu, gW v hv] at heq
      exact Sum.inr_ne_inl heq
    · rw [gN u hu, gN v hv] at heq
      have e := Sum.inr_injective heq
      rcases hcase u.val u.2 hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2, hu3⟩ <;>
        rcases hcase v.val v.2 hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2, hv3⟩
      · rw [hu2, hv2] at e; rw [e] at huv; exact H.irrefl huv
      · rw [hu2, hv3] at e
        rw [e] at huv
        exact (hback _ hv2).2 huv
      · rw [hu3, hv2] at e
        rw [← e] at huv
        exact (hback _ hu2).2 huv.symm
      · rw [hu3, hv3] at e
        have := hbinj _ hu2 _ hv2 e
        rw [this] at huv; exact H.irrefl huv
  · have hsub : Finset.univ.image g ⊆
        (Finset.univ \ A.image F).image Sum.inl ∪ NA.image Sum.inr := by
      intro x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hv : v.val ∉ A ∧ v.val ∉ NA
      · rw [gW v hv]
        refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩
        intro hm
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact hF x v.val (hW x hx v.val hv.1 hv.2) e
      · rw [gN v hv]
        refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
        rcases hcase v.val v.2 hv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · rw [h2]; exact h1
        · rw [h3]; exact (hback _ h2).1
    have hAF : (A.image F).card = A.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy e
      by_contra hxy
      exact hF x y (hclA x hx y hy hxy) e
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Finset.univ \ A.image F).image (Sum.inl (β := Fin n)))
      (NA.image (Sum.inr (α := Fin q)))
    have h3 := Finset.card_image_le (s := Finset.univ \ A.image F) (f := (Sum.inl (β := Fin n)))
    have h4 := Finset.card_image_le (s := NA) (f := (Sum.inr (α := Fin q)))
    have h5 := Finset.card_sdiff_of_subset (Finset.subset_univ (A.image F))
    have h6 := Finset.card_le_univ (A.image F)
    have hRc : R = (A \ A2)ᶜ := by
      ext v
      rw [hR v, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    have h7 : R.card = n - (A \ A2).card := by
      rw [hRc, Finset.card_compl, Fintype.card_fin]
    have h8 := Finset.card_sdiff_of_subset hA2
    have h9 := Finset.card_le_card hA2
    have h10 := Finset.card_le_univ A
    simp only [Finset.card_univ, Fintype.card_fin] at h5 h6 h10 hq
    omega

end PEqualNP.Outside.L_lib_3053

namespace PEqualNP.Outside.L_lib_3053

theorem part1 {n t : Nat} (G : SimpleGraph (Fin n)) (a b : Fin t → Fin n)
    (hinj : Function.Injective (Sum.elim a b)) (hne : ∀ i, ¬ G.Adj (a i) (b i))
    (hmax : ¬ Mt G (t + 1)) (C : Finset (Fin n))
    (hC : ∀ v, v ∈ C ↔ ∃ i, a i = v ∨ b i = v) :
    ∃ R : Finset (Fin n), C ⊆ R ∧ R.card ≤ 3 * t ∧
      ∀ H : SimpleGraph (Fin n), (∀ u v, u ∉ C → (H.Adj u v ↔ G.Adj u v)) →
        ∀ d : Nat, Ok H Finset.univ d ↔ Ok H R d := by
  classical
  have hnot : ∀ v, v ∉ C → ∀ j, a j ≠ v ∧ b j ≠ v := by
    intro v hv j
    constructor
    · intro e; exact hv ((hC v).2 ⟨j, Or.inl e⟩)
    · intro e; exact hv ((hC v).2 ⟨j, Or.inr e⟩)
  have hcl : ∀ x y, x ∉ C → y ∉ C → x ≠ y → G.Adj x y := by
    intro x y hx hy hxy
    by_contra h
    exact hmax (extend G a b hinj hne x y (hnot x hx) (hnot y hy) hxy h)
  obtain ⟨N, hmemN⟩ : ∃ N : Finset (Fin n) → Finset (Fin n),
      ∀ X c, c ∈ N X ↔ c ∈ C ∧ ∃ x ∈ X, ¬ G.Adj x c :=
    ⟨fun X => C.filter (fun c => ∃ x ∈ X, ¬ G.Adj x c), fun X c => Finset.mem_filter⟩
  have hNsub : ∀ X, N X ⊆ C := fun X c hc => ((hmemN X c).1 hc).1
  obtain ⟨A, hAm, hAmax⟩ := Finset.exists_max_image (Cᶜ.powerset)
    (fun X => (X.card : ℤ) - ((N X).card : ℤ)) ⟨∅, Finset.empty_mem_powerset _⟩
  have hAC : A ⊆ Cᶜ := Finset.mem_powerset.1 hAm
  have hAnC : ∀ x ∈ A, x ∉ C := fun x hx => Finset.mem_compl.1 (hAC hx)

  obtain ⟨φ, hφi, hφm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun c : ↥(N A) => A.filter (fun x => ¬ G.Adj x c.val))).1 (by
    intro s
    set Z := s.biUnion (fun c : ↥(N A) => A.filter (fun x => ¬ G.Adj x c.val)) with hZ
    have hZA : Z ⊆ A := by
      intro x hx
      obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hx
      exact (Finset.mem_filter.1 hc).1
    let Y := s.map (Function.Embedding.subtype _)
    have hYc : Y.card = s.card := Finset.card_map _
    have hYN : Y ⊆ N A := by
      intro c hc
      obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hc
      exact c'.2
    have hsub : N (A \ Z) ⊆ N A \ Y := by
      intro c hc
      obtain ⟨hcC, x, hx, hxc⟩ := (hmemN _ _).1 hc
      obtain ⟨hxA, hxZ⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_sdiff.2 ⟨(hmemN _ _).2 ⟨hcC, x, hxA, hxc⟩, ?_⟩
      intro hcY
      obtain ⟨c', hc's, hc'e⟩ := Finset.mem_map.1 hcY
      apply hxZ
      refine Finset.mem_biUnion.2 ⟨c', hc's, Finset.mem_filter.2 ⟨hxA, ?_⟩⟩
      simp only [Function.Embedding.coe_subtype] at hc'e
      rw [hc'e]; exact hxc
    have h1 := hAmax (A \ Z) (Finset.mem_powerset.2 (Finset.sdiff_subset.trans hAC))
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_sdiff_of_subset hYN
    have h4 := Finset.card_sdiff_of_subset hZA
    have h5 := Finset.card_le_card hYN
    have h6 := Finset.card_le_card hZA
    omega)

  obtain ⟨ψ, hψi, hψm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : ↥(Cᶜ \ A) => (C \ N A).filter (fun c => ¬ G.Adj x.val c))).1 (by
    intro s
    set Z := s.biUnion (fun x : ↥(Cᶜ \ A) => (C \ N A).filter (fun c => ¬ G.Adj x.val c))
      with hZ
    let Y := s.map (Function.Embedding.subtype _)
    have hYc : Y.card = s.card := Finset.card_map _
    have hYd : Disjoint A Y := by
      rw [Finset.disjoint_left]
      intro x hxA hxY
      obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hxY
      exact (Finset.mem_sdiff.1 x'.2).2 hxA
    have hYC : Y ⊆ Cᶜ := by
      intro x hxY
      obtain ⟨x', -, rfl⟩ := Finset.mem_map.1 hxY
      exact (Finset.mem_sdiff.1 x'.2).1
    have hsub : N (A ∪ Y) ⊆ N A ∪ Z := by
      intro c hc
      obtain ⟨hcC, x, hx, hxc⟩ := (hmemN _ _).1 hc
      by_cases hcN : c ∈ N A
      · exact Finset.mem_union_left _ hcN
      · apply Finset.mem_union_right
        rcases Finset.mem_union.1 hx with hxA | hxY
        · exact absurd ((hmemN _ _).2 ⟨hcC, x, hxA, hxc⟩) hcN
        · obtain ⟨x', hx's, rfl⟩ := Finset.mem_map.1 hxY
          exact Finset.mem_biUnion.2 ⟨x', hx's,
            Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hcC, hcN⟩, hxc⟩⟩
    have h1 := hAmax (A ∪ Y) (Finset.mem_powerset.2 (Finset.union_subset hAC hYC))
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (N A) Z
    have h4 := Finset.card_union_of_disjoint hYd
    omega)

  have hI1 : Function.Injective (Sum.elim (Subtype.val : ↥(N A) → Fin n) ψ) := by
    refine Function.Injective.sumElim Subtype.val_injective hψi ?_
    intro c x e
    have := (Finset.mem_filter.1 (hψm x)).1
    rw [← e] at this
    exact (Finset.mem_sdiff.1 this).2 c.2
  have hI2 : Function.Injective (Sum.elim φ (Subtype.val : ↥(Cᶜ \ A) → Fin n)) := by
    refine Function.Injective.sumElim hφi Subtype.val_injective ?_
    intro c x e
    have := (Finset.mem_filter.1 (hφm c)).1
    rw [e] at this
    exact (Finset.mem_sdiff.1 x.2).2 this
  have hbound : (N A).card + (Cᶜ \ A).card ≤ t := by
    have := pigeon G a b hinj hne hmax C hC (↥(N A) ⊕ ↥(Cᶜ \ A))
      (Sum.elim Subtype.val ψ) (Sum.elim φ Subtype.val) hI1 hI2
      (by
        intro i; rcases i with c | x
        · exact hNsub _ c.2
        · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 (hψm x)).1).1)
      (by
        intro i; rcases i with c | x
        · exact hAnC _ (Finset.mem_filter.1 (hφm c)).1
        · exact Finset.mem_compl.1 (Finset.mem_sdiff.1 x.2).1)
      (by
        intro i; rcases i with c | x
        · exact (Finset.mem_filter.1 (hφm c)).2
        · exact (Finset.mem_filter.1 (hψm x)).2)
    simpa only [Fintype.card_sum, Fintype.card_coe] using this

  let A2 : Finset (Fin n) := Finset.univ.image φ
  have hA2A : A2 ⊆ A := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact (Finset.mem_filter.1 (hφm c)).1
  have hA2c : A2.card = (N A).card := by
    rw [Finset.card_image_of_injective _ hφi, Finset.card_univ, Fintype.card_coe]
  have hpre : ∀ v, ∃ c : Fin n, v ∈ A2 → ∃ h : c ∈ N A, φ ⟨c, h⟩ = v := by
    intro v
    by_cases hv : v ∈ A2
    · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hv
      exact ⟨c.val, fun _ => ⟨c.2, hc⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose back hback using hpre
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), ∀ v, v ∈ R ↔ v ∉ A ∨ v ∈ A2 :=
    ⟨Finset.univ.filter (fun v => v ∉ A ∨ v ∈ A2), fun v => by simp⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro v hv; rw [hR]; left; intro hvA; exact hAnC v hvA hv
  · have hRc : R = (A \ A2)ᶜ := by
      ext v
      rw [hR v, Finset.mem_compl, Finset.mem_sdiff]
      tauto
    have h7 : R.card = n - (A \ A2).card := by
      rw [hRc, Finset.card_compl, Fintype.card_fin]
    have h8 := Finset.card_sdiff_of_subset hA2A
    have h9 := Finset.card_le_card hA2A
    have h10 : (Cᶜ \ A).card = Cᶜ.card - A.card := Finset.card_sdiff_of_subset hAC
    have h11 := Finset.card_le_card hAC
    have h12 : Cᶜ.card = n - C.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h13 := Finset.card_le_univ C
    have h14 : C.card ≤ t + t := by
      have hs : C ⊆ Finset.univ.image a ∪ Finset.univ.image b := by
        intro v hv
        obtain ⟨i, hi | hi⟩ := (hC v).1 hv
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
      have := Finset.card_le_card hs
      have := Finset.card_union_le (Finset.univ.image a) (Finset.univ.image b)
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin t))) (f := a)
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin t))) (f := b)
      simp only [Finset.card_univ, Fintype.card_fin] at *
      omega
    simp only [Fintype.card_fin] at h13
    omega
  · intro H hH d
    constructor
    · apply shrink H A (N A) A2 R back hR hA2A hA2c ?_ ?_ ?_ ?_ d
      · intro v hv
        obtain ⟨h, e⟩ := hback v hv
        refine ⟨h, ?_⟩
        intro hadj
        have h1 := (Finset.mem_filter.1 (hφm ⟨back v, h⟩)).2
        rw [e] at h1
        exact h1 ((hH v (back v) (hAnC v (hA2A hv))).1 hadj.symm)
      · intro u hu v hv e
        obtain ⟨h1, e1⟩ := hback u hu
        obtain ⟨h2, e2⟩ := hback v hv
        calc u = φ ⟨back u, h1⟩ := e1.symm
          _ = φ ⟨back v, h2⟩ := congrArg φ (Subtype.ext e)
          _ = v := e2
      · intro x hx y hy hxy
        exact (hH x y (hAnC x hx)).2 (hcl x y (hAnC x hx) (hAnC y hy) hxy)
      · intro x hx w hwA hwN
        refine (hH x w (hAnC x hx)).2 ?_
        by_cases hwC : w ∈ C
        · by_contra hadj
          exact hwN ((hmemN _ _).2 ⟨hwC, x, hx, hadj⟩)
        · exact hcl x w (hAnC x hx) hwC (fun e => hwA (e ▸ hx))
    · exact ok_mono H R Finset.univ d (Finset.subset_univ _)

end PEqualNP.Outside.L_lib_3053

namespace PEqualNP.Outside.L_lib_3053

theorem hC_gen {n t : Nat} (a b : Fin t → Fin n) {d : DecidableEq (Fin n)} (v : Fin n) :
    v ∈ Finset.univ.image a ∪ Finset.univ.image b ↔ ∃ i, a i = v ∨ b i = v := by
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, -, h⟩ | ⟨i, -, h⟩)
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · exact Or.inl ⟨i, Finset.mem_univ _, h⟩
    · exact Or.inr ⟨i, Finset.mem_univ _, h⟩

end PEqualNP.Outside.L_lib_3053

theorem PEqualNP.Outside.L_lib_3053 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let ok := fun {n : Nat} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : Nat) =>
  ∃ q : Nat, q + d = S.card ∧
    ∃ f : ↥S → Fin q, ∀ u v : ↥S, G.Adj u.val v.val → f u ≠ f v
let matching := fun {n : Nat} (G : SimpleGraph (Fin n)) (t : Nat) =>
  ∃ a b : Fin t → Fin n, Function.Injective (Sum.elim a b) ∧ ∀ i, ¬ G.Adj (a i) (b i)
(∀ (n t : Nat) (G : SimpleGraph (Fin n)) (a b : Fin t → Fin n),
  Function.Injective (Sum.elim a b) → (∀ i, ¬ G.Adj (a i) (b i)) →
  ¬ matching G (t + 1) →
  let C := Finset.univ.image a ∪ Finset.univ.image b
  ∃ R : Finset (Fin n), C ⊆ R ∧ R.card ≤ 3 * t ∧
    ∀ H : SimpleGraph (Fin n),
      (∀ u v, u ∉ C → (H.Adj u v ↔ G.Adj u v)) →
      ∀ d : Nat, ok H Finset.univ d ↔ ok H R d) ∧
(∀ t : Nat, ∃ G : SimpleGraph (Fin (3 * t)),
  matching G t ∧ ¬ matching G (t + 1) ∧ ok G Finset.univ (2 * t) ∧
  ∀ R : Finset (Fin (3 * t)), ok G R (2 * t) → R.card = 3 * t)) := by
  dsimp only
  refine ⟨?_, fun t => PEqualNP.Outside.L_lib_3053.part2 t⟩
  intro n t G a b hinj hne hmax
  exact PEqualNP.Outside.L_lib_3053.part1 G a b hinj hne hmax _
    (fun v => PEqualNP.Outside.L_lib_3053.hC_gen a b v)
