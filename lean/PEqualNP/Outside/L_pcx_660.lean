import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_660

abbrev V (n : Nat) := Fin n × Fin n

def step {n : Nat} (x y : V n) : Prop :=
  (x.1.val+1 = y.1.val ∧ x.2 = y.2) ∨
  (x.2.val+1 = y.2.val ∧ x.1 = y.1)

instance {n : Nat} : DecidableRel (@step n) := fun x y =>
  inferInstanceAs (Decidable
    (((x : V n).1.val+1 = y.1.val ∧ x.2 = y.2) ∨
    (x.2.val+1 = y.2.val ∧ x.1 = y.1)))

def grid {n : Nat} (x y : V n) : Prop :=
  Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1

instance {n : Nat} : DecidableRel (@grid n) := fun x y =>
  inferInstanceAs (Decidable (Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1))

theorem grid_iff {n : Nat} {x y : V n} : grid x y ↔ step x y ∨ step y x := by
  simp only [grid, step, Nat.dist, Fin.ext_iff]
  omega

theorem grid_comm {n : Nat} {x y : V n} : grid x y ↔ grid y x := by
  simp only [grid_iff, or_comm]

theorem not_step_self {n : Nat} (x : V n) : ¬ step x x := by
  simp [step]

theorem not_grid_self {n : Nat} (x : V n) : ¬ grid x x := by
  simp [grid_iff, not_step_self]

theorem step_asymm {n : Nat} {x y : V n} (h : step x y) : ¬ step y x := by
  simp only [step, Fin.ext_iff] at h ⊢
  omega

theorem grid_rows {n : Nat} {x y : V n} (h : grid x y) :
    x.1.val ≤ y.1.val+1 ∧ y.1.val ≤ x.1.val+1 := by
  rw [grid_iff] at h
  simp only [step, Fin.ext_iff] at h
  omega

theorem grid_cols {n : Nat} {x y : V n} (h : grid x y) :
    x.2.val ≤ y.2.val+1 ∧ y.2.val ≤ x.2.val+1 := by
  rw [grid_iff] at h
  simp only [step, Fin.ext_iff] at h
  omega

def arcs {n : Nat} (P Q : Finset (V n)) : Finset (V n × V n) :=
  (P ×ˢ Q).filter (fun p => step p.1 p.2)

def edges {n : Nat} (P : Finset (V n)) : Nat := (arcs P P).card

@[simp] theorem mem_arcs {n : Nat} {P Q : Finset (V n)} {e : V n × V n} :
    e ∈ arcs P Q ↔ e.1 ∈ P ∧ e.2 ∈ Q ∧ step e.1 e.2 := by
  simp [arcs, and_assoc]

theorem arcs_union_left {n : Nat} (P Q R : Finset (V n)) :
    arcs (P ∪ Q) R = arcs P R ∪ arcs Q R := by
  ext e
  simp [or_and_right]

theorem arcs_union_right {n : Nat} (P Q R : Finset (V n)) :
    arcs P (Q ∪ R) = arcs P Q ∪ arcs P R := by
  ext e
  simp
  tauto

theorem arcs_card_union_left {n : Nat} {P Q : Finset (V n)} (R : Finset (V n))
    (h : Disjoint P Q) : (arcs (P ∪ Q) R).card = (arcs P R).card + (arcs Q R).card := by
  rw [arcs_union_left, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left] at h ⊢
  intro e h1 h2
  exact h (mem_arcs.mp h1).1 (mem_arcs.mp h2).1

theorem arcs_card_union_right {n : Nat} (P : Finset (V n)) {Q R : Finset (V n)}
    (h : Disjoint Q R) : (arcs P (Q ∪ R)).card = (arcs P Q).card + (arcs P R).card := by
  rw [arcs_union_right, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left] at h ⊢
  intro e h1 h2
  exact h (mem_arcs.mp h1).2.1 (mem_arcs.mp h2).2.1

theorem edges_union {n : Nat} {P Q : Finset (V n)} (h : Disjoint P Q) :
    edges (P ∪ Q) = edges P + edges Q + ((arcs P Q).card + (arcs Q P).card) := by
  rw [edges, arcs_card_union_left _ h, arcs_card_union_right _ h, arcs_card_union_right _ h]
  unfold edges
  omega

theorem arcs_empty_of_no_cross {n : Nat} {P Q : Finset (V n)}
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ grid x y) :
    arcs P Q = ∅ ∧ arcs Q P = ∅ := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hp,hq,hs⟩ := mem_arcs.mp he
    exact h _ hp _ hq (grid_iff.mpr (Or.inl hs))
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hq,hp,hs⟩ := mem_arcs.mp he
    exact h _ hp _ hq (grid_iff.mpr (Or.inr hs))

theorem edges_union_no_cross {n : Nat} {P Q : Finset (V n)} (hd : Disjoint P Q)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ grid x y) : edges (P ∪ Q) = edges P + edges Q := by
  obtain ⟨h1,h2⟩ := arcs_empty_of_no_cross h
  simp [edges_union hd, h1, h2]

theorem edges_zero_independent {n : Nat} {P : Finset (V n)}
    (h : ∀ x ∈ P, ∀ y ∈ P, ¬ grid x y) : edges P = 0 := by
  simp [edges, (arcs_empty_of_no_cross h).1]

def unorient {n : Nat} (e : V n × V n) : Finset (V n) := {e.1,e.2}

theorem unorient_inj {n : Nat} {e f : V n × V n} (he : step e.1 e.2)
    (hf : step f.1 f.2) (h : unorient e = unorient f) : e = f := by
  have hne (a b : V n) (hs : step a b) : a ≠ b := by
    rintro rfl
    exact not_step_self a hs
  have h1 : e.1 = f.1 ∨ e.1 = f.2 := by
    have hx : e.1 ∈ unorient f := by rw [← h]; simp [unorient]
    simpa [unorient] using hx
  have h2 : e.2 = f.1 ∨ e.2 = f.2 := by
    have hx : e.2 ∈ unorient f := by rw [← h]; simp [unorient]
    simpa [unorient] using hx
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact ((hne _ _ he) (h1.trans h2.symm)).elim
  · exact Prod.ext h1 h2
  · exact (step_asymm he (by simpa [h1,h2] using hf)).elim
  · exact ((hne _ _ he) (h1.trans h2.symm)).elim

noncomputable def farPairs {n : Nat} (P : Finset (V n)) : Finset (Finset (V n)) :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  ((Finset.univ : Finset (Finset (V n))).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)).filter (fun e => e ⊆ P)

theorem mem_farPairs {n : Nat} {P : Finset (V n)} {e : Finset (V n)} :
    e ∈ farPairs P ↔ e ⊆ P ∧ e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y := by
  simp only [farPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem pair_split {n : Nat} (P : Finset (V n)) :
    P.card.choose 2 = (farPairs P).card + edges P := by
  classical
  let Q := (arcs P P).image unorient
  have hcard : Q.card = edges P :=
    Finset.card_image_of_injOn (fun e he f hf h =>
      unorient_inj (mem_arcs.mp he).2.2 (mem_arcs.mp hf).2.2 h)
  have hsplit : P.powersetCard 2 = farPairs P ∪ Q := by
    ext t
    simp only [Finset.mem_powersetCard, Finset.mem_union, mem_farPairs, Q, Finset.mem_image]
    constructor
    · rintro ⟨hs,hc⟩
      by_cases hd : ∀ x ∈ t, ∀ y ∈ t, ¬ grid x y
      · exact Or.inl ⟨hs,hc,hd⟩
      · push Not at hd
        obtain ⟨x,hx,y,hy,hg⟩ := hd
        have hxy : x ≠ y := by rintro rfl; exact not_grid_self x hg
        have hteq : {x,y} = t := by
          apply Finset.eq_of_subset_of_card_le
          · simp [Finset.insert_subset_iff, hx, hy]
          · simp [hc, Finset.card_insert_of_notMem, hxy]
        rw [grid_iff] at hg
        rcases hg with hg|hg
        · exact Or.inr ⟨(x,y), mem_arcs.mpr ⟨hs hx,hs hy,hg⟩, hteq⟩
        · exact Or.inr ⟨(y,x), mem_arcs.mpr ⟨hs hy,hs hx,hg⟩, by simpa [unorient, Finset.pair_comm] using hteq⟩
    · rintro (⟨hs,hc,_⟩|⟨⟨x,y⟩,he,rfl⟩)
      · exact ⟨hs,hc⟩
      · obtain ⟨hx,hy,hg⟩ := mem_arcs.mp he
        have hxy : x ≠ y := by rintro rfl; exact not_step_self x hg
        simp [unorient, Finset.insert_subset_iff, Finset.card_insert_of_notMem, hx, hy, hxy]
  have hd : Disjoint (farPairs P) Q := by
    rw [Finset.disjoint_left]
    intro t ht hQ
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hQ
    exact (mem_farPairs.mp ht).2.2 e.1 (by simp [unorient]) e.2 (by simp [unorient])
      (grid_iff.mpr (Or.inl (mem_arcs.mp he).2.2))
  rw [← Finset.card_powersetCard, hsplit, Finset.card_union_of_disjoint hd, hcard]

def portEdge {n : Nat} (e : V n × V n) : V n × Fin 2 :=
  (e.1, if e.1.1.val+1=e.2.1.val then 0 else 1)

theorem portEdge_inj {n : Nat} {e f : V n × V n} (he : step e.1 e.2)
    (hf : step f.1 f.2) (h : portEdge e = portEdge f) : e = f := by
  have hsrc := congrArg (Prod.fst : V n × Fin 2 → V n) h
  change e.1 = f.1 at hsrc
  have hr := congrArg (fun v : V n => v.1.val) hsrc
  have hc := congrArg (fun v : V n => v.2.val) hsrc
  have hd := congrArg (Prod.snd : V n × Fin 2 → Fin 2) h
  change (if e.1.1.val+1=e.2.1.val then (0 : Fin 2) else 1) =
    (if f.1.1.val+1=f.2.1.val then 0 else 1) at hd
  have hs : (e.1.1.val+1=e.2.1.val) ↔ (f.1.1.val+1=f.2.1.val) := by
    by_cases h1 : e.1.1.val+1=e.2.1.val <;> by_cases h2 : f.1.1.val+1=f.2.1.val <;>
      simp_all
  simp only [step, Fin.ext_iff] at he hf
  exact Prod.ext hsrc (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem edge_bound {n : Nat} (P : Finset (V n)) : edges P ≤ 2*P.card := by
  classical
  have hsub : ((arcs P P).image portEdge) ⊆ P ×ˢ (Finset.univ : Finset (Fin 2)) := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    simpa [portEdge] using (mem_arcs.mp he).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun e he f hf h =>
    portEdge_inj (mem_arcs.mp he).2.2 (mem_arcs.mp hf).2.2 h)] at hc
  simpa [edges, Nat.mul_comm] using hc

theorem edge_strict {n : Nat} {P : Finset (V n)} (hP : P.Nonempty) : edges P < 2*P.card := by
  classical
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image P (fun x => x.1.val) hP
  have hsub : ((arcs P P).image portEdge) ⊆ P ×ˢ (Finset.univ : Finset (Fin 2)) := by
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    simpa [portEdge] using (mem_arcs.mp he).1
  have hmiss : (v, (0 : Fin 2)) ∉ (arcs P P).image portEdge := by
    intro hv0
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hv0
    have h1 : e.1 = v := congrArg Prod.fst heq
    have h2 : e.1.1.val+1 = e.2.1.val := by
      have hh := congrArg Prod.snd heq
      by_contra hne
      simp [portEdge, hne] at hh
    have hbound := hm e.2 (mem_arcs.mp he).2.1
    have hrev := congrArg (fun x : V n => x.1.val) h1
    omega
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he =>
      hmiss (he ▸ Finset.mem_product.mpr ⟨hv,Finset.mem_univ _⟩)⟩)
  rw [Finset.card_image_of_injOn (fun e he f hf h =>
    portEdge_inj (mem_arcs.mp he).2.2 (mem_arcs.mp hf).2.2 h)] at hlt
  simpa [edges, Nat.mul_comm] using hlt

noncomputable def accepts {n : Nat} (b : Nat) (P : Finset (V n)) : Prop :=
  1 + P.card + (farPairs P).card ≤ b

theorem accept_iff {n b : Nat} (P : Finset (V n)) :
    accepts b P ↔ 1+P.card+P.card.choose 2 ≤ b+edges P := by
  unfold accepts
  rw [pair_split P]
  omega

theorem choose_next (t : Nat) : (t+1).choose 2 = t.choose 2+t := by
  simpa [Nat.choose_one_right, Nat.add_comm] using (Nat.choose_succ_succ' t 1)

theorem choose_product (t : Nat) : (t+1).choose 2 = t*(t+1)/2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  congr 1
  exact Nat.mul_comm _ _

theorem large_reject {n s b : Nat} (hb : b ≤ s*(s+1)/2) {P : Finset (V n)}
    (hP : s+2 ≤ P.card) : ¬ accepts b P := by
  have hn : P.Nonempty := Finset.card_pos.mp (by omega)
  have hg := edge_strict hn
  have hsb : s+1 ≤ P.card-1 := by omega
  have hch : (s+1).choose 2 ≤ (P.card-1).choose 2 := Nat.choose_le_choose 2 hsb
  rw [choose_product] at hch
  have hc := choose_next (P.card-1)
  rw [show P.card-1+1 = P.card by omega] at hc
  rw [accept_iff]
  omega


def Legal {n : Nat} (cuts : Finset (Finset (V n))) : Prop :=
  Finset.univ ∈ cuts ∧
  (∀ S ∈ cuts, S.Nonempty) ∧
  (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
  (∀ S ∈ cuts, 2 ≤ S.card → ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S)

def Fits (n b H B : Nat) : Prop :=
  ∃ cuts : Finset (Finset (V n)), Legal cuts ∧
    ∃ (hint : Finset (V n) → Finset (V n) → Fin H)
      (encode : Finset (V n) → Finset (V n) → Fin H → Fin B)
      (readout : Finset (V n) → Finset (V n) → Fin B → Prop),
      ∀ S ∈ cuts, ∀ X Y : Finset (V n), X ⊆ S → Disjoint S Y →
        (accepts b (X ∪ Y) ↔ readout S Y (encode S X (hint S Y)))

def rankEquiv (n : Nat) : V n ≃ Fin (n*n) := finProdFinEquiv

def gridRank {n : Nat} (x : V n) : Nat := (rankEquiv n x).val

theorem gridRank_val {n : Nat} (x : V n) :
    gridRank x = x.1.val*n+x.2.val := by
  change x.2.val+n*x.1.val = _
  ring

theorem gridRank_inj {n : Nat} : Function.Injective (@gridRank n) := by
  intro x y h
  exact (rankEquiv n).injective (Fin.ext h)

theorem gridRank_step {n : Nat} (hn : 0 < n) {x y : V n} (h : step x y) :
    gridRank x < gridRank y ∧ gridRank y ≤ gridRank x+n := by
  obtain ⟨h1,h2⟩|⟨h1,h2⟩ := h
  · have hs : y.1.val*n = x.1.val*n+n := by rw [← h1, Nat.add_mul, Nat.one_mul]
    rw [gridRank_val, gridRank_val, hs, h2]
    omega
  · rw [gridRank_val, gridRank_val, ← h1, h2]
    omega

def rowPrefix (n j : Nat) : Finset (V n) :=
  Finset.univ.filter (fun x => gridRank x < j)

@[simp] theorem mem_prefix {n j : Nat} {x : V n} :
    x ∈ rowPrefix n j ↔ gridRank x < j := by simp [rowPrefix]

theorem prefix_card {n j : Nat} (h : j ≤ n*n) : (rowPrefix n j).card = j := by
  classical
  let e : Fin j → V n := fun i => (rankEquiv n).symm (Fin.castLE h i)
  have he (i : Fin j) : gridRank (e i) = i.val := by simp [gridRank, e]
  have hi : Function.Injective e := by
    intro x y hxy
    exact Fin.ext (by simpa only [he] using congrArg gridRank hxy)
  have hSet : rowPrefix n j = Finset.univ.image e := by
    ext x
    simp only [mem_prefix, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      let i : Fin j := ⟨gridRank x,hx⟩
      exact ⟨i,gridRank_inj (he i)⟩
    · rintro ⟨i,rfl⟩
      rw [he]
      exact i.isLt
  rw [hSet, Finset.card_image_of_injective _ hi]
  simp

def prefixFamily (n : Nat) : Finset (Finset (V n)) :=
  ((Finset.Icc 1 (n*n)).image (rowPrefix n)) ∪
    (Finset.univ.image fun x : V n => ({x} : Finset (V n)))

theorem mem_prefixFamily {n : Nat} {S : Finset (V n)} :
    S ∈ prefixFamily n ↔
      (∃ j, 1 ≤ j ∧ j ≤ n*n ∧ rowPrefix n j = S) ∨
      ∃ x : V n, {x} = S := by
  simp only [prefixFamily, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Finset.mem_univ, true_and]
  aesop

theorem prefix_legal {n : Nat} (hn : 0 < n) : Legal (prefixFamily n) := by
  have hn2 : 1 ≤ n*n := Nat.mul_pos hn hn
  refine ⟨?_,?_,?_,?_⟩
  · apply mem_prefixFamily.mpr
    left
    refine ⟨n*n,hn2,le_rfl,?_⟩
    ext x
    simp [gridRank, mem_prefix, (rankEquiv n x).isLt]
  · intro S hS
    rcases mem_prefixFamily.mp hS with ⟨j,hj,hjn,rfl⟩|⟨x,rfl⟩
    · exact Finset.card_pos.mp (by rwa [prefix_card hjn])
    · simp
  · intro S hS T hT
    have singleCases (x : V n) (W : Finset (V n)) : {x} ⊆ W ∨ Disjoint {x} W := by
      by_cases hx : x ∈ W <;> simp [hx]
    rcases mem_prefixFamily.mp hS with ⟨i,_,_,rfl⟩|⟨x,rfl⟩ <;>
      rcases mem_prefixFamily.mp hT with ⟨j,_,_,rfl⟩|⟨y,rfl⟩
    · rcases le_total i j with h|h
      · exact Or.inl (fun _ hx => mem_prefix.mpr ((mem_prefix.mp hx).trans_le h))
      · exact Or.inr (Or.inl (fun _ hx => mem_prefix.mpr ((mem_prefix.mp hx).trans_le h)))
    · rcases singleCases y (rowPrefix n i) with h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
    · rcases singleCases x (rowPrefix n j) with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases singleCases x {y} with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · intro S hS hC
    rcases mem_prefixFamily.mp hS with ⟨j,hj,hjn,rfl⟩|⟨x,rfl⟩
    · rw [prefix_card hjn] at hC
      let v := (rankEquiv n).symm (⟨j-1,by omega⟩ : Fin (n*n))
      have hv : gridRank v = j-1 := by simp [gridRank,v]
      refine ⟨rowPrefix n (j-1), mem_prefixFamily.mpr (Or.inl ⟨j-1,by omega,by omega,rfl⟩),
        {v}, mem_prefixFamily.mpr (Or.inr ⟨v,rfl⟩), ?_, ?_⟩
      · simp [mem_prefix,hv]
      · ext x
        have hxr : x=v ↔ gridRank x=j-1 := ⟨fun h => h ▸ hv, fun h => gridRank_inj (h.trans hv.symm)⟩
        simp only [Finset.mem_union, mem_prefix, Finset.mem_singleton, hxr]
        omega
    · simp at hC

noncomputable def boundary {n : Nat} (S : Finset (V n)) : Finset (V n) := by
  classical
  exact S.filter (fun x => ∃ y : V n, y ∉ S ∧ grid x y)

theorem mem_boundary {n : Nat} {S : Finset (V n)} {x : V n} :
    x ∈ boundary S ↔ x ∈ S ∧ ∃ y, y ∉ S ∧ grid x y := by
  classical
  simp [boundary]

theorem boundary_card {n : Nat} (hn : 0 < n) {S : Finset (V n)}
    (hS : S ∈ prefixFamily n) : (boundary S).card ≤ 2*n := by
  classical
  rcases mem_prefixFamily.mp hS with ⟨j,_,hjn,rfl⟩|⟨x,rfl⟩
  · have hsub : (boundary (rowPrefix n j)).image gridRank ⊆ Finset.Ico (j-n) j := by
      intro r hr
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hx, y, hy, hxy⟩ := mem_boundary.mp hx
      have hx' := mem_prefix.mp hx
      have hy' : j ≤ gridRank y := Nat.le_of_not_gt (fun h => hy (mem_prefix.mpr h))
      obtain hh|hh := grid_iff.mp hxy
      · have hr := (gridRank_step hn hh).2
        exact Finset.mem_Ico.mpr (by omega)
      · have hr := (gridRank_step hn hh).1
        omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ gridRank_inj, Nat.card_Ico] at hcard
    omega
  · have hs : boundary ({x} : Finset (V n)) ⊆ {x} := fun _ h => (mem_boundary.mp h).1
    have hc := Finset.card_le_card hs
    simp only [Finset.card_singleton] at hc
    omega

theorem boundary_arcs {n : Nat} {S X Y : Finset (V n)} (hx : X ⊆ S)
    (hy : Disjoint S Y) :
    arcs (X ∩ boundary S) Y = arcs X Y ∧
    arcs Y (X ∩ boundary S) = arcs Y X := by
  rw [Finset.disjoint_left] at hy
  constructor <;> ext e <;> simp only [mem_arcs, Finset.mem_inter]
  · constructor
    · rintro ⟨⟨ha,_⟩,hb,he⟩
      exact ⟨ha,hb,he⟩
    · rintro ⟨ha,hb,he⟩
      exact ⟨⟨ha,mem_boundary.mpr ⟨hx ha,e.2,fun h => hy h hb,grid_iff.mpr (Or.inl he)⟩⟩,hb,he⟩
  · constructor
    · rintro ⟨ha,⟨hb,_⟩,he⟩
      exact ⟨ha,hb,he⟩
    · rintro ⟨ha,hb,he⟩
      exact ⟨ha,⟨hb,mem_boundary.mpr ⟨hx hb,e.1,fun h => hy h ha,grid_iff.mpr (Or.inr he)⟩⟩,he⟩

noncomputable def smallSets {n : Nat} (S : Finset (V n)) (s : Nat) :
    Finset (Finset (V n)) := by
  classical
  exact (Finset.range (s+2)).biUnion (fun j => (boundary S).powersetCard j)

theorem mem_smallSets {n s : Nat} {S W : Finset (V n)} :
    W ∈ smallSets S s ↔ W ⊆ boundary S ∧ W.card < s+2 := by
  classical
  simp [smallSets, Finset.mem_powersetCard, and_comm, and_left_comm]

noncomputable def price (n s : Nat) : Nat :=
  1 + (s+2)*(2*s+3)*((Finset.range (s+2)).sum (fun j => (2*n).choose j))

abbrev Summary {n : Nat} (S : Finset (V n)) (s : Nat) :=
  Option (Fin (s+2) × Fin (2*s+3) × (smallSets S s : Type))

noncomputable def encodeSummary {n s : Nat} (hn : 0 < n) {S : Finset (V n)}
    (hS : S ∈ prefixFamily n) : Summary S s ↪ Fin (price n s) := by
  classical
  have hsets : (smallSets S s).card ≤ ∑ j ∈ Finset.range (s+2), (2*n).choose j := by
    calc
      _ ≤ ∑ j ∈ Finset.range (s+2), ((boundary S).powersetCard j).card :=
        Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rw [Finset.card_powersetCard]
        exact Nat.choose_le_choose j (boundary_card hn hS)
  have hcard : Fintype.card (Summary S s) ≤ price n s := by
    have hmul := Nat.mul_le_mul_left ((s+2)*(2*s+3)) hsets
    simpa [Summary, price, Nat.mul_assoc, Nat.add_comm] using Nat.succ_le_succ hmul
  exact (Fintype.equivFin _).toEmbedding.trans
    ⟨Fin.castLE hcard, Fin.castLE_injective _⟩

noncomputable def summarize {n : Nat} (s : Nat) (S X : Finset (V n)) :
    Summary S s := by
  classical
  exact if h : X.card < s+2 then
    some (⟨X.card,h⟩,
      ⟨edges X, by have h' := edge_bound X; omega⟩,
      ⟨X ∩ boundary S, mem_smallSets.mpr ⟨Finset.inter_subset_right,
        (Finset.card_le_card Finset.inter_subset_left).trans_lt h⟩⟩)
    else none

noncomputable def permits {n s : Nat} (b : Nat) {S : Finset (V n)}
    (Y : Finset (V n)) (m : Summary S s) : Prop :=
  match m with
  | none => False
  | some (t,e,W) =>
    1+(t.val+Y.card)+(t.val+Y.card).choose 2 ≤
      b+e.val+edges Y+(arcs W.val Y).card+(arcs Y W.val).card

theorem summarize_correct {n s b : Nat} (hb : b ≤ s*(s+1)/2)
    {S X Y : Finset (V n)} (hx : X ⊆ S) (hy : Disjoint S Y) :
    accepts b (X ∪ Y) ↔ permits b Y (summarize s S X) := by
  classical
  have hd : Disjoint X Y := Finset.disjoint_of_subset_left hx hy
  by_cases h : X.card < s+2
  · have hs : summarize s S X =
        some (⟨X.card,h⟩,
          ⟨edges X, by have h' := edge_bound X; omega⟩,
          ⟨X ∩ boundary S, mem_smallSets.mpr ⟨Finset.inter_subset_right,
            (Finset.card_le_card Finset.inter_subset_left).trans_lt h⟩⟩) := by
      unfold summarize
      split
      · rfl
      · contradiction
    rw [hs, permits, accept_iff, Finset.card_union_of_disjoint hd, edges_union hd]
    obtain ⟨he1,he2⟩ := boundary_arcs hx hy
    rw [he1, he2]
    dsimp only
    omega
  · have hs : summarize s S X = none := by
      unfold summarize
      split
      · contradiction
      · rfl
    rw [hs, permits, iff_false]
    apply large_reject hb
    exact (Nat.le_of_not_gt h).trans (Finset.card_le_card Finset.subset_union_left)

theorem upper {n s b : Nat} (hn : 0 < n) (hb : b ≤ s*(s+1)/2) :
    Fits n b 1 (price n s) := by
  classical
  let cuts := prefixFamily n
  let enc : Finset (V n) → Finset (V n) → Fin 1 → Fin (price n s) :=
    fun S X _ => if hS : S ∈ cuts then encodeSummary hn hS (summarize s S X)
      else ⟨0,by unfold price; omega⟩
  let dec : Finset (V n) → Finset (V n) → Fin (price n s) → Prop :=
    fun S Y i => ∃ hS : S ∈ cuts, ∃ m : Summary S s, encodeSummary hn hS m = i ∧ permits b Y m
  refine ⟨cuts,prefix_legal hn,(fun _ _ => 0),enc,dec,?_⟩
  intro S hS X Y hx hy
  rw [summarize_correct hb hx hy]
  have he : enc S X 0 = encodeSummary hn hS (summarize s S X) := by simp [enc,hS]
  change permits b Y (summarize s S X) ↔
    ∃ h : S ∈ cuts, ∃ m : Summary S s, encodeSummary hn h m = enc S X 0 ∧ permits b Y m
  rw [he]
  constructor
  · intro h
    exact ⟨hS,_,rfl,h⟩
  · rintro ⟨hS',m,hm,h⟩
    have hEq : m = summarize s S X := (encodeSummary hn hS).injective hm
    exact hEq ▸ h

theorem balanced {n : Nat} (hn : 2 ≤ n) {cuts : Finset (Finset (V n))}
    (h : Legal cuts) : ∃ S ∈ cuts, n*n ≤ 3*S.card ∧ 3*S.card ≤ 2*(n*n) := by
  classical
  let big := cuts.filter (fun S => 2*(n*n) < 3*S.card)
  have hn2 : 2 ≤ n*n := le_trans hn (by simpa using Nat.mul_le_mul_left n (show 1≤n by omega))
  have huni : (Finset.univ : Finset (V n)).card = n*n := by simp
  have hb : big.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨h.1, by rw [huni]; omega⟩⟩
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image big Finset.card hb
  obtain ⟨hAin,hAc⟩ := Finset.mem_filter.mp hA
  obtain ⟨L,hL,R,hR,hd,hunion⟩ := h.2.2.2 A hAin (by omega)
  have hLc := Finset.card_union_of_disjoint hd
  rw [hunion] at hLc
  have hLpos := Finset.card_pos.mpr (h.2.1 L hL)
  have hRpos := Finset.card_pos.mpr (h.2.1 R hR)
  have hLsmall : 3*L.card ≤ 2*(n*n) := by
    by_contra hnL
    have hLin : L ∈ big := Finset.mem_filter.mpr ⟨hL, by omega⟩
    have hle := hmin L hLin
    omega
  have hRsmall : 3*R.card ≤ 2*(n*n) := by
    by_contra hnR
    have hRin : R ∈ big := Finset.mem_filter.mpr ⟨hR, by omega⟩
    have hle := hmin R hRin
    omega
  by_cases hh : n*n ≤ 3*L.card
  · exact ⟨L,hL,hh,hLsmall⟩
  · exact ⟨R,hR,by omega,hRsmall⟩

theorem adjacent_difference (f : Nat → Prop) {l r : Nat} (hlr : l ≤ r)
    (hd : ¬ (f l ↔ f r)) : ∃ j, l ≤ j ∧ j < r ∧ ¬ (f j ↔ f (j+1)) := by
  classical
  by_contra H
  have heq (j : Nat) (hl : l ≤ j) (hr : j<r) : f j ↔ f (j+1) := by
    by_contra h
    exact H ⟨j,hl,hr,h⟩
  have hall : ∀ d, l+d ≤ r → (f l ↔ f (l+d)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      intro h
      exact (ih (by omega)).trans (heq (l+d) (by omega) (by omega))
  have hfin := hall (r-l) (by omega)
  rw [show l+(r-l)=r by omega] at hfin
  exact hd hfin

theorem line_cross {n w : Nat} (f : Fin n → Prop) {i j : Fin n}
    (hwi : w ≤ i.val) (hwj : w ≤ j.val) (hi : f i) (hj : ¬ f j) :
    ∃ x y : Fin n, w ≤ x.val ∧ w ≤ y.val ∧
      (x.val+1 = y.val ∨ y.val+1 = x.val) ∧ f x ∧ ¬ f y := by
  classical
  let g := fun d : Nat => if hd : d < n then f ⟨d,hd⟩ else False
  have hg (d : Fin n) : g d.val ↔ f d := by simp [g,d.isLt]
  have hgdiff : ¬ (g i.val ↔ g j.val) := fun h => hj ((hg j).mp (h.mp ((hg i).mpr hi)))
  have hr : ∃ u, w ≤ u ∧ u+1 < n ∧ ¬ (g u ↔ g (u+1)) := by
    by_cases h : i.val ≤ j.val
    · obtain ⟨u,h1,h2,h3⟩ := adjacent_difference g h hgdiff
      exact ⟨u,by omega,by have := j.isLt; omega,h3⟩
    · obtain ⟨u,h1,h2,h3⟩ := adjacent_difference g (by omega : j.val ≤ i.val)
        (fun h' => hgdiff h'.symm)
      exact ⟨u,by omega,by have := i.isLt; omega,h3⟩
  obtain ⟨u,hu,hu',hc⟩ := hr
  let x : Fin n := ⟨u,by omega⟩
  let y : Fin n := ⟨u+1,hu'⟩
  have hd : ¬ (f x ↔ f y) := fun h => hc ((hg x).trans (h.trans (hg y).symm))
  by_cases hx : f x
  · exact ⟨x,y,hu,by dsimp [y]; omega,Or.inl rfl,hx,fun hy => hd ⟨fun _=>hy,fun _=>hx⟩⟩
  · have hy : f y := by by_contra hy; exact hd ⟨fun h=>(hx h).elim,fun h=>(hy h).elim⟩
    exact ⟨y,x,by dsimp [y]; omega,hu,Or.inr rfl,hy,hx⟩

structure Crossings (n k w : Nat) (S : Finset (V n)) where
  left : Fin k → V n
  right : Fin k → V n
  injectLeft : Function.Injective left
  injectRight : Function.Injective right
  leftIn : ∀ i, left i ∈ S
  rightOut : ∀ i, right i ∉ S
  leftBelow : ∀ i, w ≤ (left i).1.val
  rightBelow : ∀ i, w ≤ (right i).1.val
  leftIndependent : ∀ i j, ¬ grid (left i) (left j)
  cross : ∀ i j, grid (left i) (right j) ↔ i=j

theorem separated_index {k : Nat} (coord : Fin k → Nat)
    (sep : ∀ i j, i ≠ j → coord i+1 < coord j ∨ coord j+1 < coord i) (i j : Fin k)
    (h1 : coord i ≤ coord j+1) (h2 : coord j ≤ coord i+1) : i=j := by
  by_contra h
  have := sep i j h
  omega

def buildCrossings {n k w : Nat} {S : Finset (V n)}
    (left right : Fin k → V n)
    (coord : V n → Nat) (index : Fin k → Nat)
    (close : ∀ {x y}, grid x y → coord x ≤ coord y+1 ∧ coord y ≤ coord x+1)
    (sep : ∀ i j, i ≠ j → index i+1 < index j ∨ index j+1 < index i)
    (same : ∀ i, coord (left i)=index i ∧ coord (right i)=index i)
    (props : ∀ i, left i ∈ S ∧ right i ∉ S ∧
      w ≤ (left i).1.val ∧ w ≤ (right i).1.val ∧ grid (left i) (right i)) :
    Crossings n k w S where
  left := left
  right := right
  injectLeft := by
    intro i j h
    have he : index i = index j := (same i).1.symm.trans ((congrArg coord h).trans (same j).1)
    exact separated_index index sep i j (by omega) (by omega)
  injectRight := by
    intro i j h
    have he : index i = index j := (same i).2.symm.trans ((congrArg coord h).trans (same j).2)
    exact separated_index index sep i j (by omega) (by omega)
  leftIn i := (props i).1
  rightOut i := (props i).2.1
  leftBelow i := (props i).2.2.1
  rightBelow i := (props i).2.2.2.1
  leftIndependent i j := by
    intro h
    obtain ⟨h1,h2⟩ := close h
    rw [(same i).1, (same j).1] at h1 h2
    obtain rfl := separated_index index sep i j h1 h2
    exact not_grid_self _ h
  cross i j := by
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := close h
      rw [(same i).1, (same j).2] at h1 h2
      exact separated_index index sep i j h1 h2
    · rintro rfl
      exact (props i).2.2.2.2

noncomputable def topRows (n w : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < w

theorem topRows_bound (n w : Nat) : (topRows n w).card ≤ w := by
  classical
  have hs : (topRows n w).image Fin.val ⊆ Finset.range w := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    simpa [topRows] using hi
  have hc := Finset.card_le_card hs
  rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hc

noncomputable def mixedRows {n : Nat} (w : Nat) (S : Finset (V n)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => w ≤ i.val ∧
     (∃ j : Fin n, (i,j) ∈ S) ∧ (∃ j : Fin n, (i,j) ∉ S)

theorem mem_mixed {n w : Nat} {S : Finset (V n)} {i : Fin n} :
    i ∈ mixedRows w S ↔ w ≤ i.val ∧
     (∃ j : Fin n, (i,j) ∈ S) ∧ (∃ j : Fin n, (i,j) ∉ S) := by
  classical
  simp [mixedRows]

theorem sameParity_subset {n k : Nat} (M : Finset (Fin n)) (h : 2*k ≤ M.card) :
    ∃ C ⊆ M, C.card=k ∧ ∃ p : Nat, ∀ i ∈ C, i.val % 2=p := by
  classical
  let E := M.filter (fun i => i.val % 2=0)
  let O := M.filter (fun i => ¬ i.val % 2=0)
  have hsum : E.card+O.card = M.card := by
    simpa [E,O] using Finset.card_filter_add_card_filter_not (s := M) (fun i => i.val % 2=0)
  by_cases he : k ≤ E.card
  · obtain ⟨C,hC,hc⟩ := Finset.exists_subset_card_eq he
    refine ⟨C, hC.trans (Finset.filter_subset _ _),hc,0,?_⟩
    intro i hi
    have := hC hi
    simp only [E,Finset.mem_filter] at this
    exact this.2
  · have ho : k ≤ O.card := by omega
    obtain ⟨C,hC,hc⟩ := Finset.exists_subset_card_eq ho
    refine ⟨C, hC.trans (Finset.filter_subset _ _),hc,1,?_⟩
    intro i hi
    have := hC hi
    simp only [O,Finset.mem_filter] at this
    omega

theorem crossing_exists {n k w : Nat} (hn : 0 < n) (hnc : 2*k ≤ n)
    (hw : 3*(w+2*k) < n) {S : Finset (V n)} (hs : n*n ≤ 3*S.card)
    (hp : 3*S.card ≤ 2*(n*n)) : Nonempty (Crossings n k w S) := by
  classical
  let M := mixedRows w S
  by_cases hM : 2*k ≤ M.card
  · obtain ⟨C,hC,hsize,p,hpar⟩ := sameParity_subset M hM
    let enum : Fin k ≃ C := (C.equivFinOfCardEq hsize).symm
    let row := fun i => (enum i).val
    have hrow (i : Fin k) := mem_mixed.mp (hC (enum i).property)
    have hwitness (i : Fin k) : ∃ x y : Fin n,
        (x.val+1=y.val ∨ y.val+1=x.val) ∧ (row i,x) ∈ S ∧ (row i,y) ∉ S := by
      obtain ⟨u,hu⟩ := (hrow i).2.1
      obtain ⟨v,hv⟩ := (hrow i).2.2
      obtain ⟨x,y,_,_,hxy,hx,hy⟩ := line_cross (fun j => (row i,j) ∈ S)
        (w:=0) (Nat.zero_le _) (Nat.zero_le _) hu hv
      exact ⟨x,y,hxy,hx,hy⟩
    choose x y hxy using hwitness
    refine ⟨buildCrossings (fun i => (row i,x i)) (fun i => (row i,y i))
      (fun v => v.1.val) (fun i => (row i).val) (fun h => grid_rows h) ?_
      (fun _ => ⟨rfl,rfl⟩) ?_⟩
    · intro i j hne
      have hne' : (row i).val ≠ (row j).val := fun he =>
        hne (enum.injective (Subtype.ext (Fin.ext he)))
      have hp1 := hpar _ (enum i).property
      have hp2 := hpar _ (enum j).property
      change (row i).val % 2 = p at hp1
      change (row j).val % 2 = p at hp2
      omega
    · intro i
      refine ⟨(hxy i).2.1,(hxy i).2.2,(hrow i).1,(hrow i).1,?_⟩
      exact grid_iff.mpr ((hxy i).1.imp (fun h => Or.inr ⟨h,rfl⟩) (fun h => Or.inr ⟨h,rfl⟩))
  · have hbig : 3*((topRows n w).card+M.card)*n < n*n := by
      have htop := topRows_bound n w
      have hh : 3*((topRows n w).card+M.card) < n := by omega
      exact Nat.mul_lt_mul_of_pos_right hh hn
    have hall : ∃ l : Fin n, w ≤ l.val ∧ ∀ j : Fin n, (l,j) ∈ S := by
      by_contra h
      have hsub : S ⊆ (topRows n w ∪ M) ×ˢ (Finset.univ : Finset (Fin n)) := by
        rintro ⟨i,j⟩ hi
        by_cases htop : i.val < w
        · exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (by simpa [topRows] using htop),
              Finset.mem_univ _⟩
        · have hiw := Nat.le_of_not_gt htop
          have hsome : ∃ j' : Fin n, (i,j') ∉ S := by
            by_contra hnone
            push Not at hnone
            exact h ⟨i,hiw,hnone⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ (mem_mixed.mpr ⟨hiw,⟨j,hi⟩,hsome⟩),
            Finset.mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      have hle := Nat.mul_le_mul_right n (Finset.card_union_le (topRows n w) M)
      have hmul := Nat.mul_le_mul_left 3 (hcard.trans hle)
      rw [← Nat.mul_assoc] at hmul
      omega
    have hnone : ∃ l : Fin n, w ≤ l.val ∧ ∀ j : Fin n, (l,j) ∉ S := by
      by_contra h
      have hsub : Sᶜ ⊆ (topRows n w ∪ M) ×ˢ (Finset.univ : Finset (Fin n)) := by
        rintro ⟨i,j⟩ hi
        have hi' : (i,j) ∉ S := Finset.mem_compl.mp hi
        by_cases htop : i.val < w
        · exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (by simpa [topRows] using htop),
              Finset.mem_univ _⟩
        · have hiw := Nat.le_of_not_gt htop
          have hsome : ∃ j' : Fin n, (i,j') ∈ S := by
            by_contra hnone
            push Not at hnone
            exact h ⟨i,hiw,hnone⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_union_right _ (mem_mixed.mpr ⟨hiw,hsome,⟨j,hi'⟩⟩),
            Finset.mem_univ _⟩
      have hcomp := Finset.card_compl_add_card S
      have ht : Fintype.card (V n) = n*n := by simp
      rw [ht] at hcomp
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hcard
      have hle := Nat.mul_le_mul_right n (Finset.card_union_le (topRows n w) M)
      have hmul := Nat.mul_le_mul_left 3 (hcard.trans hle)
      rw [← Nat.mul_assoc] at hmul
      omega
    obtain ⟨l,hl,hlall⟩ := hall
    obtain ⟨r,hr,hrempty⟩ := hnone
    let col (i : Fin k) : Fin n := ⟨2*i.val,by have := i.isLt; omega⟩
    have hline (i : Fin k) :
        ∃ x y : Fin n, w ≤ x.val ∧ w ≤ y.val ∧
          (x.val+1=y.val ∨ y.val+1=x.val) ∧ (x,col i) ∈ S ∧ (y,col i) ∉ S :=
      line_cross (fun j => (j,col i) ∈ S) hl hr (hlall _) (hrempty _)
    choose x y hx using hline
    refine ⟨buildCrossings (fun i => (x i,col i)) (fun i => (y i,col i))
      (fun v => v.2.val) (fun i => (col i).val) (fun h => grid_cols h) ?_
      (fun _ => ⟨rfl,rfl⟩) ?_⟩
    · intro i j hne
      have hn' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      dsimp [col]
      omega
    · intro i
      obtain ⟨hxb,hyb,hxy,hin,hout⟩ := hx i
      exact ⟨hin,hout,hxb,hyb,
        grid_iff.mpr (hxy.imp (fun h=>Or.inl ⟨h,rfl⟩) (fun h=>Or.inl ⟨h,rfl⟩))⟩

theorem edges_map {n m : Nat} (f : V n ↪ V m)
    (hf : ∀ x y, step (f x) (f y) ↔ step x y) (P : Finset (V n)) :
    edges (P.map f) = edges P := by
  classical
  let F : (V n × V n) ↪ (V m × V m) :=
    ⟨fun p => (f p.1,f p.2), by
      intro x y h
      exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))⟩
  have he : arcs (P.map f) (P.map f) = (arcs P P).map F := by
    ext p
    constructor
    · intro hp
      obtain ⟨ha,hb,hs⟩ := mem_arcs.mp hp
      obtain ⟨x,hx,hxf⟩ := Finset.mem_map.mp ha
      obtain ⟨y,hy,hyf⟩ := Finset.mem_map.mp hb
      exact Finset.mem_map.mpr ⟨(x,y),mem_arcs.mpr ⟨hx,hy,(hf x y).mp
        (by simpa [hxf,hyf] using hs)⟩,Prod.ext hxf hyf⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨hx,hy,hs⟩ := mem_arcs.mp hq
      exact mem_arcs.mpr ⟨Finset.mem_map.mpr ⟨q.1,hx,rfl⟩, Finset.mem_map.mpr ⟨q.2,hy,rfl⟩,
        (hf q.1 q.2).mpr hs⟩
  rw [edges, he, Finset.card_map, edges]

theorem separated_parts {n : Nat} {ι : Type} (U : Finset ι) (P : ι → Finset (V n))
    (hsep : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, ¬ grid x y) :
    (U.biUnion P).card = ∑ i ∈ U, (P i).card ∧
    edges (U.biUnion P) = ∑ i ∈ U, edges (P i) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.card_empty, Finset.sum_empty, true_and]
    exact edges_zero_independent (by simp)
  | @insert a U ha ih =>
    have hd : Disjoint (P a) (U.biUnion P) := by
      rw [Finset.disjoint_left]
      intro x hxA hxU
      obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hxU
      have hn : a ≠ j := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.mp (hsep a j hn) hxA hxj
    have hc : ∀ x ∈ P a, ∀ y ∈ U.biUnion P, ¬ grid x y := by
      intro x hx y hy
      obtain ⟨j,hj,hyj⟩ := Finset.mem_biUnion.mp hy
      exact hcross a j (fun h => ha (h ▸ hj)) x hx y hyj
    rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hd, edges_union_no_cross hd hc,
      Finset.sum_insert ha, Finset.sum_insert ha, ih.1, ih.2]
    exact ⟨rfl,rfl⟩

def patch (j : Nat) : Finset (V 3) :=
  match j with
  | 0 => ∅
  | 1 => {(0,0),(0,1)}
  | 2 => {(0,0),(0,1),(0,2)}
  | 3 => {(0,0),(0,1),(0,2),(1,0)}
  | 4 => {(0,0),(0,1),(1,0),(1,1)}
  | 5 => {(0,0),(0,1),(0,2),(1,0),(1,1)}
  | 6 => {(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)}
  | 7 => {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2)}
  | 8 => {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0)}
  | 9 => {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,2)}
  | 10 => {(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)}
  | _ => Finset.univ

def residualPatch (r : Nat) (j : Fin 2) : Finset (V 3) :=
  if j = 0 then patch (min 10 r) else patch (if r=11 then 1 else 0)

theorem patch_full :
    (Finset.univ : Finset (V 3)).card = 9 ∧ edges (Finset.univ : Finset (V 3)) = 12 := by
  decide +kernel

theorem patch_residual (r : Fin 12) :
    (∑ j : Fin 2, edges (residualPatch r.val j)) = r.val ∧
    4*(∑ j : Fin 2, (residualPatch r.val j).card) ≤ 3*r.val+8 := by
  have h : ∀ r : Fin 12,
      (∑ j : Fin 2, edges (residualPatch r.val j)) = r.val ∧
      4*(∑ j : Fin 2, (residualPatch r.val j).card) ≤ 3*r.val+8 := by decide +kernel
  exact h r

abbrev TileIndex (a : Nat) := Fin ((a/4)*a)

def tilePos {a : Nat} (i : TileIndex a) : Fin (a/4) × Fin a :=
  finProdFinEquiv.symm i

def tileAt {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) : V 3 ↪ V n where
  toFun x :=
    (⟨4*(tilePos i).1.val+x.1.val, by
      have h1 := (tilePos i).1.isLt
      have h2 := x.1.isLt
      omega⟩,
     ⟨4*(tilePos i).2.val+x.2.val, by
      have h1 := (tilePos i).2.isLt
      have h2 := x.2.isLt
      omega⟩)
  inj' := by
    intro x y h
    have h1 := congrArg (fun z : V n => z.1.val) h
    have h2 := congrArg (fun z : V n => z.2.val) h
    apply Prod.ext <;> apply Fin.ext <;> dsimp at h1 h2 <;> omega

theorem tile_rows {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) (x : V 3) :
    (tileAt hn i x).1.val < a := by
  have h1 := (tilePos i).1.isLt
  have h2 := x.1.isLt
  change 4*(tilePos i).1.val+x.1.val < a
  omega

theorem tile_cols {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) (x : V 3) :
    (tileAt hn i x).2.val < 4*a := by
  have h1 := (tilePos i).2.isLt
  have h2 := x.2.isLt
  change 4*(tilePos i).2.val+x.2.val < 4*a
  omega

theorem tile_row {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) (x : V 3) :
    (tileAt hn i x).1.val = 4*(tilePos i).1.val+x.1.val := rfl

theorem tile_col {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) (x : V 3) :
    (tileAt hn i x).2.val = 4*(tilePos i).2.val+x.2.val := rfl

theorem tile_step {n a : Nat} (hn : 16*a ≤ n) (i : TileIndex a) (x y : V 3) :
    step (tileAt hn i x) (tileAt hn i y) ↔ step x y := by
  simp only [step, Fin.ext_iff, tile_row, tile_col]
  omega

theorem close_tile_index {n a : Nat} (hn : 16*a ≤ n) (i j : TileIndex a) (x y : V 3)
    (hr1 : (tileAt hn i x).1.val ≤ (tileAt hn j y).1.val+1)
    (hr2 : (tileAt hn j y).1.val ≤ (tileAt hn i x).1.val+1)
    (hc1 : (tileAt hn i x).2.val ≤ (tileAt hn j y).2.val+1)
    (hc2 : (tileAt hn j y).2.val ≤ (tileAt hn i x).2.val+1) :
    i = j := by
  have xr := x.1.isLt
  have yr := y.1.isLt
  have xc := x.2.isLt
  have yc := y.2.isLt
  simp only [tile_row,tile_col] at hr1 hr2 hc1 hc2
  apply (finProdFinEquiv.symm : TileIndex a ≃ Fin (a/4) × Fin a).injective
  change tilePos i = tilePos j
  apply Prod.ext <;> apply Fin.ext <;> omega

def fillAt {n a : Nat} (ha : 1 ≤ a) (hn : 16*a ≤ n) : V a ↪ V n where
  toFun x :=
    (⟨2*x.1.val, by have := x.1.isLt; omega⟩,
     ⟨4*a+2+2*x.2.val, by have := x.2.isLt; omega⟩)
  inj' := by
    intro x y h
    have h1 := congrArg (fun z : V n => z.1.val) h
    have h2 := congrArg (fun z : V n => z.2.val) h
    apply Prod.ext <;> apply Fin.ext <;> dsimp at h1 h2 <;> omega

theorem filler_row {n a : Nat} (ha : 1 ≤ a) (hn : 16*a ≤ n) (x : V a) :
    (fillAt ha hn x).1.val = 2*x.1.val := rfl

theorem filler_col {n a : Nat} (ha : 1 ≤ a) (hn : 16*a ≤ n) (x : V a) :
    (fillAt ha hn x).2.val = 4*a+2+2*x.2.val := rfl

theorem filler_independent {n a : Nat} (ha : 1 ≤ a) (hn : 16*a ≤ n) (x y : V a) :
    ¬ grid (fillAt ha hn x) (fillAt ha hn y) := by
  simp only [grid_iff, step, filler_row, filler_col]
  omega

theorem padding_exists {n s r h : Nat} (hs : 32 ≤ s) (hsn : s ≤ (n/16)^2)
    (hr : r ≤ s/8) (hh : h < s) :
    ∃ P : Finset (V n), P.card = s-r-1 ∧ edges P = h ∧
      ∀ x ∈ P, x.1.val < 2*(n/16) := by
  classical
  let a := n/16
  have hsa : s ≤ a*a := by simpa [pow_two,a] using hsn
  have ha6 : 6 ≤ a := by
    by_contra hbad
    have hmul := Nat.mul_le_mul (show a≤5 by omega) (show a≤5 by omega)
    omega
  have ha1 : 1 ≤ a := by omega
  have han : 16*a ≤ n := by dsimp [a]; omega
  let cap := (a/4)*a
  let q := h/12
  let r₀ := h % 12
  have hcap : 6 ≤ cap := by
    calc
      6 ≤ a := ha6
      _ ≤ (a/4)*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ a/4 by omega)
  have hcap2 : a*a ≤ 8*cap := by
    calc
      a*a ≤ (8*(a/4))*a := Nat.mul_le_mul_right a (by omega)
      _ = 8*cap := by simp [cap,Nat.mul_assoc]
  have hq : q+2 ≤ cap := by
    dsimp [q]
    omega
  let I := Fin q ⊕ Fin 2
  let which : I → TileIndex a := fun i => i.elim
    (fun u => ⟨u.val,by have := u.isLt; change u.val < cap; omega⟩)
    (fun u => ⟨q+u.val,by have := u.isLt; change q+u.val < cap; omega⟩)
  have hWhich : Function.Injective which := by
    intro i j he
    have hev := congrArg Fin.val he
    rcases i with u|u <;> rcases j with v|v <;> dsimp [which] at hev
    · exact congrArg Sum.inl (Fin.ext hev)
    · have := u.isLt; omega
    · have := v.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let localPatch : I → Finset (V 3) := Sum.elim (fun _ => Finset.univ) (residualPatch r₀)
  let part : I → Finset (V n) := fun i => (localPatch i).map (tileAt han (which i))
  let dense : Finset (V n) := Finset.univ.biUnion part
  have hp (i : I) (x : V n) (hx : x ∈ part i) :
      ∃ y, tileAt han (which i) y = x := by
    obtain ⟨y,_,hy⟩ := Finset.mem_map.mp hx
    exact ⟨y,hy⟩
  have hs₁ : ∀ i j : I, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x,hx⟩ := hp i v hv
    obtain ⟨y,hy⟩ := hp j v hv'
    have hr : tileAt han (which i) x = tileAt han (which j) y := hx.trans hy.symm
    apply hne
    apply hWhich
    exact close_tile_index han (which i) (which j) x y (by rw [hr]; omega) (by rw [hr]; omega)
      (by rw [hr]; omega) (by rw [hr]; omega)
  have hs₂ : ∀ i j : I, i ≠ j → ∀ x ∈ part i, ∀ y ∈ part j, ¬ grid x y := by
    intro i j hne x hx y hy hg
    obtain ⟨v,rfl⟩ := hp i x hx
    obtain ⟨u,rfl⟩ := hp j y hy
    obtain ⟨h1,h2⟩ := grid_rows hg
    obtain ⟨h3,h4⟩ := grid_cols hg
    exact hne (hWhich (close_tile_index han _ _ _ _ h1 h2 h3 h4))
  obtain ⟨hdc,hde⟩ := separated_parts (Finset.univ : Finset I) part hs₁ hs₂
  have hcard : dense.card = 9*q+∑ j : Fin 2, (residualPatch r₀ j).card := by
    rw [show dense.card = ∑ i : I, (part i).card from hdc]
    simp [I,Fintype.sum_sum_type, part,localPatch,patch_full.1,Nat.mul_comm]
  have he : edges dense = 12*q+∑ j : Fin 2, edges (residualPatch r₀ j) := by
    rw [show edges dense = ∑ i : I, edges (part i) from hde]
    simp [I,Fintype.sum_sum_type, part,localPatch,edges_map,tile_step,patch_full.2,Nat.mul_comm]
  have hr₀ : r₀ < 12 := by dsimp [r₀]; omega
  have hres : (∑ j : Fin 2, edges (residualPatch r₀ j)) = r₀ ∧
      4*(∑ j : Fin 2, (residualPatch r₀ j).card) ≤ 3*r₀+8 := patch_residual ⟨r₀,hr₀⟩
  have hnum : 12*q+r₀=h := by dsimp [q,r₀]; omega
  have hdeq : edges dense = h := by rw [he,hres.1,hnum]
  have hdBound : dense.card ≤ s-r-1 := by
    have hrs : 8*r ≤ s := by omega
    omega
  let pool : Finset (V n) := Finset.univ.map (fillAt ha1 han)
  have hpool : pool.card = a*a := by simp [pool]
  have hneed : s-r-1-dense.card ≤ pool.card := by omega
  obtain ⟨Q,hQ,hQc⟩ := Finset.exists_subset_card_eq hneed
  have hhQ (x : V n) (hx : x ∈ Q) : ∃ u : V a, fillAt ha1 han u = x := by
    obtain ⟨u,_,hu⟩ := Finset.mem_map.mp (hQ hx)
    exact ⟨u,hu⟩
  have hdense (x : V n) (hx : x ∈ dense) :
      x.1.val < a ∧ x.2.val < 4*a := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨y,rfl⟩ := hp i x hi
    exact ⟨tile_rows han _ _,tile_cols han _ _⟩
  have hdQ (x : V n) (hx : x ∈ Q) : x.1.val < 2*a ∧ 4*a+2 ≤ x.2.val := by
    obtain ⟨y,rfl⟩ := hhQ x hx
    have hy := y.1.isLt
    change 2*y.1.val < 2*a ∧ 4*a+2 ≤ 4*a+2+2*y.2.val
    omega
  have hd : Disjoint dense Q := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (hdense x hx).2
    have h2 := (hdQ x hy).2
    omega
  have hnCross : ∀ x ∈ dense, ∀ y ∈ Q, ¬ grid x y := by
    intro x hx y hy hg
    have h1 := (hdense x hx).2
    have h2 := (hdQ y hy).2
    have h3 := (grid_cols hg).2
    omega
  have hQ0 : edges Q = 0 := by
    apply edges_zero_independent
    intro x hx y hy
    obtain ⟨u,rfl⟩ := hhQ x hx
    obtain ⟨v,rfl⟩ := hhQ y hy
    exact filler_independent ha1 han _ _
  refine ⟨dense ∪ Q,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd,hQc]
    omega
  · simp [edges_union_no_cross hd hnCross,hdeq,hQ0]
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · have hhx := (hdense x h).1
      change x.1.val < 2*a
      omega
    · exact (hdQ x h).1

theorem edges_singleton {n : Nat} (x : V n) : edges ({x} : Finset (V n)) = 0 := by
  apply edges_zero_independent
  simp [not_grid_self]

theorem arcs_into {n : Nat} (A : Finset (V n)) (y : V n) :
    (arcs A {y}).card = (A.filter (fun x => step x y)).card := by
  classical
  let f : V n ↪ V n × V n := ⟨fun x => (x,y),by intro x x' h; exact congrArg Prod.fst h⟩
  have heq : arcs A {y} = (A.filter (fun x => step x y)).map f := by
    ext e
    simp only [mem_arcs, Finset.mem_singleton, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨e.1,⟨h1,h2 ▸ h3⟩,Prod.ext rfl h2.symm⟩
    · rintro ⟨x,⟨h1,h2⟩,rfl⟩
      exact ⟨h1,rfl,h2⟩
  rw [heq,Finset.card_map]

theorem arcs_out_of {n : Nat} (A : Finset (V n)) (y : V n) :
    (arcs {y} A).card = (A.filter (fun x => step y x)).card := by
  classical
  let f : V n ↪ V n × V n := ⟨fun x => (y,x),by intro x x' h; exact congrArg Prod.snd h⟩
  have heq : arcs {y} A = (A.filter (fun x => step y x)).map f := by
    ext e
    simp only [mem_arcs, Finset.mem_singleton, Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨e.2,⟨h2,h1 ▸ h3⟩,Prod.ext h1.symm rfl⟩
    · rintro ⟨x,⟨h1,h2⟩,rfl⟩
      exact ⟨rfl,h1,h2⟩
  rw [heq,Finset.card_map]

theorem add_vertex_edges {n : Nat} {A : Finset (V n)} {y : V n} (hy : y ∉ A) :
    edges (A ∪ {y}) = edges A + (A.filter (fun x => grid x y)).card := by
  classical
  have hd : Disjoint A ({y} : Finset (V n)) := by simp [hy]
  rw [edges_union hd,edges_singleton,Nat.add_zero,arcs_into,arcs_out_of]
  congr 1
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp [grid_iff]
    tauto
  · rw [Finset.disjoint_left]
    intro x hx hx'
    exact step_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

structure MembershipQueries (n k r b : Nat) (S : Finset (V n)) where
  leftInput : Finset (Fin k) → Finset (V n)
  rightInput : Fin k → Finset (V n)
  leftSub : ∀ I, leftInput I ⊆ S
  rightDisjoint : ∀ j, Disjoint S (rightInput j)
  correct : ∀ I, I.card = r → ∀ j, accepts b (leftInput I ∪ rightInput j) ↔ j ∈ I

theorem make_queries {n k w s r b : Nat} {S : Finset (V n)} (C : Crossings n k w S)
    {P : Finset (V n)} (hs : 32 ≤ s) (hr : r ≤ s/8) (hb : b ≤ s*(s+1)/2)
    (pc : P.card = s-r-1) (pe : edges P = s*(s+1)/2-b)
    (hP : ∀ x ∈ P, x.1.val+1 < w) :
    Nonempty (MembershipQueries n k r b S) := by
  classical
  let embed : Fin k ↪ V n := ⟨C.left,C.injectLeft⟩
  let A := fun I : Finset (Fin k) => I.map embed
  let X := fun I => (P ∩ S) ∪ A I
  let Y := fun j => (P \ S) ∪ {C.right j}
  have hA (I : Finset (Fin k)) : A I ⊆ S := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    exact C.leftIn i
  have hX (I : Finset (Fin k)) : X I ⊆ S :=
    Finset.union_subset Finset.inter_subset_right (hA I)
  have hY (j : Fin k) : Disjoint S (Y j) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    rcases Finset.mem_union.mp hv' with hm|hm
    · exact (Finset.mem_sdiff.mp hm).2 hv
    · rw [Finset.mem_singleton.mp hm] at hv
      exact C.rightOut _ hv
  refine ⟨⟨X,Y,hX,hY,?_⟩⟩
  intro I hI j
  have allSet : X I ∪ Y j = P ∪ (A I ∪ {C.right j}) := by
    ext v
    simp [X,Y]
    tauto
  have hOut : C.right j ∉ A I := fun h => C.rightOut j (hA I h)
  have hAOut : Disjoint (A I) ({C.right j} : Finset _) := by simp [hOut]
  have hbelow (v : V n) (hv : v ∈ A I ∪ {C.right j}) : w ≤ v.1.val := by
    rcases Finset.mem_union.mp hv with h|h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      exact C.leftBelow i
    · rw [Finset.mem_singleton.mp h]
      exact C.rightBelow j
  have hDis : Disjoint P (A I ∪ {C.right j}) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    have h1 := hP v hv
    have h2 := hbelow _ hv'
    omega
  have hNo : ∀ x ∈ P, ∀ y ∈ A I ∪ {C.right j}, ¬ grid x y := by
    intro x hx y hy hg
    have h1 := hP x hx
    have h2 := hbelow _ hy
    have h3 := (grid_rows hg).2
    omega
  have hcard : (P ∪ (A I ∪ {C.right j})).card = s := by
    rw [Finset.card_union_of_disjoint hDis,Finset.card_union_of_disjoint hAOut,
      Finset.card_singleton,pc,show (A I).card = I.card from Finset.card_map _,hI]
    omega
  have hA0 : edges (A I) = 0 := by
    apply edges_zero_independent
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
    exact C.leftIndependent i j
  have hfilter :
      ((A I).filter (fun x => grid x (C.right j))).card = if j∈I then 1 else 0 := by
    have hmem (v : V n) : v ∈ (A I).filter (fun x => grid x (C.right j)) ↔
        v=C.left j ∧ j ∈ I := by
      constructor
      · intro hv
        obtain ⟨ha,hg⟩ := Finset.mem_filter.mp hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
        have hj := (C.cross i j).mp hg
        subst i
        exact ⟨rfl,hi⟩
      · rintro ⟨rfl,hj⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j,hj,rfl⟩,(C.cross j j).mpr rfl⟩
    by_cases hj : j∈I
    · have hh : (A I).filter (fun x => grid x (C.right j)) = {C.left j} := by
        ext v
        simp [hmem,hj]
      simp [hh,hj]
    · have hh : (A I).filter (fun x => grid x (C.right j)) = ∅ := by
        ext v
        simp [hmem,hj]
      simp [hh,hj]
  rw [allSet,accept_iff,hcard,edges_union_no_cross hDis hNo,add_vertex_edges hOut,hA0,pe,hfilter]
  have heq : s.choose 2+s = s*(s+1)/2 := (choose_next s).symm.trans (choose_product s)
  by_cases hj : j∈I <;> simp [hj] <;> omega

theorem fiber_large {k H : Nat} (hk : 0 < k) (hH : 0 < H) (f : Fin k → Fin H) :
    ∃ u : Fin H, (k+H-1)/H ≤ ((Finset.univ : Finset (Fin k)).filter (fun j => f j=u)).card := by
  classical
  let g := (k+H-1)/H
  have hg : 1 ≤ g := (Nat.le_div_iff_mul_le hH).mpr (by omega)
  have hdiv : H*g ≤ k+H-1 := Nat.mul_div_le _ _
  have heq : H*(g-1)+H=H*g := calc
    _ = H*(g-1+1) := by rw [Nat.mul_add,Nat.mul_one]
    _ = H*g := by rw [show g-1+1=g by omega]
  by_contra h
  have hbound (u : Fin H) :
      ((Finset.univ : Finset (Fin k)).filter (fun j => f j=u)).card ≤ g-1 := by
    by_contra nh
    apply h
    exact ⟨u, by change g ≤ _; omega⟩
  have hsum : k = ∑ u : Fin H, ((Finset.univ : Finset (Fin k)).filter (fun j => f j=u)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise (f := f)
      (s := Finset.univ) (t := Finset.univ) (by simp)
  have hle : k ≤ H*(g-1) := calc
    k = _ := hsum
    _ ≤ ∑ _ : Fin H, (g-1) := Finset.sum_le_sum (fun u _ => hbound u)
    _ = _ := by simp
  omega

noncomputable def allowed (k r g : Nat) : Finset Nat :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  (Finset.range (g+1)).filter (fun i => i ≤ r ∧ r ≤ i+(k-g))

theorem mem_allowed {k r g i : Nat} :
    i ∈ allowed k r g ↔ i ≤ g ∧ i ≤ r ∧ r ≤ i+(k-g) := by
  simp only [allowed,Finset.mem_filter,Finset.mem_range]
  omega

noncomputable def patterns {k : Nat} (F : Finset (Fin k)) (r : Nat) :
    Finset (Finset (Fin k)) := by
  classical
  exact (allowed k r F.card).biUnion (fun i => F.powersetCard i)

theorem patterns_card {k : Nat} (F : Finset (Fin k)) (r : Nat) :
    (patterns F r).card = ∑ i ∈ allowed k r F.card, F.card.choose i := by
  classical
  have hd : (allowed k r F.card : Set Nat).PairwiseDisjoint (fun i => F.powersetCard i) := by
    intro i _ j _ hn
    change Disjoint (F.powersetCard i) (F.powersetCard j)
    rw [Finset.disjoint_left]
    intro A hi hj
    exact hn ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  rw [patterns,Finset.card_biUnion hd]
  simp only [Finset.card_powersetCard]

theorem extend_pattern {k r : Nat} {F Z : Finset (Fin k)} (hZ : Z ∈ patterns F r) :
    ∃ I : Finset (Fin k), I.card=r ∧ I ∩ F = Z := by
  classical
  obtain ⟨i,hi,hZ'⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨hZF,hzi⟩ := Finset.mem_powersetCard.mp hZ'
  obtain ⟨_,hir,hri⟩ := mem_allowed.mp hi
  have hFc : (Fᶜ : Finset (Fin k)).card = k-F.card := by simp [Finset.card_compl]
  have hneed : r-Z.card ≤ (Fᶜ : Finset (Fin k)).card := by rw [hFc]; omega
  obtain ⟨G,hG,hGc⟩ := Finset.exists_subset_card_eq hneed
  have hd : Disjoint Z G := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_compl.mp (hG h2)) (hZF h1)
  refine ⟨Z∪G, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd,hGc]
    omega
  · ext u
    simp only [Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hu,hF⟩
      exact hu.elim id (fun h' => ((Finset.mem_compl.mp (hG h')) hF).elim)
    · exact fun h => ⟨Or.inl h,hZF h⟩

theorem query_count {n k r b H B : Nat} (hk : 0 < k) (hH : 0 < H)
    {S : Finset (V n)} (Q : MembershipQueries n k r b S)
    (hint : Finset (V n) → Finset (V n) → Fin H)
    (enc : Finset (V n) → Finset (V n) → Fin H → Fin B)
    (readout : Finset (V n) → Finset (V n) → Fin B → Prop)
    (correct : ∀ X Y, X ⊆ S → Disjoint S Y →
      (accepts b (X ∪ Y) ↔ readout S Y (enc S X (hint S Y)))) :
    let g := (k+H-1)/H
    (∑ i ∈ allowed k r g, g.choose i) ≤ B := by
  classical
  let fv := fun j => hint S (Q.rightInput j)
  obtain ⟨u,hu⟩ := fiber_large hk hH fv
  obtain ⟨F,hF,hFc⟩ := Finset.exists_subset_card_eq hu
  let chooseI : patterns F r → Finset (Fin k) :=
    fun z => Classical.choose (extend_pattern z.property)
  have choose_spec (z : patterns F r) : (chooseI z).card=r ∧ chooseI z ∩ F=z.val :=
    Classical.choose_spec (extend_pattern z.property)
  let msg : patterns F r → Fin B := fun z => enc S (Q.leftInput (chooseI z)) u
  have hM : Function.Injective msg := by
    intro x y hxy
    apply Subtype.ext
    ext j
    by_cases hj : j∈F
    · have hh : hint S (Q.rightInput j)=u := (Finset.mem_filter.mp (hF hj)).2
      have hLeft (z : patterns F r) :
          j∈z.val ↔ readout S (Q.rightInput j) (msg z) := by
        have hc := correct (Q.leftInput (chooseI z)) (Q.rightInput j)
          (Q.leftSub _) (Q.rightDisjoint j)
        rw [Q.correct _ (choose_spec z).1 j,hh] at hc
        rw [← (choose_spec z).2,Finset.mem_inter, and_iff_left hj]
        exact hc
      rw [hLeft x,hLeft y,hxy]
    · rw [← (choose_spec x).2,← (choose_spec y).2]
      simp [hj]
  have hcard := Fintype.card_le_of_injective msg hM
  rw [Fintype.card_fin,Fintype.card_coe,patterns_card,hFc] at hcard
  exact hcard

theorem lower {n s b H B : Nat} (hs : 32 ≤ s) (hsn : s ≤ (n/16)^2)
    (hb0 : s*(s-1)/2 < b) (hb : b ≤ s*(s+1)/2) (hH : 1 ≤ H)
    (hfit : Fits n b H B) :
    let k := n/12
    let r := min (s/8) (k/2)
    let g := (k+H-1)/H
    (∑ i ∈ allowed k r g, g.choose i) ≤ B := by
  classical
  let k := n/12
  let a := n/16
  let w := 2*a+1
  let r := min (s/8) (k/2)
  have ha : 6 ≤ a := by
    by_contra h
    have hmul := Nat.mul_le_mul (show a≤5 by omega) (show a≤5 by omega)
    have hsa : s ≤ a*a := by simpa [pow_two,a] using hsn
    omega
  have hn : 96 ≤ n := by dsimp [a] at ha; omega
  have hcut : 3*(w+2*k)<n := by dsimp [w,a,k]; omega
  have hr : r ≤ s/8 := Nat.min_le_left _ _
  have hk : 0 < k := by dsimp [k]; omega
  have hcost : s*(s+1)/2-b < s := by
    have h1 := choose_next s
    rw [choose_product,Nat.choose_two_right] at h1
    omega
  obtain ⟨cuts,hLegal,hint,enc,readout,hcorr⟩ := hfit
  obtain ⟨S,hS,hbal1,hbal2⟩ := balanced (show 2 ≤ n by omega) hLegal
  obtain ⟨C⟩ := crossing_exists (show 0 < n by omega) (show 2*k≤n by dsimp [k]; omega)
    hcut hbal1 hbal2
  obtain ⟨P,hPc,hPe,hP⟩ := padding_exists hs hsn hr hcost
  obtain ⟨Q⟩ := make_queries C hs hr hb hPc hPe (fun x hx => by have h := hP x hx; dsimp [w,a]; omega)
  exact query_count hk hH Q hint enc readout (hcorr S hS)

end PEqualNP.Outside.L_pcx_660

open PEqualNP.Outside.L_pcx_660 in
theorem PEqualNP.Outside.L_pcx_660 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n s b : ℕ, 32 ≤ s → s ≤ (n / 16)^2 →
  s*(s-1)/2 < b → b ≤ s*(s+1)/2 →
  let V := Fin n × Fin n
  let k := n/12
  let r := min (s/8) (k/2)
  let grid := fun x y : V => Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val = 1
  let E := (Finset.univ : Finset (Finset V)).filter
    (fun e => e.card = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, ¬ grid x y)
  let accept := fun A : Finset V => 1 + A.card + (E.filter (fun e => e ⊆ A)).card ≤ b
  let fits := fun (H B : ℕ) =>
    ∃ cuts : Finset (Finset V), Finset.univ ∈ cuts ∧
      (∀ S ∈ cuts, S.Nonempty) ∧
      (∀ S ∈ cuts, ∀ T ∈ cuts, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) ∧
      (∀ S ∈ cuts, 2 ≤ S.card →
        ∃ L ∈ cuts, ∃ R ∈ cuts, Disjoint L R ∧ L ∪ R = S) ∧
      ∃ (hint : Finset V → Finset V → Fin H)
        (encode : Finset V → Finset V → Fin H → Fin B)
        (readout : Finset V → Finset V → Fin B → Prop),
        ∀ S ∈ cuts, ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
          (accept (X ∪ Y) ↔ readout S Y (encode S X (hint S Y)))
  fits 1 (1 + (s+2)*(2*s+3)*((Finset.range (s+2)).sum (fun j => (2*n).choose j))) ∧
    ∀ H B : ℕ, 1 ≤ H → fits H B →
      let g := (k+H-1)/H
      ((Finset.range (g+1)).filter (fun i => i ≤ r ∧ r ≤ i + (k-g))).sum
        (fun i => g.choose i) ≤ B) := by
  intro n s b hs hsn hb0 hb
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [hn0] at hsn
    omega
  constructor
  · obtain ⟨cuts,⟨hroot,hne,hlam,hsplit⟩,hint,enc,readout,hcorr⟩ := upper hn hb
    refine ⟨cuts,hroot,hne,hlam,?_,hint,enc,readout,?_⟩
    · convert hsplit using 1
      congr!
    · intro S hS X Y hX hY
      have h := hcorr S hS X Y hX hY
      dsimp [accepts,farPairs,grid] at h
      convert h using 1
      congr!
  · intro H B hH hfit
    obtain ⟨cuts,hroot,hne,hlam,hsplit,hint,enc,readout,hcorr⟩ := hfit
    apply lower hs hsn hb0 hb hH
    refine ⟨cuts,⟨hroot,hne,hlam,?_⟩,hint,enc,readout,?_⟩
    · convert hsplit using 1
      congr!
    · intro S hS X Y hX hY
      have h := hcorr S hS X Y hX hY
      dsimp [accepts,farPairs,grid]
      convert h using 1
      congr!
