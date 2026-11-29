import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1666
abbrev S (p : Nat) := Finset (Fin p)
abbrev E (p t : Nat) := Finset (Fin p × Fin t)
def Hit {p} (G : E p p) (C : S p) := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
def Safe {p t} (A : E p t) (F : E t t) (Y : S p) (I : S t) := Hit F I ∧ ∀ e ∈ A, e.1 ∈ Y → e.2 ∈ I
def Fits {p t} (A : E p t) (F : E t t) (X : S p) (b : Nat) := ∃ C L : S p, ∃ I : S t, Hit F I ∧ (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum (fun _ => 1) + L.sum (fun _ => 1) + I.card ≤ (p-X.card)+b
def Far {p t} (q : Nat) (A : E p t) (F : E t t) (u : Nat) := ∃ (n : Nat) (G : E n n) (s : Fin p → Fin n) (w : Fin n → Nat) (b : Nat), ((∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=1) ∧ (∃ C I, Hit G C ∧ Hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b) ∧ ¬((∃ C, Hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b+u-1) ∨ ∃ C, Hit G C ∧ C.sum w+q ≤ b+u-1)
lemma fits_iff {p t} {A : E p t} {F : E t t} {X : S p} {b} : Fits A F X b ↔ ∃ Y I, Safe A F Y I ∧ (X \ Y).card + I.card ≤ b := by
  classical
  constructor
  · rintro ⟨C,L,I,hF,hL,hA,hb⟩
    refine ⟨Cᶜ,I,⟨hF, fun e he hm => (hA e he).resolve_left (Finset.mem_compl.mp hm)⟩, ?_⟩
    have hs : Xᶜ ∪ (X \ Cᶜ) ⊆ C ∪ L := by
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_union.mpr (hL i (Finset.mem_compl.mp h))
      · simpa using Or.inl (show i ∈ C by simpa using (Finset.mem_sdiff.mp h).2) (b := i ∈ L)
    have hd : Disjoint Xᶜ (X \ Cᶜ) := Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h (Finset.mem_sdiff.mp h').1
    have H := (Finset.card_le_card hs).trans (Finset.card_union_le C L)
    rw [Finset.card_union_of_disjoint hd, Finset.card_compl] at H
    simp only [Fintype.card_fin] at H
    simp at hb
    omega
  · rintro ⟨Y,I,⟨hF,hA⟩,hb⟩
    refine ⟨Xᶜ ∪ (X \ Y),∅,I,hF,fun i hi => Or.inl (Finset.mem_union_left _ (Finset.mem_compl.mpr hi)), ?_, ?_⟩
    · intro e he
      by_cases hy : e.1 ∈ Y
      · exact Or.inr (hA e he hy)
      · left; by_cases hx : e.1 ∈ X <;> simp [hx,hy]
    · have hd : Disjoint Xᶜ (X \ Y) := Finset.disjoint_left.mpr fun _ h h' => Finset.mem_compl.mp h (Finset.mem_sdiff.mp h').1
      simp [Finset.card_union_of_disjoint hd, Finset.card_compl]; omega

lemma image_price {p n} (s : Fin p → Fin n) (w : Fin n → Nat) (hs : Function.Injective s) (hw : ∀ i, w (s i)=1) (X : S p) : (X.image s).sum w = X.card := by classical rw [Finset.sum_image (fun _ _ _ _ h => hs h)]; simp [hw]
lemma far_iff {p t} {q u : Nat} (hu : 0 < u) {A : E p t} {F : E t t} : Far q A F u ↔ ∃ Y I, Safe A F Y I ∧ I.card+u ≤ min q Y.card := by
  classical
  constructor
  · rintro ⟨n,G,s,w,b,⟨_,hs,hw⟩,⟨C,I,hG,hF,hA,hb⟩,hn⟩
    let Y := Finset.univ.filter fun i => s i ∉ C
    refine ⟨Y,I,⟨hF,fun e he hy => (hA e he).resolve_left (Finset.mem_filter.mp hy).2⟩, ?_⟩
    have hq : ¬ C.sum w+q ≤ b+u-1 := fun h => hn (.inr ⟨C,hG,h⟩)
    have hd : Disjoint C (Y.image s) := by
      apply Finset.disjoint_left.mpr
      intro i hi hm
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
      exact (Finset.mem_filter.mp hj).2 hi
    have hbig : ¬ C.sum w + Y.card ≤ b+u-1 := by
      intro h
      apply hn; left; refine ⟨C ∪ Y.image s, fun e he => (hG e he).imp (Finset.mem_union_left _) (Finset.mem_union_left _), ?_, ?_⟩
      · intro i; by_cases hi : s i ∈ C
        · exact Finset.mem_union_left _ hi
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
      · simpa [Finset.sum_union hd,image_price s w hs hw] using h
    omega
  · rintro ⟨Y,I,⟨hF,hA⟩,h⟩
    let s : Fin p → Fin (p+1) := Fin.castSucc
    let v := Fin.last p
    let w : Fin (p+1) → Nat := fun i => if i=v then p+q+1 else 1
    have hs : Function.Injective s := Fin.castSucc_injective _
    have hw : ∀ i, w (s i)=1 := by intro i; simp [w,s,v]
    let G := Yᶜ.image fun i => (s i,v)
    let C := Yᶜ.image s
    have hc : C.sum w = p-Y.card := by simpa [C,Finset.card_compl] using image_price s w hs hw Yᶜ
    refine ⟨p+1,G,s,w,C.sum w+I.card,⟨?_,hs,hw⟩,⟨C,I,?_,hF,?_,le_rfl⟩,?_⟩
    · intro e he; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he; exact Fin.castSucc_lt_last _
    · intro e he; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he; exact .inl (Finset.mem_image_of_mem _ hi)
    · intro e he; by_cases hy : e.1 ∈ Y
      · exact .inr (hA e he hy)
      · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_compl.mpr hy))
    · have hy : Y.card ≤ p := by simpa using Y.card_le_univ
      rintro (⟨D,_,hall,hb⟩ | ⟨D,hG,hb⟩)
      · have sub : (Finset.univ.image s) ⊆ D := by
          intro j hj; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj; exact hall i
        have hd := Finset.sum_le_sum_of_subset sub (f := w)
        rw [image_price s w hs hw, Finset.card_univ, Fintype.card_fin] at hd
        change D.sum w ≤ C.sum w+I.card+u-1 at hb
        have HH : p ≤ C.sum w+I.card+u-1 := hd.trans hb
        rw [hc] at HH; omega
      · change D.sum w+q ≤ C.sum w+I.card+u-1 at hb
        rw [hc] at hb
        by_cases hv : v ∈ D
        · have hd := Finset.sum_le_sum_of_subset (Finset.singleton_subset_iff.mpr hv) (f := w)
          rw [Finset.sum_singleton] at hd
          have HH := (Nat.add_le_add_right hd q).trans hb
          simp [w] at HH; omega
        · have sub : C ⊆ D := by
            intro j hj; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
            exact (hG (s i,v) (Finset.mem_image_of_mem _ hi)).resolve_right hv
          have hd := Finset.sum_le_sum_of_subset sub (f := w)
          have HH : C.sum w+q ≤ p-Y.card+I.card+u-1 := (Nat.add_le_add_right hd q).trans hb
          rw [hc] at HH; omega

def Below {p t} (q : Nat) (A : E p t) (F : E t t) (X : S p) (l : Nat) := ∃ b, Fits A F X b ∧ b+l ≤ min q X.card

theorem region {p t q u} {A : E p t} {F : E t t} (hu : 0 < u) (hp : q ≤ p) : Far q A F u ↔ ∃ Q : S p, Q.card = q ∧ Below q A F Q u ∧ ∀ (X : S p) (l : Nat), 0 < l → l+max (X \ Q).card (Q \ X).card ≤ u → Below q A F X l := by
  classical
  rw [far_iff hu]
  constructor
  · rintro ⟨Y,I,hs,hb⟩
    obtain ⟨Q,hq,hc⟩ : ∃ Q : S p, Q.card=q ∧ (Q \ Y).card+I.card+u ≤ q := by
      by_cases hy : q ≤ Y.card
      · obtain ⟨Q,hsub,hcard⟩ := Finset.exists_subset_card_eq hy
        exact ⟨Q,hcard,by simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; omega⟩
      · obtain ⟨Q,hsub,hcard⟩ := Finset.exists_superset_card_eq (s := Y) (n := q) (by omega) (by simpa using hp)
        exact ⟨Q,hcard,by rw [Finset.card_sdiff_of_subset hsub,hcard]; omega⟩
    refine ⟨Q,hq,⟨_,fits_iff.mpr ⟨Y,I,hs,le_rfl⟩,by simpa [hq] using hc⟩,?_⟩
    intro X l _ hl
    refine ⟨_,fits_iff.mpr ⟨Y,I,hs,le_rfl⟩,?_⟩
    have hsub : X \ Y ⊆ (X \ Q) ∪ (Q \ Y) := by
      intro i hi; by_cases h : i ∈ Q <;> simp_all
    have H := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have H' := Finset.card_sdiff_add_card X Q
    have H'' := Finset.card_sdiff_add_card Q X
    rw [Finset.union_comm] at H''; omega
  · rintro ⟨Q,hq,⟨b,hb,hc⟩,_⟩
    obtain ⟨Y,I,hS,hI⟩ := fits_iff.mp hb
    have H := Finset.card_le_card_sdiff_add_card (s := Q) (t := Y)
    exact ⟨Y,I,hS,by omega⟩

theorem sharp {p q u} (hu : 0 < u) (hqu : u ≤ q) (hp : q ≤ p) (Q : S p) (hq : Q.card=q) : ∃ A : E p q, Far q A ∅ u ∧ ¬Far q A ∅ (u+1) ∧ ∀ (X : S p) (b : Nat), Fits A ∅ X b ↔ min (min q X.card) (q-u+(X \ Q).card) ≤ b := by
  classical
  obtain ⟨B,_,hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : S q)) (n := q-u) (by simp)
  let A : E p q := Finset.univ.filter fun e => e.1 ∉ Q ∨ e.2 ∈ B
  have edge (i : Fin p) (j : Fin q) : (i,j) ∈ A ↔ i ∉ Q ∨ j ∈ B := by simp [A]
  have sQ : Safe A ∅ Q B := by
    refine ⟨by simp [Hit], fun e he hi => ?_⟩
    exact ((Finset.mem_filter.mp he).2).resolve_left (not_not_intro hi)
  have cost (X : S p) (b : Nat) : Fits A ∅ X b ↔ min (min q X.card) (q-u+(X \ Q).card) ≤ b := by
    rw [fits_iff]; constructor
    · rintro ⟨Y,I,hs,hc⟩
      by_cases hY : Y.Nonempty
      · by_cases hsub : Y ⊆ Q
        · obtain ⟨i,hi⟩ := hY
          have hBI : B ⊆ I := fun j hj => hs.2 (i,j) ((edge i j).mpr (.inr hj)) hi
          have H := Finset.card_le_card hBI
          have H' : (X \ Q).card ≤ (X \ Y).card := Finset.card_le_card (Finset.sdiff_subset_sdiff (by rfl) hsub)
          omega
        · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hsub
          have hI : I = Finset.univ := Finset.eq_univ_of_forall fun j => hs.2 (i,j) ((edge i j).mpr (.inl hn)) hi
          simp [hI] at hc; omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hY] at hc; omega
    · intro h
      by_cases h1 : X.card ≤ b
      · exact ⟨∅,∅,⟨by simp [Hit],by simp⟩,by simpa using h1⟩
      by_cases h2 : q ≤ b
      · exact ⟨Finset.univ,Finset.univ,⟨by simp [Hit],by simp⟩,by simpa [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ X)] using h2⟩
      exact ⟨Q,B,sQ,by omega⟩
  refine ⟨A,(far_iff hu).mpr ⟨Q,B,sQ,by omega⟩,?_,cost⟩
  intro hf
  obtain ⟨X,hX,⟨b,hb,hl⟩,_⟩ := (region (by omega) hp).mp hf
  have H := (cost X b).mp hb; omega
end PEqualNP.Outside.L_lib_1666

theorem PEqualNP.Outside.L_lib_1666 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b
let fits := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) =>
  maskRead (fun _ => 1) X A F ((p-X.card)+b)
let far := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (u : Nat) =>
  ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat) (b : Nat),
    eligible G s w (fun _ => 1) ∧ joined G s w A F b ∧ ¬ideal G s w (b+u-1)
let d := fun (X Q : Finset (Fin p)) => max (X \ Q).card (Q \ X).card
let below := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (l : Nat) =>
  ∃ b, fits A F X b ∧ b+l ≤ min q X.card
∀ u : Nat, 0 < u → u ≤ q → q ≤ p →
  (∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
    (∀ f ∈ F, f.1 < f.2) →
    (far A F u ↔ ∃ Q : Finset (Fin p), Q.card=q ∧ below A F Q u ∧
      ∀ (X : Finset (Fin p)) (l : Nat), 0 < l → l+d X Q ≤ u → below A F X l)) ∧
  (∀ Q : Finset (Fin p), Q.card=q →
    ∃ A : Finset (Fin p × Fin q), far A ∅ u ∧ ¬far A ∅ (u+1) ∧
      ∀ (X : Finset (Fin p)) (b : Nat),
        fits A ∅ X b ↔ min (min q X.card) (q-u+(X \ Q).card) ≤ b)) := by
  dsimp only
  intro p q _ u hu hqu hp
  have he : (fun a b : Fin p => Classical.propDecidable (a = b)) = instDecidableEqFin p := Subsingleton.elim _ _
  rw [he]
  constructor
  · intro t A F _
    exact PEqualNP.Outside.L_lib_1666.region (A := A) (F := F) hu hp
  · exact PEqualNP.Outside.L_lib_1666.sharp hu hqu hp
