import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Basic

namespace PEqualNP.Outside.L_lib_3052
variable {n : Nat}
noncomputable def nb (R : Fin n → Fin n → Prop) (C A : Finset (Fin n)) := by
  classical
  exact C.filter fun v => ∃ a ∈ A, R a v
lemma memNb {R C A} {v : Fin n} : v ∈ nb R C A ↔ v ∈ C ∧ ∃ a ∈ A, R a v := by classical exact Finset.mem_filter
lemma hall {R : Fin n → Fin n → Prop} {C S : Finset (Fin n)}
    (H : ∀ A ⊆ S, A.card ≤ (nb R C A).card) : ∃ f : S → C, Function.Injective f ∧ ∀ x, R x.val (f x) := by
  classical
  let t (a : S) := C.filter fun v => R a v
  have card (F : Finset S) : F.card ≤ (F.biUnion t).card := by
    let A := F.image Subtype.val
    have hs : A ⊆ S := by rintro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact i.property
    have eq : F.biUnion t = nb R C A := by ext v; simp [t,nb,A]; aesop
    rw [eq,← Finset.card_image_of_injective F Subtype.val_injective]; exact H A hs
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp card
  exact ⟨fun i => ⟨f i,(Finset.mem_filter.mp (hf i)).1⟩,fun i j e => inj (congrArg Subtype.val e),fun i => (Finset.mem_filter.mp (hf i)).2⟩

lemma defect {R : Fin n → Fin n → Prop} {C I : Finset (Fin n)}
    (no : ¬ ∃ f : I → C, Function.Injective f ∧ ∀ x, R x.val (f x)) :
    ∃ A B : Finset (Fin n), A ⊆ I ∧ B ⊆ C ∧ B.card < A.card ∧ B = nb R C A ∧
      ∃ f : B → A, Function.Injective f ∧ ∀ v, R (f v) v := by
  classical
  have bad : ¬ ∀ A ⊆ I, A.card ≤ (nb R C A).card := fun h => no (hall h)
  push Not at bad
  let P (k : Nat) := ∃ A ⊆ I, (nb R C A).card < A.card ∧ A.card = k
  obtain ⟨D,hD,hd⟩ := bad
  have ex : ∃ k, P k := ⟨_,D,hD,hd,rfl⟩
  obtain ⟨A,hA,hlt,hmin⟩ := Nat.find_spec ex
  let B := nb R C A
  have bsub : B ⊆ C := fun _ h => (memNb.mp h).1
  refine ⟨A,B,hA,bsub,hlt,rfl,?_⟩
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  let S := A.erase u
  have ss : S ⊆ A := Finset.erase_subset _ _
  have sc : S.card = A.card - 1 := Finset.card_erase_of_mem hu
  obtain ⟨f,hin,hf⟩ := hall (R := R) (C := B) (S := S) (by
    intro D hD
    have sub := hD.trans ss
    have eq : nb R B D = nb R C D := by
      ext v; simp only [memNb]; constructor
      · exact fun h => ⟨bsub h.1,h.2⟩
      · rintro ⟨hv,a,ha,r⟩; exact ⟨memNb.mpr ⟨hv,a,sub ha,r⟩,a,ha,r⟩
    rw [eq]; by_contra! h
    have low := Nat.find_min' ex (show P D.card from ⟨D,sub.trans hA,h,rfl⟩)
    have le := Finset.card_le_card hD
    omega)
  have img : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ hin]; simp only [Finset.card_univ,Fintype.card_coe]; change (nb R C A).card ≤ S.card; omega
  have sur (v : B) : ∃ x, f x = v := by
    have hv : v ∈ Finset.univ.image f := img ▸ Finset.mem_univ _
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp hv; exact ⟨x,e⟩
  choose g hg using sur
  refine ⟨fun v => ⟨g v,ss (g v).property⟩,?_,?_⟩
  · intro a b eq; have e : g a = g b := Subtype.ext (congrArg (fun z : A => z.val) eq)
    exact (hg a).symm.trans ((congrArg f e).trans (hg b))
  · intro v; simpa only [hg] using hf (g v)

abbrev OK (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (q : Nat) :=
  ∃ f : S → Fin q, ∀ u v : S, H.Adj u.val v.val → f u ≠ f v
lemma colors {H : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
    (cl : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → H.Adj u v)
    (full : ∀ u ∈ A, ∀ v, v ∉ A → v ∉ B → H.Adj u v)
    (f : B → A) (inj : Function.Injective f) (non : ∀ v, ¬ H.Adj (f v).val v.val) (q : Nat) :
    OK H Finset.univ q ↔ A.card ≤ q ∧ OK H (Finset.univ \ (A ∪ B)) (q-A.card) := by
  classical
  let S := Finset.univ \ (A ∪ B)
  constructor
  · rintro ⟨col,h⟩
    let g (i : A) := col ⟨i,Finset.mem_univ _⟩
    have gi : Function.Injective g := by
      intro i j e; by_contra hn
      exact h _ _ (cl i i.property j j.property (fun e => hn (Subtype.ext e))) e
    let used := Finset.univ.image g
    have uc : used.card = A.card := by simp [used,Finset.card_image_of_injective _ gi]
    have le := Finset.card_le_univ used; rw [uc,Fintype.card_fin] at le
    let free := Finset.univ \ used
    have fc : Fintype.card free = q-A.card := by simp [free,Finset.card_sdiff_of_subset (Finset.subset_univ _),uc]
    let e := Fintype.equivFinOfCardEq fc
    have fr (v : S) : col ⟨v,Finset.mem_univ _⟩ ∈ free := by
      apply Finset.mem_sdiff.mpr; refine ⟨Finset.mem_univ _,?_⟩
      intro hv; obtain ⟨a,_,he⟩ := Finset.mem_image.mp hv
      have out := (Finset.mem_sdiff.mp v.property).2
      exact h _ _ (full a a.property v (fun ha => out (Finset.mem_union_left _ ha)) (fun hb => out (Finset.mem_union_right _ hb))) he
    refine ⟨le,fun v => e ⟨_,fr v⟩,?_⟩
    intro u v adj eq; exact h _ _ adj (congrArg (fun z : free => z.val) (e.injective eq))
  · rintro ⟨le,col,h⟩
    let label (x : Fin n) : Sum (↥A) (Fin (q-A.card)) :=
      if ha : x ∈ A then Sum.inl ⟨x,ha⟩ else if hb : x ∈ B then Sum.inl (f ⟨x,hb⟩)
      else Sum.inr (col ⟨x, by simp [ha,hb]⟩)
    have size : Fintype.card (Sum (↥A) (Fin (q-A.card))) = q := by simp; omega
    let e := Fintype.equivFinOfCardEq size
    refine ⟨fun x => e (label x),?_⟩
    intro u v adj same
    have eq := e.injective same
    change label u.val = label v.val at eq
    unfold label at eq
    split_ifs at eq with ua va vb ub va vb va vb
    all_goals first | contradiction | skip
    · exact adj.ne (congrArg (fun z : A => z.val) (Sum.inl.inj eq))
    · have he := congrArg (fun z : A => z.val) (Sum.inl.inj eq)
      exact non ⟨v.val,vb⟩ (he ▸ adj)
    · have he := congrArg (fun z : A => z.val) (Sum.inl.inj eq)
      exact non ⟨u.val,ub⟩ (he.symm ▸ adj.symm)
    · exact adj.ne (congrArg (fun z : B => z.val) (inj (Sum.inl.inj eq)))
    · exact h _ _ adj (Sum.inr.inj eq)

end PEqualNP.Outside.L_lib_3052

theorem PEqualNP.Outside.L_lib_3052 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (G : SimpleGraph (Fin n)) (I : Finset (Fin n)),
  let V : Finset (Fin n) := Finset.univ
  let C := V \ I
  let ok := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) (q : Nat) =>
    ∃ f : ↥S → Fin q, ∀ u v : ↥S, H.Adj u.val v.val → f u ≠ f v
  (∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.Adj u v) →
  (¬ ∃ f : ↥I → ↥C, Function.Injective f ∧ ∀ i, ¬ G.Adj i.val (f i).val) →
  ∃ A B : Finset (Fin n), A ⊆ I ∧ B ⊆ C ∧ B.card < A.card ∧
    B = C.filter (fun v => ∃ u ∈ A, ¬ G.Adj u v) ∧
    (∃ f : ↥B → ↥A, Function.Injective f ∧ ∀ v, ¬ G.Adj (f v).val v.val) ∧
    ∀ (H : SimpleGraph (Fin n)),
      (∀ u ∈ I, ∀ v, H.Adj u v ↔ G.Adj u v) →
      ∀ q : Nat, ok H V q ↔ A.card ≤ q ∧ ok H (V \ (A ∪ B)) (q - A.card)) := by
  classical
  intro n G I
  dsimp only
  rw [show (fun a b : Fin n => Classical.propDecidable (a = b)) = (inferInstance : DecidableEq (Fin n)) from Subsingleton.elim _ _]
  intro clique no
  let C := (Finset.univ : Finset (Fin n)) \ I
  obtain ⟨A,B,hA,hB,lt,eq,f,inj,non⟩ := PEqualNP.Outside.L_lib_3052.defect (R := fun u v => ¬ G.Adj u v) (C := C) (I := I) (by convert no using 0 <;> congr!)
  refine ⟨A,B,hA,hB,lt,?_,⟨f,inj,non⟩,?_⟩
  · ext v; rw [eq]; simp only [PEqualNP.Outside.L_lib_3052.memNb,Finset.mem_filter,C]
  · intro H same q
    apply PEqualNP.Outside.L_lib_3052.colors (f := f) (inj := inj)
    · intro u hu v hv ne; exact (same u (hA hu) v).mpr (clique u (hA hu) v (hA hv) ne)
    · intro u hu v va vb; apply (same u (hA hu) v).mpr
      by_cases vi : v ∈ I
      · exact clique u (hA hu) v vi (fun e => va (e ▸ hu))
      · by_contra ng
        apply vb; rw [eq]; exact PEqualNP.Outside.L_lib_3052.memNb.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,vi⟩,u,hu,ng⟩
    · intro v adj; exact non v ((same _ (hA (f v).property) _).mp adj)
