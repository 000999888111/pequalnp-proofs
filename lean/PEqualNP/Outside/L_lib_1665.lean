import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_lib_1665

variable {p t n : Nat}
private def hit (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
private def Work (q : Nat) (a : Fin p → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :=
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    (∀ e ∈ G, e.1 < e.2) → Function.Injective s → (∀ i, w (s i)=a i) → ∀ b : Nat,
    (∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b) ↔
    (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨ (∃ C, hit G C ∧ C.sum w+q ≤ b)
private def Cal (q : Nat) (a : Fin p → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :=
  ∀ (X : Finset (Fin p)) (b : Nat),
    (∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧ (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧
      (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum a + L.sum a + I.card ≤ b) ↔
      (Finset.univ \ X).sum a + min q (X.sum a) ≤ b
private def nbr (A : Finset (Fin p × Fin t)) (X : Finset (Fin p)) := Finset.univ.filter (fun j => ∃ i ∈ X, (i,j) ∈ A)
private def Good (q : Nat) (a : Fin p → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :=
  F = ∅ ∧ (∀ X : Finset (Fin p), min q (X.sum a) ≤ (nbr A X).card) ∧ (q < ∑ i, a i → (nbr A Finset.univ).card = q)
private theorem nbr_cover {A : Finset (Fin p × Fin t)} {C : Finset (Fin p)} {I : Finset (Fin t)} :
  (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ↔ nbr A Cᶜ ⊆ I := by
  constructor
  · intro h j hj; obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hj).2; exact (h (i,j) he).resolve_left (Finset.mem_compl.mp hi)
  · intro h e he; by_cases hC : e.1 ∈ C; exact Or.inl hC
    exact Or.inr (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1,Finset.mem_compl.mpr hC,he⟩))
private theorem union_bound {α : Type} [DecidableEq α] (C L : Finset α) (w : α → Nat) : (C ∪ L).sum w ≤ C.sum w + L.sum w := by
  have h := Finset.sum_union_inter (s₁ := C) (s₂ := L) (f := w)
  change (C ∪ L).sum w + (C ∩ L).sum w = C.sum w + L.sum w at h; omega
private theorem cal_good {q : Nat} {a : Fin p → Nat} (ha : ∀ i, 0 < a i) (hq : q ≤ ∑ i, a i) {A : Finset (Fin p × Fin t)} {F : Finset (Fin t × Fin t)} (h : Cal q a A F) : Good q a A F := by
  classical
  obtain ⟨C,L,I,hI,hout,_,hle⟩ := (h ∅ (∑ i, a i)).mpr (by simp)
  have allU : Finset.univ ⊆ C ∪ L := fun i _ => Finset.mem_union.mpr (hout _ (by simp))
  have lb := (Finset.sum_le_sum_of_subset (f := a) allU).trans (union_bound C L a)
  have eI : I = ∅ := Finset.card_eq_zero.mp (by omega)
  have eF : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by simpa [eI] using hI e he
  have exp (X : Finset (Fin p)) : min q (X.sum a) ≤ (nbr A X).card := by
    have hb := (h X ((Finset.univ \ X).sum a + (nbr A X).card)).mp
    have hv := hb ⟨Xᶜ,∅,nbr A X,by simp [eF,hit], fun i hi => Or.inl (Finset.mem_compl.mpr hi), nbr_cover.mpr (by simp),by simp [Finset.compl_eq_univ_sdiff]⟩
    omega
  refine ⟨eF,exp,?_⟩; intro hs
  obtain ⟨C',L',I',_,_,hA,hb⟩ := (h Finset.univ q).mpr (by simp)
  have m := (exp C'ᶜ).trans (Finset.card_le_card (nbr_cover.mp hA)); have split := Finset.sum_add_sum_compl C' a
  change C'.sum a + C'ᶜ.sum a = ∑ i, a i at split
  have wc : C'.sum a = 0 := by omega
  have ec : C' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by have hi' : a i ≤ C'.sum a := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi; have := ha i; omega
  rw [ec] at m hA
  have lower := exp Finset.univ; rw [min_eq_left hq] at lower
  have upper := Finset.card_le_card (nbr_cover.mp hA); simp only [Finset.compl_empty] at upper; omega
private theorem good_work {q : Nat} {a : Fin p → Nat} (hq : q ≤ ∑ i, a i) {A : Finset (Fin p × Fin t)} {F : Finset (Fin t × Fin t)} (hg : Good q a A F) : Work q a A F := by
  classical
  obtain ⟨rfl,hex,hcard⟩ := hg
  intro n G s w _ hs hw b
  have supplement (C : Finset (Fin n)) (hC : hit G C) (X : Finset (Fin p)) (hx : ∀ i, i ∈ X ∨ s i ∈ C) :
      ∃ D, hit G D ∧ (∀ i, s i ∈ D) ∧ D.sum w ≤ C.sum w + X.sum a := by
    refine ⟨C ∪ X.image s, fun e he => (hC e he).imp (Finset.mem_union_left _) (Finset.mem_union_left _), ?_,?_⟩
    · intro i; exact (hx i).elim (fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)) (Finset.mem_union_left _)
    · have h := union_bound C (X.image s) w; rwa [Finset.sum_image (fun _ _ _ _ he => hs he),show (fun i => w (s i)) = a from funext hw] at h
  constructor
  · rintro ⟨C,I,hC,_,hA,hb⟩; let X := Finset.univ.filter (fun i => s i ∉ C)
    have sub : nbr A X ⊆ I := by
      intro j hj; obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hj).2; exact (hA (i,j) he).resolve_left (Finset.mem_filter.mp hi).2
    have hx := (hex X).trans (Finset.card_le_card sub)
    by_cases hq' : q ≤ I.card
    · exact Or.inr ⟨C,hC,by omega⟩
    · obtain ⟨D,hD,hp,hd⟩ := supplement C hC X (fun i => by simp [X]; tauto)
      exact Or.inl ⟨D,hD,hp,by omega⟩
  · rintro (⟨C,hC,hp,hb⟩|⟨C,hC,hb⟩)
    · exact ⟨C,∅,hC,by simp [hit],fun e _ => Or.inl (hp e.1),by simpa using hb⟩
    · by_cases h : q < ∑ i, a i
      · exact ⟨C,nbr A Finset.univ,hC,by simp [hit],fun e he => Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1,Finset.mem_univ _,he⟩),by rwa [hcard h]⟩
      · obtain ⟨D,hD,hp,hd⟩ := supplement C hC Finset.univ (by simp)
        change D.sum w ≤ C.sum w + ∑ i, a i at hd
        exact ⟨D,∅,hD,by simp [hit],fun e _ => Or.inl (hp e.1),by simp; omega⟩

private theorem work_cal {q : Nat} {a : Fin p → Nat} {A : Finset (Fin p × Fin t)} {F : Finset (Fin t × Fin t)} (work : Work q a A F) : Cal q a A F := by
  classical
  intro X b
  let E : Fin p ⊕ Fin p ≃ Fin (p+p) := finSumFinEquiv
  let s (i : Fin p) := E (Sum.inl i); let l (i : Fin p) := E (Sum.inr i)
  let w (i : Fin (p+p)) := Sum.elim a a (E.symm i)
  let G := (Finset.univ \ X).image (fun i => (s i,l i))
  let pack (C L : Finset (Fin p)) := (C.disjSum L).map E.toEmbedding
  have surj (D : Finset (Fin (p+p))) : ∃ C L, pack C L = D := by
    let T := D.map E.symm.toEmbedding; refine ⟨T.toLeft,T.toRight,?_⟩; simp only [pack,Finset.toLeft_disjSum_toRight,T]; ext z; simp
  have left (C L) (i : Fin p) : s i ∈ pack C L ↔ i ∈ C := by simp [s,pack]
  have right (C L) (i : Fin p) : l i ∈ pack C L ↔ i ∈ L := by simp [l,pack]
  have weight (C L) : (pack C L).sum w = C.sum a + L.sum a := by simp [pack,w,Finset.sum_map,Finset.sum_disjSum]
  have cov (C L) : hit G (pack C L) ↔ ∀ i, i ∉ X → i ∈ C ∨ i ∈ L := by simp [hit,G,left,right]
  have hh := work (p+p) G s w (by intro e he; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he; change i.val < p+i.val; omega) (E.injective.comp Sum.inl_injective) (by simp [w,s]) b
  have spl : (Finset.univ \ X).sum a + X.sum a = Finset.univ.sum a := Finset.sum_sdiff (Finset.subset_univ X)
  constructor
  · rintro ⟨C,L,I,hi,hx,hA,hb⟩
    have he := hh.mp ⟨pack C L,I,(cov C L).mpr hx,hi,fun e he => (hA e he).imp_left (left C L _).mpr,by rwa [weight]⟩
    rcases he with ⟨D,hD,hp,hb'⟩|⟨D,hD,hb'⟩
    · obtain ⟨C',L',rfl⟩ := surj D
      have ec : C' = Finset.univ := Finset.eq_univ_of_forall (fun i => (left C' L' i).mp (hp i))
      rw [weight,ec] at hb'; omega
    · obtain ⟨C',L',rfl⟩ := surj D
      have sub : Finset.univ \ X ⊆ C' ∪ L' := fun i hi => Finset.mem_union.mpr ((cov _ _).mp hD _ (Finset.mem_sdiff.mp hi).2)
      have lo : (Finset.univ \ X).sum a ≤ C'.sum a + L'.sum a := (Finset.sum_le_sum_of_subset sub).trans (union_bound _ _ _)
      rw [weight] at hb'; omega
  · intro hn
    have H : (∃ D, hit G D ∧ (∀ i, s i ∈ D) ∧ D.sum w ≤ b) ∨ ∃ D, hit G D ∧ D.sum w+q ≤ b := by
      by_cases h : q ≤ X.sum a
      · exact Or.inr ⟨pack (Finset.univ \ X) ∅,(cov _ _).mpr (by simp),by rw [weight]; simp; omega⟩
      · exact Or.inl ⟨pack Finset.univ ∅,(cov _ _).mpr (by simp),fun i => (left _ _ _).mpr (Finset.mem_univ _),by rw [weight]; simp; omega⟩
    obtain ⟨D,I,hD,hI,hA,hb⟩ := hh.mpr H; obtain ⟨C,L,rfl⟩ := surj D
    exact ⟨C,L,I,hI,(cov C L).mp hD,fun e he => (hA e he).imp_left (left _ _ _).mp,by rwa [weight] at hb⟩

private abbrev Copy (a : Fin p → Nat) := (i : Fin p) × Fin (a i)
private def bank (a : Fin p → Nat) (X : Finset (Fin p)) : Finset (Copy a) := X.sigma fun _ => Finset.univ
private theorem bank_card (a : Fin p → Nat) (X : Finset (Fin p)) : (bank a X).card = X.sum a := by simp [bank,Finset.card_sigma]
private theorem bank_mem (a : Fin p → Nat) (X : Finset (Fin p)) (u : Copy a) : u ∈ bank a X ↔ u.1 ∈ X := by simp [bank]
private def Cert (a : Fin p → Nat) (A : Finset (Fin p × Fin t)) := ∀ j ∈ nbr A Finset.univ,
    ∃ g : {u : Copy a // (u.1,j) ∉ A} → Fin t, Function.Injective g ∧ ∀ u, (u.val.1,g u) ∈ A
private theorem memNbr {A : Finset (Fin p × Fin t)} {X : Finset (Fin p)} {j : Fin t} : j ∈ nbr A X ↔ ∃ i ∈ X, (i,j) ∈ A := by simp [nbr]
private theorem nbrAll (A : Finset (Fin p × Fin t)) (X) : nbr A X ⊆ nbr A Finset.univ := by
  intro j hj; obtain ⟨i,_,he⟩ := memNbr.mp hj; exact memNbr.mpr ⟨i,Finset.mem_univ _,he⟩
private theorem outside_lt {A : Finset (Fin p × Fin t)} {X : Finset (Fin p)} {j : Fin t} (hj : j ∈ nbr A Finset.univ) (ho : j ∉ nbr A X) : (nbr A X).card < (nbr A Finset.univ).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨nbrAll A X,fun e => ho (e.symm ▸ hj)⟩)
private theorem expansion_cert {a : Fin p → Nat} {A : Finset (Fin p × Fin t)} {q : Nat} (hact : (nbr A Finset.univ).card = q)
    (exp : ∀ X, min q (X.sum a) ≤ (nbr A X).card) : Cert a A := by
  classical
  intro j hj
  let M := {u : Copy a // (u.1,j) ∉ A}
  let N (u : M) := Finset.univ.filter (fun v => (u.val.1,v) ∈ A)
  obtain ⟨g,hg,ok⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp (by
    intro S; let X := S.image (fun u => u.val.1)
    have he : S.biUnion N = nbr A X := by
      ext v; simp [N,X,memNbr]
    have ho : j ∉ nbr A X := by
      intro bad; obtain ⟨i,hi,hh⟩ := memNbr.mp bad; obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi; exact u.property hh
    have ltq := outside_lt hj ho; rw [hact] at ltq
    have hcard : S.card ≤ X.sum a := by
      rw [← bank_card]; apply Finset.card_le_card_of_injOn (fun u : M => u.val)
      · intro u hu; exact (bank_mem a X _).mpr (Finset.mem_image_of_mem _ hu)
      · intro u _ v _ h; exact Subtype.ext h
    rw [he]; have hx := exp X; omega)
  exact ⟨g,hg,fun u => (Finset.mem_filter.mp (ok u)).2⟩
private theorem local_bound {a : Fin p → Nat} {A : Finset (Fin p × Fin t)} (hc : Cert a A) (X : Finset (Fin p)) {j : Fin t}
    (hj : j ∈ nbr A Finset.univ) (ho : j ∉ nbr A X) : X.sum a ≤ (nbr A X).card := by
  classical
  obtain ⟨g,hg,ok⟩ := hc j hj
  let lift (u : bank a X) : {v : Copy a // (v.1,j) ∉ A} := ⟨u.val,fun he => ho (memNbr.mpr ⟨_,(bank_mem a X u.val).mp u.property,he⟩)⟩
  let f (u : bank a X) : nbr A X := ⟨g (lift u),memNbr.mpr ⟨_,(bank_mem a X _).mp u.property,ok (lift u)⟩⟩
  have inj : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun z : {u : Copy a // (u.1,j) ∉ A} => z.val) (hg (congrArg (fun z : nbr A X => z.val) h)))
  simpa [bank_card] using Fintype.card_le_of_injective f inj
private theorem cert_expansion {a : Fin p → Nat} {A : Finset (Fin p × Fin t)} {q : Nat} (hact : (nbr A Finset.univ).card = q)
    (hc : Cert a A) (X : Finset (Fin p)) : min q (X.sum a) ≤ (nbr A X).card := by
  by_cases h : nbr A Finset.univ ⊆ nbr A X
  · exact (min_le_left _ _).trans (hact ▸ Finset.card_le_card h)
  · obtain ⟨j,hj,ho⟩ := Finset.not_subset.mp h; exact (min_le_right _ _).trans (local_bound hc X hj ho)
private theorem global_bound {a : Fin p → Nat} {A : Finset (Fin p × Fin t)} {q : Nat} (hact : (nbr A Finset.univ).card = q) (hc : Cert a A) :
    ∑ j ∈ nbr A Finset.univ, (Finset.univ.filter (fun i => (i,j) ∉ A)).sum a ≤ q*(q-1) := by
  calc
    _ ≤ ∑ j ∈ nbr A Finset.univ, (q-1) := by
      apply Finset.sum_le_sum; intro j hj
      let X := Finset.univ.filter (fun i => (i,j) ∉ A)
      have ho : j ∉ nbr A X := by intro h; obtain ⟨i,hi,he⟩ := memNbr.mp h; exact (Finset.mem_filter.mp hi).2 he
      have hb := local_bound hc X hj ho; have ltq := outside_lt hj ho; change X.sum a ≤ _; omega
    _ = _ := by simp [hact]

private theorem result {q : Nat} {a : Fin p → Nat} (ha : ∀ i, 0 < a i) (hq : q ≤ ∑ i, a i) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :
  (Work q a A F ↔ Cal q a A F) ∧ (Cal q a A F ↔ Good q a A F) ∧
  (q < ∑ i, a i → (Work q a A F ↔ F = ∅ ∧ (nbr A Finset.univ).card = q ∧ Cert a A)) ∧
  (Work q a A F → q < ∑ i, a i → ∑ j ∈ nbr A Finset.univ, (Finset.univ.filter (fun i => (i,j) ∉ A)).sum a ≤ q*(q-1)) := by
  have equival : Work q a A F ↔ Good q a A F := ⟨fun h => cal_good ha hq (work_cal h),good_work hq⟩
  refine ⟨⟨work_cal,fun h => good_work hq (cal_good ha hq h)⟩,⟨cal_good ha hq,fun h => work_cal (good_work hq h)⟩,?_,?_⟩
  · intro hs; rw [equival]; constructor
    · rintro ⟨e,exp,ac⟩; exact ⟨e,ac hs,expansion_cert (ac hs) exp⟩
    · rintro ⟨e,ac,hc⟩; exact ⟨e,cert_expansion ac hc,fun _ => ac⟩
  · intro hw hs; obtain ⟨_,exp,ac⟩ := equival.mp hw; exact global_bound (ac hs) (expansion_cert (ac hs) exp)
private noncomputable def fixedFilter {α : Type} (p : α → Prop) (s : Finset α) := @Finset.filter α p (fun a => Classical.propDecidable (p a)) s
private theorem normalizeFilter {α : Type} (p : α → Prop) (d : DecidablePred p) (s : Finset α) : @Finset.filter α p d s = fixedFilter p s := congrArg (fun e => @Finset.filter α p e s) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_1665

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_1665 : (letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let nbr := fun {t : Nat} (A : Finset (Fin p × Fin t)) (X : Finset (Fin p)) =>
  Finset.univ.filter (fun j : Fin t => ∃ i ∈ X, (i,j) ∈ A)
let works := fun (a : Fin p → Nat) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) =>
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    (∀ e ∈ G, e.1 < e.2) → Function.Injective s → (∀ i, w (s i)=a i) → ∀ b : Nat,
    (∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧
      C.sum w + I.card ≤ b) ↔
    (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
    (∃ C, hit G C ∧ C.sum w+q ≤ b)
∀ (a : Fin p → Nat), (∀ i, 0 < a i) → q ≤ ∑ i, a i →
  ∀ t (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
    (∀ e ∈ F, e.1 < e.2) →
    let calibration := ∀ (X : Finset (Fin p)) (b : Nat),
      (∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
        (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
        C.sum a + L.sum a + I.card ≤ b) ↔
        (Finset.univ \ X).sum a + min q (X.sum a) ≤ b
    let active := nbr A Finset.univ
    let expand := ∀ X : Finset (Fin p), min q (X.sum a) ≤ (nbr A X).card
    let copies := Sigma fun i : Fin p => Fin (a i)
    let cert := ∀ j ∈ active,
      let missing := {u : copies // (u.1,j) ∉ A}
      ∃ g : missing → Fin t, Function.Injective g ∧ ∀ u, (u.val.1,g u) ∈ A
    (works a A F ↔ calibration) ∧
    (calibration ↔ F = ∅ ∧ expand ∧ (q < ∑ i, a i → active.card = q)) ∧
    (q < ∑ i, a i → (works a A F ↔ F = ∅ ∧ active.card = q ∧ cert)) ∧
    (works a A F → q < ∑ i, a i →
      (∑ j ∈ active, (Finset.univ.filter (fun i => (i,j) ∉ A)).sum a) ≤ q*(q-1))) := by
  classical
  dsimp only
  intro p q _ a ha hq t A F _
  have h := PEqualNP.Outside.L_lib_1665.result ha hq A F
  simp only [PEqualNP.Outside.L_lib_1665.Work, PEqualNP.Outside.L_lib_1665.Cal, PEqualNP.Outside.L_lib_1665.Good, PEqualNP.Outside.L_lib_1665.Cert, PEqualNP.Outside.L_lib_1665.hit, PEqualNP.Outside.L_lib_1665.nbr, PEqualNP.Outside.L_lib_1665.Copy] at h
  simp only [PEqualNP.Outside.L_lib_1665.normalizeFilter] at h ⊢
  convert! h using 0 <;> congr!
