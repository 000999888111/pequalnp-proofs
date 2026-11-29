import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Lattice.Fold
namespace PEqualNP.Outside.L_lib_2946
open Finset
open scoped Classical
def chain {n : Nat} (L : Finset (Finset (Fin n))) : Prop := ∀ s ∈ L, ∀ t ∈ L, s ⊆ t ∨ t ⊆ s
noncomputable def width {n : Nat} (F : Finset (Finset (Fin n))) : Nat :=
  (F.powerset.filter (fun C => ∀ S ∈ C, ∀ U ∈ C, S ⊆ U → S = U)).sup Finset.card
private theorem predecessorSystem {n : Nat} (F : Finset (Finset (Fin n))) :
    ∃ f : ↥F → (↥F ⊕ Fin (width F)), Function.Injective f ∧
      ∀ x y, f x = .inl y → y.val < x.val := by
  classical
  let nb (x : ↥F) := (Finset.univ.filter (fun y : ↥F => y.val < x.val)).disjSum
    (Finset.univ : Finset (Fin (width F)))
  have hall (s : Finset ↥F) : s.card ≤ (s.biUnion nb).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    let below := s.filter (fun y => ∃ x ∈ s, y.val < x.val)
    let rest := s \ below
    let A := rest.image Subtype.val
    have maxA : A ∈ F.powerset.filter (fun C => ∀ S ∈ C, ∀ U ∈ C, S ⊆ U → S = U) := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro y hy
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
        exact z.property
      · intro y hy z hz le
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
        by_contra ne
        have us := Finset.mem_sdiff.mp hu
        exact us.2 (Finset.mem_filter.mpr ⟨us.1,v,(Finset.mem_sdiff.mp hv).1,lt_of_le_of_ne le ne⟩)
    have wh : rest.card ≤ width F := by
      have ci : A.card = rest.card := Finset.card_image_of_injective _ Subtype.val_injective
      rw [← ci]
      exact Finset.le_sup (f:=Finset.card) maxA
    have incl : below.disjSum (Finset.univ : Finset (Fin (width F))) ⊆ s.biUnion nb := by
      rintro (u|i) hz
      · have hu : u ∈ below := by simpa using hz
        obtain ⟨v,hv,hlt⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.mem_biUnion.mpr ⟨v,hv,by simpa [nb] using hlt⟩
      · exact Finset.mem_biUnion.mpr ⟨a,ha,by simp [nb]⟩
    have large := Finset.card_le_card incl
    simp only [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at large
    have total : rest.card + below.card = s.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  obtain ⟨f,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' nb).mp hall
  refine ⟨f,inj,?_⟩
  intro x y eq
  have h := mem x
  rw [eq] at h
  simpa [nb] using h

theorem dilworthCover {n : Nat} (F : Finset (Finset (Fin n))) :
    ∃ C : Finset (Finset (Finset (Fin n))), C.card ≤ width F ∧
      (∀ L ∈ C, chain L) ∧ ∀ s ∈ F, ∃ L ∈ C, s ∈ L := by
  classical
  obtain ⟨f,inj,small⟩ := predecessorSystem F
  let Q := ↥F ⊕ Fin (width F)
  let next (z : Q) : Q := if h : ∃ x, f x=z then .inl h.choose else z
  have step (x : ↥F) : next (f x) = .inl x := by
    have h : ∃ y, f y=f x := ⟨x,rfl⟩
    simp only [next,dite_eq_left h]
    exact congrArg Sum.inl (inj h.choose_spec)
  let value : Q → Finset (Fin n) := Sum.elim Subtype.val (fun _ => ∅)
  have grows (z : Q) : value z ⊆ value (next z) := by
    unfold next
    split
    next h =>
      cases z with
      | inr i => exact Finset.empty_subset _
      | inl y => exact (small h.choose y h.choose_spec).le
    next => rfl
  let path (i : Fin (width F)) (j : Nat) := next^[j] (Sum.inr i)
  have increasing (i : Fin (width F)) : Monotone (fun j => value (path i j)) := by
    apply monotone_nat_of_le_succ
    intro j
    simpa [path,Function.iterate_succ_apply'] using grows (path i j)
  have reachable (x : ↥F) : ∃ i j, path i j = Sum.inl x := by
    induction x using (measure (fun y : ↥F => y.val.card)).wf.induction with
    | h x ih =>
      cases hfx : f x with
      | inr i =>
        exact ⟨i,1,by simpa [path,hfx] using step x⟩
      | inl y =>
        obtain ⟨i,j,hj⟩ := ih y (Finset.card_lt_card (small x y hfx))
        refine ⟨i,j+1,?_⟩
        change next^[j+1] (Sum.inr i) = _
        rw [Function.iterate_succ_apply',show next^[j] (Sum.inr i) = Sum.inl y from hj,←hfx,step]
  let group (i : Fin (width F)) := F.filter (fun s => ∃ (x : ↥F) (j : Nat), x.val=s ∧ path i j=.inl x)
  refine ⟨Finset.univ.image group,by simpa using (Finset.card_image_le (s:=Finset.univ) (f:=group)),?_,?_⟩
  · intro L hL
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hL
    intro s hs t ht
    obtain ⟨u,j,rfl,hj⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨v,k,rfl,hk⟩ := (Finset.mem_filter.mp ht).2
    rcases le_total j k with h|h
    · left; simpa only [hj,hk,value,Sum.elim_inl] using increasing i h
    · right; simpa only [hj,hk,value,Sum.elim_inl] using increasing i h
  · intro s hs
    obtain ⟨i,j,hj⟩ := reachable ⟨s,hs⟩
    exact ⟨group i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
      Finset.mem_filter.mpr ⟨hs,⟨s,hs⟩,j,rfl,hj⟩⟩

abbrev Edge (n : Nat) := {ij : Fin n × Fin n // ij.1 < ij.2}
abbrev Orient (n : Nat) := Edge n → Bool
def head {n} (o : Orient n) (e : Edge n) : Fin n := if o e then e.val.1 else e.val.2
def ind {n} (A : Finset (Edge n)) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
noncomputable def alpha {n} (A : Finset (Edge n)) : Nat := (univ.filter (ind A)).sup Finset.card
def src {n} (o : Orient n) (A : Finset (Edge n)) : Finset (Fin n) := (A.image (head o))ᶜ
def budget {n} (q : Nat) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ M : Finset (Orient n), M.card ≤ q ∧ ∀ A : Finset (Edge n), (∃ S∈F, ind A S ∧ S.card = alpha A) →
    ∃ o ∈ M, alpha A ≤ (src o A).card
def safe {n} (o : Orient n) (S : Finset (Fin n)) : Prop :=
  ∀ e : Edge n, e.val.1 ∉ S ∨ e.val.2 ∉ S → head o e ∉ S
theorem below_alpha {n} {A : Finset (Edge n)} {S} (h : ind A S) : S.card ≤ alpha A :=
  Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)
theorem source_ind {n} (o : Orient n) (A : Finset (Edge n)) : ind A (src o A) := by
  intro e he
  have mm : head o e ∈ A.image (head o) := mem_image.mpr ⟨e,he,rfl⟩
  cases ho : o e with
  | false => right; simpa [src,head,ho] using mm
  | true => left; simpa [src,head,ho] using mm
theorem safe_subset {n} {o : Orient n} {S} (so : safe o S) {A} (ok : ind A S) : S ⊆ src o A := by
  intro i hi
  apply mem_compl.mpr
  rintro hc
  obtain ⟨e,he,rfl⟩ := mem_image.mp hc
  exact so e (ok e he) hi
noncomputable def chooseHeads {n} (L : Finset (Finset (Fin n))) : Orient n := fun e =>
  decide (¬ ∃ S ∈ L, e.val.1 ∈ S ∧ e.val.2 ∉ S)
theorem chain_safe {n} {L : Finset (Finset (Fin n))} (ch : chain L) {S} (hs : S ∈ L) :
    safe (chooseHeads L) S := by
  classical
  intro e outside
  by_cases h : ∃ T ∈ L, e.val.1 ∈ T ∧ e.val.2 ∉ T
  · simp only [head,chooseHeads,decide_eq_false (not_not_intro h),Bool.false_eq_true,ite_false]
    intro h2
    obtain h1|h2' := outside
    · obtain ⟨T,ht,t1,t2⟩ := h
      obtain le|le := ch S hs T ht
      · exact t2 (le h2)
      · exact h1 (le t1)
    · exact h2' h2
  · simp only [head,chooseHeads,decide_eq_true h,ite_true]
    intro h1
    obtain h1'|h2 := outside
    · exact h1' h1
    · exact h ⟨S,hs,h1,h2⟩

noncomputable def special {n} (S : Finset (Fin n)) : Finset (Edge n) :=
  univ.filter (fun e : Edge n => e.val.1 ∉ S ∨ e.val.2 ∉ S)
theorem special_ind {n} (S : Finset (Fin n)) : ind (special S) S :=
  fun _ he => (mem_filter.mp he).2
theorem small_or_subset {n} {S U : Finset (Fin n)} (ok : ind (special S) U) :
    U.card ≤ 1 ∨ U ⊆ S := by
  classical
  by_cases h : U ⊆ S
  · exact Or.inr h
  · left
    obtain ⟨x,ux,sx⟩ := Finset.not_subset.mp h
    apply (card_le_card (t:={x}) ?_).trans (by simp)
    intro y uy
    apply mem_singleton.mpr
    by_contra ne
    by_cases xy : x<y
    · let e : Edge n := ⟨(x,y),xy⟩
      have he : e ∈ special S := mem_filter.mpr ⟨mem_univ _,Or.inl sx⟩
      exact (ok e he).elim (fun h => h ux) (fun h => h uy)
    · let e : Edge n := ⟨(y,x),lt_of_le_of_ne (le_of_not_gt xy) ne⟩
      have he : e ∈ special S := mem_filter.mpr ⟨mem_univ _,Or.inr sx⟩
      exact (ok e he).elim (fun h => h uy) (fun h => h ux)
theorem alpha_special {n} {S : Finset (Fin n)} (hs : 2≤S.card) : alpha (special S) = S.card := by
  apply le_antisymm _ (below_alpha (special_ind S))
  apply Finset.sup_le
  intro U hu
  obtain low|sub := small_or_subset (mem_filter.mp hu).2
  · omega
  · exact card_le_card sub
theorem special_safe {n} {S : Finset (Fin n)} (hs : 2≤S.card) {o : Orient n}
    (h : alpha (special S) ≤ (src o (special S)).card) : safe o S := by
  rw [alpha_special hs] at h
  obtain low|sub := small_or_subset (source_ind o (special S))
  · omega
  have eq := eq_of_subset_of_card_le sub h
  intro e out mem
  have he : e ∈ special S := mem_filter.mpr ⟨mem_univ _,out⟩
  have hz : head o e ∈ src o (special S) := eq.symm ▸ mem
  exact (mem_compl.mp hz) (mem_image.mpr ⟨e,he,rfl⟩)
theorem safe_comparable {n} {S T : Finset (Fin n)} {o : Orient n} (hs : safe o S) (ht : safe o T) :
    S ⊆ T ∨ T ⊆ S := by
  by_cases h : S ⊆ T
  · exact Or.inl h
  right
  obtain ⟨x,xs,xt⟩ := Finset.not_subset.mp h
  intro y yt
  by_contra ys
  have ne : y ≠ x := by rintro rfl; exact xt yt
  by_cases xy : x < y
  · let e : Edge n := ⟨(x,y),xy⟩
    have s := hs e (Or.inr ys)
    have t := ht e (Or.inl xt)
    cases ho : o e with
    | false => exact t (by simpa [head,ho,e] using yt)
    | true => exact s (by simpa [head,ho,e] using xs)
  · let e : Edge n := ⟨(y,x),lt_of_le_of_ne (le_of_not_gt xy) ne⟩
    have s := hs e (Or.inl ys)
    have t := ht e (Or.inr xt)
    cases ho : o e with
    | false => exact s (by simpa [head,ho,e] using xs)
    | true => exact t (by simpa [head,ho,e] using yt)

theorem lower {n q} {F : Finset (Finset (Fin n))} (sizes : ∀ S∈F, 2≤S.card) (has : budget q F) :
    width F ≤ q := by
  classical
  obtain ⟨M,mq,spec⟩ := has
  have able (s : F) : ∃ o ∈ M, safe o s.val := by
    have sz := sizes s s.property
    obtain ⟨o,om,ok⟩ := spec (special s.val) ⟨s,s.property,special_ind _,(alpha_special sz).symm⟩
    exact ⟨o,om,special_safe sz ok⟩
  choose choose hit kept using able
  apply Finset.sup_le
  intro C hC
  obtain ⟨sub,ant⟩ := mem_filter.mp hC
  let emb (s : C) : M := ⟨choose ⟨s.val,mem_powerset.mp sub s.property⟩,hit _⟩
  have inj : Function.Injective emb := by
    intro s t eq
    let sf : F := ⟨s.val,mem_powerset.mp sub s.property⟩
    let tf : F := ⟨t.val,mem_powerset.mp sub t.property⟩
    have eq' : choose sf = choose tf := congrArg Subtype.val eq
    have k : safe (choose sf) tf.val := eq' ▸ kept tf
    apply Subtype.ext
    obtain le|le := safe_comparable (kept sf) k
    · exact ant _ s.property _ t.property le
    · exact (ant _ t.property _ s.property le).symm
  have bound := Fintype.card_le_of_injective emb inj
  exact (by simpa using bound : C.card≤M.card).trans mq
theorem upper_from {n} {F : Finset (Finset (Fin n))} (C : Finset (Finset (Finset (Fin n))))
    (bound : C.card ≤ width F) (chains : ∀ L ∈ C, chain L)
    (cov : ∀ S ∈ F, ∃ L ∈ C, S ∈ L) : budget (width F) F := by
  classical
  refine ⟨C.image chooseHeads,card_image_le.trans bound,?_⟩
  rintro A ⟨S,hs,si,eq⟩
  obtain ⟨L,lc,sl⟩ := cov S hs
  exact ⟨chooseHeads L,mem_image.mpr ⟨L,lc,rfl⟩,eq ▸ card_le_card (safe_subset (chain_safe (chains L lc) sl) si)⟩

theorem global_alpha {n} (A : Finset (Edge n)) : alpha A ≤ n := by
  apply Finset.sup_le
  intro S _
  simpa using (Finset.card_le_univ S)
theorem alpha_empty {n} : alpha (∅ : Finset (Edge n)) = n := by
  apply le_antisymm (global_alpha _) _
  have ie : ind (∅ : Finset (Edge n)) univ := by simp [ind]
  simpa using below_alpha ie
theorem global_min_one {n q : Nat} (h : budget q (univ : Finset (Finset (Fin n)))) : 1 ≤ q := by
  obtain ⟨M,le,w⟩ := h
  have ie : ind (∅ : Finset (Edge n)) univ := by simp [ind]
  obtain ⟨o,om,_⟩ := w ∅ ⟨univ,mem_univ _,ie,by simp [alpha_empty]⟩
  exact le_trans (card_pos.mpr ⟨o,om⟩) le
theorem small_upper {n : Nat} (hn : n≤2) : budget 1 (univ : Finset (Finset (Fin n))) := by
  classical
  let o : Orient n := fun _ => true
  refine ⟨{o},by simp,?_⟩
  intro A _
  refine ⟨o,mem_singleton_self _,?_⟩
  by_cases ae : A=∅
  · subst A; simp [alpha_empty,src]
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr ae
  have strict : alpha A ≤ n-1 := by
    apply Finset.sup_le
    intro S hs
    have ok := (show ind A S from (mem_filter.mp hs).2) e he
    have proper : S ≠ univ := by rintro rfl; simp at ok
    have cardle : S.card ≤ n := by simpa using card_le_univ S
    by_contra! bad
    exact proper (eq_of_subset_of_card_le (subset_univ _) (by simp;omega))
  have heads : (A.image (head o)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    apply Fin.ext
    have h1 : i.val.1.val < i.val.2.val := i.property
    have h2 : j.val.1.val < j.val.2.val := j.property
    have h3 := i.val.2.isLt
    have h4 := j.val.2.isLt
    simp only [head,o,ite_true]
    omega
  change alpha A ≤ ((A.image (head o))ᶜ).card
  rw [card_compl,Fintype.card_fin]
  omega
theorem sperner_bound {n : Nat} (F : Finset (Finset (Fin n))) : width F ≤ n.choose (n/2) := by
  apply Finset.sup_le
  intro C hc
  have ant : IsAntichain (· ⊆ ·) (SetLike.coe C) := by
    intro S hs U hu ne le
    exact ne ((mem_filter.mp hc).2 S hs U hu le)
  simpa using ant.sperner
theorem global_lower {n q : Nat} (hn : 3≤n) (h : budget q (univ : Finset (Finset (Fin n)))) :
    n.choose (n/2) ≤ q := by
  classical
  let rank := n - n/2
  let F := (univ : Finset (Fin n)).powersetCard rank
  have ranks {s} (hs : s∈F) : s.card = rank := (mem_powersetCard.mp hs).2
  have sz (s) (hs : s∈F) : 2 ≤ s.card := by rw [ranks hs]; dsimp [rank];omega
  have rf : budget q F := by
    obtain ⟨M,mq,spec⟩ := h
    refine ⟨M,mq,?_⟩
    rintro A ⟨S,_,si,eq⟩; exact spec A ⟨S,mem_univ _,si,eq⟩
  have high := lower sz rf
  have ff : F ∈ F.powerset.filter (fun C => ∀ S∈C, ∀ U∈C, S ⊆ U → S=U) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun _ hx => hx),?_⟩
    intro S hs U hu sub
    exact eq_of_subset_of_card_le sub (le_of_eq ((ranks hu).trans (ranks hs).symm))
  have fw : F.card ≤ width F := Finset.le_sup (f:=Finset.card) ff
  have eq : F.card = n.choose (n/2) := by
    simp only [F,card_powersetCard,card_univ,Fintype.card_fin,rank,Nat.choose_symm (Nat.div_le_self n 2)]
  exact eq ▸ fw.trans high
theorem complete {n : Nat} (up : ∀ F : Finset (Finset (Fin n)), budget (width F) F) :
    (∀ F : Finset (Finset (Fin n)), (∀ S∈F, 2≤S.card) → IsLeast {q : Nat | budget q F} (width F)) ∧
    IsLeast {q : Nat | budget q (univ : Finset (Finset (Fin n)))} (if n≤2 then 1 else n.choose (n/2)) := by
  refine ⟨fun F hf => ⟨up F,fun _ hb => lower hf hb⟩,?_⟩
  by_cases hn : n≤2
  · simp only [ite_eq_left hn]
    exact ⟨small_upper hn,fun _ hb => global_min_one hb⟩
  · simp only [ite_eq_right hn]
    obtain ⟨M,le,spec⟩ := up univ
    exact ⟨⟨M,le.trans (sperner_bound _),spec⟩,fun _ hb => global_lower (by omega) hb⟩

end PEqualNP.Outside.L_lib_2946

theorem PEqualNP.Outside.L_lib_2946 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat,
  let V := Fin n
  let Edge := {ij : V × V // ij.1 < ij.2}
  let O := Edge → Bool
  let ind := fun (A : Finset Edge) (S : Finset V) =>
    ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
  let alpha := fun (A : Finset Edge) =>
    ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
  let sources := fun (o : O) (A : Finset Edge) =>
    n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
  let budget := fun (loss B : Nat) (F : Finset (Finset V)) =>
    ∃ M : Finset O, M.card ≤ B ∧ ∀ A : Finset Edge,
      (∃ S ∈ F, ind A S ∧ S.card = alpha A) → ∃ o ∈ M, alpha A ≤ sources o A + loss
  let width := fun (F : Finset (Finset V)) =>
    (F.powerset.filter (fun C => ∀ S ∈ C, ∀ U ∈ C, S ⊆ U → S = U)).sup Finset.card
  (∀ F : Finset (Finset V), (∀ S ∈ F, 2 ≤ S.card) →
    IsLeast {B : Nat | budget 0 B F} (width F)) ∧
  IsLeast {B : Nat | budget 0 B Finset.univ} (if n ≤ 2 then 1 else n.choose (n / 2)) := by
  classical
  intro n V E O indL alphaL sourcesL budgetL widthL
  have ie (A : Finset E) (S : Finset V) : indL A S ↔ PEqualNP.Outside.L_lib_2946.ind A S := Iff.rfl
  have ae (A : Finset E) : alphaL A = PEqualNP.Outside.L_lib_2946.alpha A := by
    dsimp only [alphaL,PEqualNP.Outside.L_lib_2946.alpha,indL,PEqualNP.Outside.L_lib_2946.ind]
    congr!
  have se (o : O) (A : Finset E) : sourcesL o A = (PEqualNP.Outside.L_lib_2946.src o A).card := by
    simp only [sourcesL,PEqualNP.Outside.L_lib_2946.src,Finset.card_compl,Fintype.card_fin]
    congr!
    rename_i e
    cases ho : o e <;> simp [PEqualNP.Outside.L_lib_2946.head,ho]
  have be (F : Finset (Finset V)) : {q : Nat | budgetL 0 q F} = {q : Nat | PEqualNP.Outside.L_lib_2946.budget q F} := by
    ext q
    simp only [Set.mem_setOf,budgetL,PEqualNP.Outside.L_lib_2946.budget,ie,ae,se,Nat.add_zero]
    congr!
  have we (F : Finset (Finset V)) : widthL F = PEqualNP.Outside.L_lib_2946.width F := by
    dsimp only [widthL,PEqualNP.Outside.L_lib_2946.width]
    congr!
  have up (F : Finset (Finset (Fin n))) : PEqualNP.Outside.L_lib_2946.budget (PEqualNP.Outside.L_lib_2946.width F) F := by
    obtain ⟨C,bound,ch,cover⟩ := PEqualNP.Outside.L_lib_2946.dilworthCover F
    exact PEqualNP.Outside.L_lib_2946.upper_from C bound ch cover
  by_cases hn : n ≤ 2
  · simpa only [be,we,ite_eq_left hn] using PEqualNP.Outside.L_lib_2946.complete up
  · simpa only [be,we,ite_eq_right hn] using PEqualNP.Outside.L_lib_2946.complete up
