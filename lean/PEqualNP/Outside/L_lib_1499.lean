import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1499_aux

namespace Lib1499Cells
variable {α : Type*} [DecidableEq α]

def meet (P X Y : Finset α) : Finset α := ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
def join (P X Y : Finset α) : Finset α := ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

 theorem mem_meet {P X Y : Finset α} {a : α} :
    a ∈ meet P X Y ↔ (a ∈ X ∧ a ∈ Y ∧ a ∉ P) ∨ ((a ∈ X ∨ a ∈ Y) ∧ a ∈ P) := by
  simp only [meet,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

 theorem mem_join {P X Y : Finset α} {a : α} :
    a ∈ join P X Y ↔ ((a ∈ X ∨ a ∈ Y) ∧ a ∉ P) ∨ (a ∈ X ∧ a ∈ Y ∧ a ∈ P) := by
  simp only [join,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

 theorem meet_subset_union (P X Y : Finset α) : meet P X Y ⊆ X ∪ Y := by
  intro a ha
  rcases mem_meet.mp ha with h | h
  · exact Finset.mem_union_left _ h.1
  · exact Finset.mem_union.mpr h.1

 theorem join_subset_union (P X Y : Finset α) : join P X Y ⊆ X ∪ Y := by
  intro a ha
  rcases mem_join.mp ha with h | h
  · exact Finset.mem_union.mpr h.1
  · exact Finset.mem_union_left _ h.1

def OppositeGroup (P B : Finset α) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (x ∈ P ↔ y ∈ P) → x = y

 theorem group_hit (P B X Y : Finset α) (hB : OppositeGroup P B)
    (hX : (B ∩ X).Nonempty) (hY : (B ∩ Y).Nonempty) :
    (B ∩ meet P X Y).Nonempty ∧ (B ∩ join P X Y).Nonempty := by
  obtain ⟨x,hx⟩ := hX
  obtain ⟨y,hy⟩ := hY
  obtain ⟨hxB,hxX⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyB,hyY⟩ := Finset.mem_inter.mp hy
  by_cases he : x = y
  · subst y
    have hm : x ∈ meet P X Y := by
      apply mem_meet.mpr
      by_cases h : x ∈ P
      · exact Or.inr ⟨Or.inl hxX,h⟩
      · exact Or.inl ⟨hxX,hyY,h⟩
    have hj : x ∈ join P X Y := by
      apply mem_join.mpr
      by_cases h : x ∈ P
      · exact Or.inr ⟨hxX,hyY,h⟩
      · exact Or.inl ⟨Or.inl hxX,h⟩
    exact ⟨⟨x,Finset.mem_inter.mpr ⟨hxB,hm⟩⟩,⟨x,Finset.mem_inter.mpr ⟨hxB,hj⟩⟩⟩
  · by_cases hxp : x ∈ P
    · have hyp : y ∉ P := fun h => he (hB x hxB y hyB ⟨fun _=>h,fun _=>hxp⟩)
      exact ⟨⟨x,Finset.mem_inter.mpr ⟨hxB,mem_meet.mpr (Or.inr ⟨Or.inl hxX,hxp⟩)⟩⟩,
        ⟨y,Finset.mem_inter.mpr ⟨hyB,mem_join.mpr (Or.inl ⟨Or.inr hyY,hyp⟩)⟩⟩⟩
    · have hyp : y ∈ P := by
        by_contra hn
        exact he (hB x hxB y hyB ⟨fun h=>(hxp h).elim,fun h=>(hn h).elim⟩)
      exact ⟨⟨y,Finset.mem_inter.mpr ⟨hyB,mem_meet.mpr (Or.inr ⟨Or.inr hyY,hyp⟩)⟩⟩,
        ⟨x,Finset.mem_inter.mpr ⟨hxB,mem_join.mpr (Or.inl ⟨Or.inl hxX,hxp⟩)⟩⟩⟩

def Cell (H B X : Finset α) : Prop := Disjoint H X ∧ (B ∩ X).Nonempty

 theorem cell_closed (P H B X Y : Finset α) (hB : OppositeGroup P B)
    (hX : Cell H B X) (hY : Cell H B Y) :
    Cell H B (meet P X Y) ∧ Cell H B (join P X Y) := by
  have hd : Disjoint H (X ∪ Y) := Finset.disjoint_union_right.mpr ⟨hX.1,hY.1⟩
  have hh := group_hit P B X Y hB hX.2 hY.2
  exact ⟨⟨hd.mono_right (meet_subset_union P X Y),hh.1⟩,
    ⟨hd.mono_right (join_subset_union P X Y),hh.2⟩⟩

 theorem singleton_obstruction (P : Finset α) (x y : α) (hne : x ≠ y)
    (hcolor : x ∈ P ↔ y ∈ P) :
    meet P {x} {y} = ∅ ∨ join P {x} {y} = ∅ := by
  by_cases hx : x ∈ P
  · right
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases mem_join.mp hz with ⟨hz,hzP⟩ | ⟨hzx,hzy,_⟩
    · rcases hz with hz | hz
      · exact hzP ((Finset.mem_singleton.mp hz).symm ▸ hx)
      · exact hzP ((Finset.mem_singleton.mp hz).symm ▸ hcolor.mp hx)
    · exact hne ((Finset.mem_singleton.mp hzx).symm.trans (Finset.mem_singleton.mp hzy))
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    rcases mem_meet.mp hz with ⟨hzx,hzy,_⟩ | ⟨hz,hzP⟩
    · exact hne ((Finset.mem_singleton.mp hzx).symm.trans (Finset.mem_singleton.mp hzy))
    · rcases hz with hz | hz
      · exact hx (Finset.mem_singleton.mp hz ▸ hzP)
      · exact hx (hcolor.mpr (Finset.mem_singleton.mp hz ▸ hzP))

end Lib1499Cells

namespace Lib1499Cells
variable {α : Type*} [DecidableEq α]

noncomputable def earlier {q : Nat} (G : Fin q → Finset α) (i : Fin q) : Finset α :=
  (Finset.univ.filter (fun j => j < i)).biUnion G

 theorem group_subset_earlier {q : Nat} (G : Fin q → Finset α) {i j : Fin q} (h : i < j) :
    G i ⊆ earlier G j := by
  classical
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,ha⟩

 theorem first_hit {q : Nat} (G : Fin q → Finset α) (X : Finset α)
    (h : ∃ i,(G i ∩ X).Nonempty) : ∃ i,Cell (earlier G i) (G i) X := by
  classical
  let H := Finset.univ.filter (fun i => (G i ∩ X).Nonempty)
  have hH : H.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := H.min' hH
  have hi : i ∈ H := Finset.min'_mem H hH
  refine ⟨i,?_,(Finset.mem_filter.mp hi).2⟩
  apply Finset.disjoint_left.mpr
  intro a ha hx
  obtain ⟨j,hj,ha⟩ := Finset.mem_biUnion.mp ha
  have hji : j < i := (Finset.mem_filter.mp hj).2
  have hjH : j ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨a,Finset.mem_inter.mpr ⟨ha,hx⟩⟩⟩
  exact (not_lt_of_ge (Finset.min'_le H j hjH)) hji

 theorem cell_unique {q : Nat} (G : Fin q → Finset α) (X : Finset α)
    {i j : Fin q} (hi : Cell (earlier G i) (G i) X) (hj : Cell (earlier G j) (G j) X) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨a,ha⟩ := hi.2
    obtain ⟨ha,hx⟩ := Finset.mem_inter.mp ha
    exact (Finset.disjoint_left.mp hj.1 (group_subset_earlier G hij ha) hx).elim
  · exact hij
  · obtain ⟨a,ha⟩ := hj.2
    obtain ⟨ha,hx⟩ := Finset.mem_inter.mp ha
    exact (Finset.disjoint_left.mp hi.1 (group_subset_earlier G hij ha) hx).elim

 theorem first_hit_cover {q : Nat} (A : Finset α) (G : Fin q → Finset α)
    (hcover : Finset.univ.biUnion G = A) (X : Finset α) :
    (A ∩ X).Nonempty ↔ ∃ i,Cell (earlier G i) (G i) X := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨ha,hx⟩ := Finset.mem_inter.mp ha
    rw [←hcover] at ha
    obtain ⟨i,_,hai⟩ := Finset.mem_biUnion.mp ha
    exact first_hit G X ⟨i,a,Finset.mem_inter.mpr ⟨hai,hx⟩⟩
  · rintro ⟨i,_,a,ha⟩
    obtain ⟨ha,hx⟩ := Finset.mem_inter.mp ha
    refine ⟨a,Finset.mem_inter.mpr ⟨?_,hx⟩⟩
    rw [←hcover]
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩

end Lib1499Cells

namespace Lib1499Groups
open Lib1499Cells
variable {α : Type*} [DecidableEq α]

noncomputable def atIndex (S : Finset α) (i : Nat) : Finset α := by
  classical
  exact S.filter (fun x => ∃ h : x ∈ S,(S.equivFin ⟨x,h⟩).val = i)

 theorem mem_atIndex {S : Finset α} {i : Nat} {x : α} :
    x ∈ atIndex S i ↔ ∃ h : x ∈ S,(S.equivFin ⟨x,h⟩).val = i := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨h,he⟩
    exact Finset.mem_filter.mpr ⟨h,h,he⟩

 theorem atIndex_subset (S : Finset α) (i : Nat) : atIndex S i ⊆ S := by
  intro x hx
  exact (mem_atIndex.mp hx).choose

 theorem atIndex_unique {S : Finset α} {i : Nat} {x y : α}
    (hx : x ∈ atIndex S i) (hy : y ∈ atIndex S i) : x = y := by
  obtain ⟨hx,he⟩ := mem_atIndex.mp hx
  obtain ⟨hy,hf⟩ := mem_atIndex.mp hy
  have hh : S.equivFin ⟨x,hx⟩ = S.equivFin ⟨y,hy⟩ := Fin.ext (he.trans hf.symm)
  exact congrArg Subtype.val (S.equivFin.injective hh)

 def width (A P : Finset α) : Nat := max (A ∩ P).card (A \ P).card

noncomputable def group (A P : Finset α) (i : Fin (width A P)) : Finset α :=
  atIndex (A ∩ P) i.val ∪ atIndex (A \ P) i.val

 theorem group_subset (A P : Finset α) (i : Fin (width A P)) : group A P i ⊆ A := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (Finset.mem_inter.mp (atIndex_subset _ _ hx)).1
  · exact (Finset.mem_sdiff.mp (atIndex_subset _ _ hx)).1

 theorem group_opposite (A P : Finset α) (i : Fin (width A P)) : OppositeGroup P (group A P i) := by
  intro x hx y hy hcolor
  rcases Finset.mem_union.mp hx with hx | hx
  · rcases Finset.mem_union.mp hy with hy | hy
    · exact atIndex_unique hx hy
    · have hxp := (Finset.mem_inter.mp (atIndex_subset _ _ hx)).2
      have hyp := (Finset.mem_sdiff.mp (atIndex_subset _ _ hy)).2
      exact (hyp (hcolor.mp hxp)).elim
  · rcases Finset.mem_union.mp hy with hy | hy
    · have hxp := (Finset.mem_sdiff.mp (atIndex_subset _ _ hx)).2
      have hyp := (Finset.mem_inter.mp (atIndex_subset _ _ hy)).2
      exact (hxp (hcolor.mpr hyp)).elim
    · exact atIndex_unique hx hy

 theorem groups_cover (A P : Finset α) : Finset.univ.biUnion (group A P) = A := by
  classical
  apply Finset.Subset.antisymm
  · intro x hx
    obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp hx
    exact group_subset A P i hx
  · intro x hx
    by_cases hp : x ∈ P
    · have hm : x ∈ A ∩ P := Finset.mem_inter.mpr ⟨hx,hp⟩
      let v := (A ∩ P).equivFin ⟨x,hm⟩
      let i : Fin (width A P) := ⟨v.val,v.isLt.trans_le (Nat.le_max_left _ _)⟩
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_left _ ?_⟩
      exact mem_atIndex.mpr ⟨hm,rfl⟩
    · have hm : x ∈ A \ P := Finset.mem_sdiff.mpr ⟨hx,hp⟩
      let v := (A \ P).equivFin ⟨x,hm⟩
      let i : Fin (width A P) := ⟨v.val,v.isLt.trans_le (Nat.le_max_right _ _)⟩
      refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_union_right _ ?_⟩
      exact mem_atIndex.mpr ⟨hm,rfl⟩

noncomputable def bigger (A P : Finset α) : Finset α :=
  if (A \ P).card ≤ (A ∩ P).card then A ∩ P else A \ P

 theorem bigger_card (A P : Finset α) : (bigger A P).card = width A P := by
  unfold bigger width
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))).symm

 theorem bigger_subset (A P : Finset α) : bigger A P ⊆ A := by
  unfold bigger
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.sdiff_subset

 theorem bigger_color (A P : Finset α) {x y : α} (hx : x ∈ bigger A P) (hy : y ∈ bigger A P) :
    x ∈ P ↔ y ∈ P := by
  unfold bigger at hx hy
  split_ifs at hx hy with h
  · exact ⟨fun _ => (Finset.mem_inter.mp hy).2,fun _ => (Finset.mem_inter.mp hx).2⟩
  · exact ⟨fun hp => ((Finset.mem_sdiff.mp hx).2 hp).elim,fun hp => ((Finset.mem_sdiff.mp hy).2 hp).elim⟩

end Lib1499Groups

namespace Lib1499Product
open Lib1499Cells Lib1499Groups

abbrev Word (m k : Nat) := Fin m → Finset (Fin k)

def Legal {m k : Nat} (A : Word m k) (X : Word m k) : Prop :=
  ∀ i,(X i ∩ A i).Nonempty

def Closed {m k : Nat} (P : Word m k) (F : Finset (Word m k)) : Prop :=
  ∀ X ∈ F, ∀ Y ∈ F,
    (fun i => meet (P i) (X i) (Y i)) ∈ F ∧
    (fun i => join (P i) (X i) (Y i)) ∈ F

abbrev Label {m k : Nat} (A P : Word m k) := ∀ i,Fin (width (A i) (P i))

def InCell {m k : Nat} (A P : Word m k) (z : Label A P) (X : Word m k) : Prop :=
  ∀ i,Cell (earlier (group (A i) (P i)) (z i)) (group (A i) (P i) (z i)) (X i)

 theorem label_exists {m k : Nat} (A P : Word m k) (X : Word m k) :
    Legal A X ↔ ∃ z : Label A P,InCell A P z X := by
  classical
  constructor
  · intro h
    have hh (i : Fin m) : ∃ j,Cell (earlier (group (A i) (P i)) j) (group (A i) (P i) j) (X i) :=
      (first_hit_cover (A i) (group (A i) (P i)) (groups_cover (A i) (P i)) (X i)).mp
        (by simpa only [Finset.inter_comm] using h i)
    choose z hz using hh
    exact ⟨z,hz⟩
  · rintro ⟨z,hz⟩ i
    have hh := (first_hit_cover (A i) (group (A i) (P i)) (groups_cover (A i) (P i)) (X i)).mpr ⟨z i,hz i⟩
    simpa only [Finset.inter_comm] using hh

 theorem label_unique {m k : Nat} (A P : Word m k) (X : Word m k)
    {z w : Label A P} (hz : InCell A P z X) (hw : InCell A P w X) : z = w := by
  funext i
  exact cell_unique _ _ (hz i) (hw i)

 theorem cell_operations {m k : Nat} (A P : Word m k) (z : Label A P) (X Y : Word m k)
    (hX : InCell A P z X) (hY : InCell A P z Y) :
    InCell A P z (fun i => meet (P i) (X i) (Y i)) ∧
    InCell A P z (fun i => join (P i) (X i) (Y i)) := by
  have hh (i : Fin m) := cell_closed (P i) _ _ (X i) (Y i)
    (group_opposite (A i) (P i) (z i)) (hX i) (hY i)
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩

 theorem card_label {m k : Nat} (A P : Word m k) :
    Fintype.card (Label A P) = Finset.univ.prod (fun i => width (A i) (P i)) := by
  simp only [Fintype.card_pi,Fintype.card_fin]

 theorem upper {m k r : Nat} (A P : Word m k)
    (h : Finset.univ.prod (fun i => width (A i) (P i)) ≤ r) :
    ∃ U : Fin r → Finset (Word m k), (∀ j,Closed P (U j)) ∧
      (∀ X,Legal A X ↔ ∃ j,X ∈ U j) ∧
      (∀ i j,i ≠ j → Disjoint (U i) (U j)) := by
  classical
  have hc : Fintype.card (Label A P) ≤ r := (card_label A P).trans_le h
  let e : Label A P ↪ Fin r :=
    ⟨fun z => ⟨(Fintype.equivFin (Label A P) z).val,(Fintype.equivFin (Label A P) z).isLt.trans_le hc⟩,
      by
        intro z w he
        apply (Fintype.equivFin (Label A P)).injective
        exact Fin.ext (congrArg (fun x : Fin r => x.val) he)⟩
  let U : Fin r → Finset (Word m k) := fun j => Finset.univ.filter (fun X => ∃ z,e z = j ∧ InCell A P z X)
  have memU (j : Fin r) (X : Word m k) : X ∈ U j ↔ ∃ z,e z = j ∧ InCell A P z X := by
    simp only [U,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨U,?_,?_,?_⟩
  · intro j X hX Y hY
    obtain ⟨z,hz,hX⟩ := (memU j X).mp hX
    obtain ⟨w,hw,hY⟩ := (memU j Y).mp hY
    have he : w = z := e.injective (hw.trans hz.symm)
    subst w
    have hh := cell_operations A P z X Y hX hY
    exact ⟨(memU _ _).mpr ⟨z,hz,hh.1⟩,(memU _ _).mpr ⟨z,hz,hh.2⟩⟩
  · intro X
    constructor
    · intro hX
      obtain ⟨z,hz⟩ := (label_exists A P X).mp hX
      exact ⟨e z,(memU _ _).mpr ⟨z,rfl,hz⟩⟩
    · rintro ⟨j,hj⟩
      obtain ⟨z,_,hz⟩ := (memU _ _).mp hj
      exact (label_exists A P X).mpr ⟨z,hz⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro X hi hj
    obtain ⟨z,hz,hi⟩ := (memU _ _).mp hi
    obtain ⟨w,hw,hj⟩ := (memU _ _).mp hj
    have he : z = w := label_unique A P X hi hj
    exact hij (hz.symm.trans ((congrArg e he).trans hw))

abbrev Choice {m k : Nat} (A P : Word m k) := ∀ i,↥(bigger (A i) (P i))

def choiceWord {m k : Nat} {A P : Word m k} (c : Choice A P) : Word m k := fun i => {(c i).val}

 theorem choice_legal {m k : Nat} (A P : Word m k) (c : Choice A P) : Legal A (choiceWord c) := by
  intro i
  exact ⟨(c i).val,Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,bigger_subset _ _ (c i).property⟩⟩

 theorem closed_choice_unique {m k : Nat} (A P : Word m k) (F : Finset (Word m k))
    (hf : Closed P F) (hl : ∀ X ∈ F,Legal A X) (c d : Choice A P)
    (hc : choiceWord c ∈ F) (hd : choiceWord d ∈ F) : c = d := by
  funext i
  apply Subtype.ext
  by_contra hne
  have hcolor := bigger_color (A i) (P i) (c i).property (d i).property
  have ho := singleton_obstruction (P i) (c i).val (d i).val hne hcolor
  obtain ⟨hm,hj⟩ := hf (choiceWord c) hc (choiceWord d) hd
  rcases ho with he | he
  · have hh := hl _ hm i
    change (meet (P i) {(c i).val} {(d i).val} ∩ A i).Nonempty at hh
    rw [he,Finset.empty_inter] at hh
    exact Finset.not_nonempty_empty hh
  · have hh := hl _ hj i
    change (join (P i) {(c i).val} {(d i).val} ∩ A i).Nonempty at hh
    rw [he,Finset.empty_inter] at hh
    exact Finset.not_nonempty_empty hh

 theorem card_choice {m k : Nat} (A P : Word m k) :
    Fintype.card (Choice A P) = Finset.univ.prod (fun i => width (A i) (P i)) := by
  simp only [Fintype.card_pi,Fintype.card_coe,bigger_card]

 theorem lower {m k r : Nat} (A P : Word m k) (U : Fin r → Finset (Word m k))
    (hclosed : ∀ j,Closed P (U j)) (hcover : ∀ X,Legal A X ↔ ∃ j,X ∈ U j) :
    Finset.univ.prod (fun i => width (A i) (P i)) ≤ r := by
  classical
  have hc (c : Choice A P) : ∃ j,choiceWord c ∈ U j := (hcover _).mp (choice_legal A P c)
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro c d he
    have hh : choiceWord c ∈ U (f d) := he ▸ hf c
    exact closed_choice_unique A P (U (f d)) (hclosed _)
      (fun X hX => (hcover X).mpr ⟨f d,hX⟩) c d hh (hf d)
  have h := Fintype.card_le_of_injective f hinj
  simpa only [card_choice,Fintype.card_fin] using h

 theorem criterion {m k : Nat} (A P : Word m k) (r : Nat) (separate : Bool) :
    (∃ U : Fin r → Finset (Word m k), (∀ j,Closed P (U j)) ∧
      (∀ X,Legal A X ↔ ∃ j,X ∈ U j) ∧
      (separate = true → ∀ i j,i ≠ j → Disjoint (U i) (U j))) ↔
    Finset.univ.prod (fun i => width (A i) (P i)) ≤ r := by
  constructor
  · rintro ⟨U,hc,hu,_⟩
    exact lower A P U hc hu
  · intro h
    obtain ⟨U,hc,hu,hd⟩ := upper A P h
    exact ⟨U,hc,hu,fun _ => hd⟩

end Lib1499Product

end PEqualNP.Outside.L_lib_1499_aux

open PEqualNP.Outside.L_lib_1499_aux in
theorem PEqualNP.Outside.L_lib_1499 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let meet := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)
  let join := fun {k : Nat} (P X Y : Finset (Fin k)) => ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)
  ∀ (m k : Nat) (A P : Fin m → Finset (Fin k)) (r : Nat) (separate : Bool),
  let W := Fin m → Finset (Fin k)
  let legal := fun (X : W) => ∀ i, (X i ∩ A i).Nonempty
  let closed := fun (F : Finset W) => ∀ X ∈ F, ∀ Y ∈ F,
    (fun i => meet (P i) (X i) (Y i)) ∈ F ∧ (fun i => join (P i) (X i) (Y i)) ∈ F
  (∃ U : Fin r → Finset W, (∀ j, closed (U j)) ∧
    (∀ X, legal X ↔ ∃ j, X ∈ U j) ∧
    (separate=true → ∀ i j, i ≠ j → Disjoint (U i) (U j))) ↔
  Finset.univ.prod (fun i => max (A i ∩ P i).card (A i \ P i).card) ≤ r
:= by
  classical
  dsimp only
  intro m k A P r separate
  have hdec : (fun a b : Fin k => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin k)) := Subsingleton.elim _ _
  simp +instances only [hdec]
  have hall := Lib1499Product.criterion A P r separate
  unfold Lib1499Product.Legal Lib1499Product.Closed Lib1499Cells.meet Lib1499Cells.join
    Lib1499Groups.width at hall
  convert hall using 1
