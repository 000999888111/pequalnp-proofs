import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2629
theorem paidGroup {k : Nat} (X A : Finset (Fin k)) (right : Bool)
    (ports : ∀ z, z∉X → z∈A) (edges : ∀ z, right=false → z∈A) :
    (k : Int) - ((X.card-1 : Nat) : Int) ≤ (A.card : Int) + (if right then 1 else 0) := by
  have ub : X.card ≤ k := by simpa using Finset.card_le_univ X
  have le : k-X.card ≤ A.card := by
    have sub : Xᶜ ⊆ A := fun z h => ports z (Finset.mem_compl.mp h)
    simpa [Finset.card_compl] using Finset.card_le_card sub
  cases right with
  | false =>
    have full : A=Finset.univ := Finset.eq_univ_of_forall (fun z => edges z rfl)
    simp [full]
  | true => simp; omega
theorem chosenGroup {k : Nat} (X : Finset (Fin k)) :
    (k : Int) - ((X.card-1 : Nat) : Int) = (Xᶜ.card : Int) + (if X.Nonempty then 1 else 0) := by
  rw [Finset.card_compl,Fintype.card_fin]
  have ub : X.card ≤ k := by simpa using Finset.card_le_univ X
  by_cases h : X.Nonempty
  · have pos := Finset.card_pos.mpr h
    rw [if_pos h]
    omega
  · have z := Finset.not_nonempty_iff_eq_empty.mp h
    simp [z]
def Host (n l r : Nat) (v : Fin n → Nat) (price : Finset (Fin n) → Int) : Prop :=
  ∃ (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → Nat) (z : Fin r → Nat) (c : Nat),
    ∀ X : Finset (Fin n),
      let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
        ∀ e ∈ E, e.1∈A ∨ e.2.elim (fun i => i∈X) (fun h => h∈B)
      let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => ((A.sum u+X.sum v+B.sum z : Nat):Int)
      (∃ A B, legal A B ∧ cost A B=(c:Int)+price X) ∧ ∀ A B, legal A B → (c:Int)+price X ≤ cost A B
def portion {b : Nat} {k : Fin b → Nat} (idx : (Σ g, Fin (k g)) ≃ Fin (Fintype.card (Σ g, Fin (k g))))
    (X : Finset (Fin (Fintype.card (Σ g, Fin (k g))))) (g : Fin b) : Finset (Fin (k g)) :=
  Finset.univ.filter (fun i => idx ⟨g,i⟩∈X)
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
def weightOf {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (y : B) : Nat :=
  ∑ x, if f x=y then 1 else 0
theorem costOf {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (T : Finset B) :
    T.sum (weightOf f) = ∑ x : A, if f x∈T then 1 else 0 := by
  unfold weightOf
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp
theorem upperHost {b : Nat} (k : Fin b → Nat) (idx : (Σ g, Fin (k g)) ≃ Fin (Fintype.card (Σ g, Fin (k g))))
    (v : Fin (Fintype.card (Σ g, Fin (k g))) → Nat) {l r : Nat} (hl : (∑ g, k g) ≤ l) (hr : b ≤ r) :
    Host _ l r v (fun X => ((X.sum v : Nat):Int) - ∑ g, (((portion idx X g).card-1 : Nat):Int)) := by
  classical
  let P := Σ g, Fin (k g)
  let K := Fintype.card P
  have eqK : K=∑ g, k g := by simp [K,P,Fintype.card_sigma]
  let left (z : P) : Fin l := Fin.castLE (show K ≤ l by rw [eqK]; exact hl) (idx z)
  let right (g : Fin b) : Fin r := Fin.castLE hr g
  have li : Function.Injective left := fun _ _ h => idx.injective (Fin.ext (congrArg (fun a : Fin l => a.val) h))
  have ri : Function.Injective right := fun _ _ h => Fin.ext (congrArg (fun a : Fin r => a.val) h)
  let port (z : P) : Fin l × (Fin K ⊕ Fin r) := (left z,Sum.inl (idx z))
  let hidden (z : P) : Fin l × (Fin K ⊕ Fin r) := (left z,Sum.inr (right z.1))
  let E := Finset.univ.image port ∪ Finset.univ.image hidden
  refine ⟨E,weightOf left,weightOf right,K,?_⟩
  intro X
  let sel (A : Finset (Fin l)) (g : Fin b) := Finset.univ.filter (fun i : Fin (k g) => left ⟨g,i⟩∈A)
  have cA (A) : A.sum (weightOf left) = ∑ g, (sel A g).card := by
    rw [costOf,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro g _
    exact Finset.sum_boole _ _
  have cB (B : Finset (Fin r)) : B.sum (weightOf right) = ∑ g, if right g∈B then 1 else 0 := costOf _ _
  let Xg := portion idx X
  let A0 := (Finset.univ.filter (fun z : P => idx z∉X)).image left
  let B0 := (Finset.univ.filter (fun g : Fin b => (Xg g).Nonempty)).image right
  have ml (z : P) : left z ∈ A0 ↔ idx z∉X := by simp [A0,li.eq_iff]
  have mr (g) : right g ∈ B0 ↔ (Xg g).Nonempty := by simp [B0,ri.eq_iff]
  have groupSel (g) : sel A0 g=(Xg g)ᶜ := by ext i; simp [sel,ml,Xg,portion]
  have pMem (z : P) : port z∈E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hMem (z : P) : hidden z∈E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  constructor
  · refine ⟨A0,B0,?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hp|hh
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hp
        by_cases hx : idx z∈X
        · exact .inr hx
        · exact .inl ((ml z).mpr hx)
      · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hh
        by_cases hx : idx z∈X
        · exact .inr ((mr z.1).mpr ⟨z.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩)
        · exact .inl ((ml z).mpr hx)
    · have cg (g) := chosenGroup (Xg g)
      have eq := Finset.sum_congr (s₁:=Finset.univ) rfl (fun g _ => cg g)
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at eq
      dsimp only
      rw [cA,cB]
      simp only [Nat.cast_add,Nat.cast_sum,groupSel,mr,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,eqK]
      change _ = _ + (_ - ∑ g, (((Xg g).card-1:Nat):Int))
      push_cast
      linarith
  · intro A B legal
    have bounds (g : Fin b) := paidGroup (Xg g) (sel A g) (decide (right g∈B))
      (by
        intro i hi
        have e := legal (port ⟨g,i⟩) (pMem _)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,e.resolve_right ?_⟩
        exact fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      (by
        intro i hi
        have e := legal (hidden ⟨g,i⟩) (hMem _)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.resolve_right (by change right g∉B; simpa using hi)⟩)
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => bounds g)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,decide_eq_true_eq] at sum
    dsimp only
    rw [cA,cB]
    simp only [Nat.cast_add,Nat.cast_sum,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero,eqK]
    change _ + (_ - ∑ g, (((Xg g).card-1:Nat):Int)) ≤ _
    push_cast
    linarith
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
def Covers {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (X : Finset (Fin n)) (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ e∈E, e.1∈A ∨ e.2.elim (fun i => i∈X) (fun h => h∈B)
def fee {l r : Nat} (u : Fin l → Nat) (z : Fin r → Nat) (A : Finset (Fin l)) (B : Finset (Fin r)) := A.sum u+B.sum z
def optimal {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → Nat) (z : Fin r → Nat)
    (X : Finset (Fin n)) (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  Covers E X A B ∧ ∀ C D, Covers E X C D → fee u z A B ≤ fee u z C D
theorem latticeLegal {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {X Y : Finset (Fin n)}
    {A C : Finset (Fin l)} {B D : Finset (Fin r)} (xy : X ⊆ Y)
    (h : Covers E X A B) (g : Covers E Y C D) :
    Covers E X (A∪C) (B∩D) ∧ Covers E Y (A∩C) (B∪D) := by
  constructor <;> intro e he <;> have a := h e he <;> have c := g e he <;>
    rcases e with ⟨i,p|q⟩ <;> simp_all [Finset.mem_union,Finset.mem_inter] <;> tauto
theorem latticeOpt {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {X Y : Finset (Fin n)}
    {u : Fin l → Nat} {z : Fin r → Nat} {A C : Finset (Fin l)} {B D : Finset (Fin r)}
    (xy : X ⊆ Y) (h : optimal E u z X A B) (g : optimal E u z Y C D) :
    optimal E u z X (A∪C) (B∩D) ∧ optimal E u z Y (A∩C) (B∪D) := by
  obtain ⟨hx,hy⟩ := latticeLegal xy h.1 g.1
  have le := h.2 _ _ hx
  have ge := g.2 _ _ hy
  have swap : fee u z A B + fee u z C D = fee u z (A∪C) (B∩D) + fee u z (A∩C) (B∪D) := by
    have a : (A∪C).sum u + (A∩C).sum u=A.sum u+C.sum u := Finset.sum_union_inter
    have b : (B∪D).sum z + (B∩D).sum z=B.sum z+D.sum z := Finset.sum_union_inter
    unfold fee
    omega
  exact ⟨⟨hx,fun _ _ w => (show fee u z (A∪C) (B∩D) = fee u z A B by omega) ▸ h.2 _ _ w⟩,
    ⟨hy,fun _ _ w => (show fee u z (A∩C) (B∪D) = fee u z C D by omega) ▸ g.2 _ _ w⟩⟩
def leastRight {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → Nat) (z : Fin r → Nat)
    (X : Finset (Fin n)) (B : Finset (Fin r)) : Prop :=
  (∃ A, optimal E u z X A B) ∧ ∀ C D, optimal E u z X C D → B ⊆ D
theorem leastExists {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {X : Finset (Fin n)}
    {u : Fin l → Nat} {z : Fin r → Nat} (h : ∃ A B, optimal E u z X A B) : ∃ B, leastRight E u z X B := by
  classical
  let pred (d : Nat) := ∃ A B, optimal E u z X A B ∧ B.card=d
  have ex : ∃ d, pred d := by obtain ⟨A,B,hab⟩ := h; exact ⟨_,A,B,hab,rfl⟩
  obtain ⟨A,B,opt,size⟩ := Nat.find_spec ex
  refine ⟨B,⟨A,opt⟩,?_⟩
  intro C D good
  have inter := (latticeOpt (Finset.Subset.refl X) opt good).1
  have le := Nat.find_min' ex (show pred (B∩D).card from ⟨_,_,inter,rfl⟩)
  rw [← size] at le
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : B∩D ⊆ B) le
  exact eq ▸ (Finset.inter_subset_right : B∩D ⊆ D)
theorem leastMono {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {X Y : Finset (Fin n)}
    {u : Fin l → Nat} {z : Fin r → Nat} {B D : Finset (Fin r)}
    (xy : X ⊆ Y) (h : leastRight E u z X B) (g : leastRight E u z Y D) : B ⊆ D := by
  obtain ⟨A,oa⟩ := h.1
  obtain ⟨C,oc⟩ := g.1
  exact (h.2 _ _ (latticeOpt xy oa oc).1).trans Finset.inter_subset_right
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
noncomputable def forced {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (X : Finset (Fin n)) (B : Finset (Fin r)) :
    Finset (Fin l) := by
  classical
  exact Finset.univ.filter (fun a => ∃ e∈E, e.1=a ∧ ¬e.2.elim (fun j => j∈X) (fun q => q∈B))
theorem forcedIff {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (X : Finset (Fin n))
    (A : Finset (Fin l)) (B : Finset (Fin r)) : Covers E X A B ↔ forced E X B ⊆ A := by
  classical
  constructor
  · intro h a ha
    obtain ⟨e,he,rfl,bad⟩ := (Finset.mem_filter.mp ha).2
    exact (h e he).resolve_right bad
  · intro sub e he
    by_cases h : e.2.elim (fun j => j∈X) (fun q => q∈B)
    · exact Or.inr h
    · exact Or.inl (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,rfl,h⟩))
theorem forcedOptimal {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {X : Finset (Fin n)}
    {u : Fin l → Nat} {z : Fin r → Nat} {A : Finset (Fin l)} {B : Finset (Fin r)}
    (h : optimal E u z X A B) : optimal E u z X (forced E X B) B := by
  have sub := (forcedIff _ _ _ _).mp h.1
  have le : (forced E X B).sum u ≤ A.sum u := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  exact ⟨(forcedIff _ _ _ _).mpr (fun _ hx => hx), fun C D hc =>
    (Nat.add_le_add_right le _).trans (h.2 C D hc)⟩
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
def Law {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → Nat) (z : Fin r → Nat)
    (w : Finset (Fin n) → Int) := ∀ X, (∃ A B, optimal E u z X A B) ∧
    ∀ A B, optimal E u z X A B → ((fee u z A B : Nat):Int)=w X
theorem hostLaw {n l r : Nat} (v : Fin n → Nat) (reb : Finset (Fin n) → Int)
    (h : Host n l r v (fun X => ((X.sum v : Nat):Int)-reb X)) :
    ∃ E u z, ∃ c : Nat, Law (l:=l) (r:=r) E u z (fun X => (c:Int)-reb X) := by
  obtain ⟨E,u,z,c,h⟩ := h
  refine ⟨E,u,z,c,fun X => ?_⟩
  obtain ⟨⟨A,B,ok,eq⟩,all⟩ := h X
  dsimp only at eq all
  simp only [Nat.cast_add] at eq all
  have best : optimal E u z X A B := by
    refine ⟨ok,fun C D hc => ?_⟩
    have cmp := all C D hc
    unfold fee
    omega
  refine ⟨⟨A,B,best⟩,fun C D hc => ?_⟩
  have le := best.2 C D hc.1
  have ge := hc.2 A B ok
  change (fee u z C D : Int) = (c:Int)-reb X
  unfold fee at *
  omega
def nb {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (a : Fin l) :=
  Finset.univ.filter (fun i => (a,Sum.inl i) ∈ E)
theorem gainWitness {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {u : Fin l → Nat} {z : Fin r → Nat}
    {w : Finset (Fin n) → Int} (h : Law E u z w) {X : Finset (Fin n)} (p : Fin n)
    (gain : w (insert p X) < w X) : ∃ a, p∈nb E a ∧ nb E a ⊆ insert p X := by
  classical
  obtain ⟨A,B,opt⟩ := (h (insert p X)).1
  obtain ⟨C,D,old⟩ := (h X).1
  by_contra! no
  have legal : Covers E X A B := by
    rintro ⟨a,i|q⟩ edge
    · by_cases present : a∈A
      · exact Or.inl present
      · have sub : nb E a ⊆ insert p X := by
          intro j hj
          exact (opt.1 (a,Sum.inl j) (Finset.mem_filter.mp hj).2).resolve_left present
        have hi := sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩)
        rcases Finset.mem_insert.mp hi with hp|hx
        · subst i
          exact False.elim ((no a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩)) sub)
        · exact Or.inr hx
    · exact opt.1 (a,Sum.inr q) edge
  have bad := old.2 A B legal
  have ex := (h X).2 C D old
  have ey := (h _).2 A B opt
  omega
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
theorem manyWitness {k n l : Nat} (hk : 3≤k) (f : Fin k → Fin n) (inj : Function.Injective f)
    (N : Fin l → Finset (Fin n))
    (pair : ∀ i j, i≠j → ∃ a, f i∈N a ∧ N a ⊆ {f i,f j}) :
    ∃ g : Fin k → Fin l, Function.Injective g ∧
      ∀ i, (N (g i)).Nonempty ∧ ∀ x∈N (g i), x ∈ Set.range f := by
  classical
  by_cases all : ∀ i, ∃ a, N a={f i}
  · choose g hg using all
    refine ⟨g,fun i j h => inj ?_,?_⟩
    · have same : ({f i} : Finset _)={f j} := (hg i).symm.trans ((congrArg N h).trans (hg j))
      simpa using same
    · intro i
      rw [hg]
      exact ⟨Finset.singleton_nonempty _,fun x hx => ⟨i,(Finset.mem_singleton.mp hx).symm⟩⟩
  · push_neg at all
    obtain ⟨i,missing⟩ := all
    let a : Fin k := ⟨if i.val=0 then 1 else 0,by split <;> omega⟩
    let b : Fin k := ⟨if i.val=2 then 1 else 2,by split <;> omega⟩
    have ai : a≠i := by intro e; have := congrArg Fin.val e; dsimp [a] at this; split at this <;> omega
    have bi : b≠i := by intro e; have := congrArg Fin.val e; dsimp [b] at this; split at this <;> omega
    have ab : a≠b := by intro e; have := congrArg Fin.val e; dsimp [a,b] at this; split at this <;> split at this <;> omega
    obtain ⟨w,aw,wb⟩ := pair a b ab
    have wi : f i ∉ N w := by
      intro h
      have mem := wb h
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with h|h
      · exact ai (inj h).symm
      · exact bi (inj h).symm
    have per (j : Fin k) : ∃ v : Fin l, if j=i then v=w else N v={f i,f j} := by
      by_cases eq : j=i
      · exact ⟨w,by simp [eq]⟩
      · obtain ⟨v,hv,sub⟩ := pair i j (Ne.symm eq)
        refine ⟨v,?_⟩
        rw [if_neg eq]
        apply Finset.Subset.antisymm sub
        intro x hx
        have hj : f j ∈ N v := by
          by_contra no
          apply missing v
          ext y
          constructor
          · intro hy
            have m := sub hy
            simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
            exact m.resolve_right (fun e => no (e ▸ hy))
          · intro hy
            simpa [Finset.mem_singleton.mp hy] using hv
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
    choose g hg using per
    have equal : g i=w := by simpa using hg i
    have eq (j) (h : j≠i) : N (g j)={f i,f j} := by simpa [h] using hg j
    have diff (j) (h : j≠i) : g j≠g i := by
      intro e
      apply wi
      rw [← equal,← e,eq _ h]
      simp
    refine ⟨g,?_,?_⟩
    · intro j z h
      by_cases ji : j=i
      · subst j
        exact Classical.byContradiction fun ne => diff z (Ne.symm ne) h.symm
      by_cases zi : z=i
      · subst z
        exact False.elim (diff j ji h)
      have mem : f j∈N (g j) := by rw [eq _ ji]; simp
      rw [h,eq _ zi] at mem
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      exact inj (mem.resolve_left (fun e => ji (inj e)))
    · intro j
      by_cases ji : j=i
      · subst j
        rw [equal]
        refine ⟨⟨_,aw⟩,fun x hx => ?_⟩
        rcases Finset.mem_insert.mp (wb hx) with h|h
        · exact ⟨a,h.symm⟩
        · exact ⟨b,(Finset.mem_singleton.mp h).symm⟩
      · rw [eq _ ji]
        refine ⟨⟨_,Finset.mem_insert_self _ _⟩,fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with h|h
        · exact ⟨i,h.symm⟩
        · exact ⟨j,(Finset.mem_singleton.mp h).symm⟩
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
abbrev Num {b : Nat} (k : Fin b → Nat) := Fintype.card (Σ g, Fin (k g))
abbrev Labels {b : Nat} (k : Fin b → Nat) := (Σ g, Fin (k g)) ≃ Fin (Num k)
def nameOf {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) (i : Fin (k g)) := idx ⟨g,i⟩
theorem nameInj {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) : Function.Injective (nameOf idx g) :=
  fun _ _ h => Fin.ext (congrArg (fun p : Σ g, Fin (k g) => p.2.val) (idx.injective h))
def names {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) (S : Finset (Fin (k g))) := S.image (nameOf idx g)
def rebate {b : Nat} {k : Fin b → Nat} (idx : Labels k) (X : Finset (Fin (Num k))) : Int :=
  ∑ g, (((portion idx X g).card-1 : Nat):Int)
theorem rebateAdd {b : Nat} {k : Fin b → Nat} (idx : Labels k) (X : Finset (Fin (Num k))) (g : Fin b)
    (fresh : portion idx X g=∅) (S : Finset (Fin (k g))) :
    rebate idx (X ∪ names idx g S)=rebate idx X+((S.card-1:Nat):Int) := by
  classical
  have other (q : Fin b) (ne : q≠g) : portion idx (X∪names idx g S) q=portion idx X q := by
    ext a
    have no : nameOf idx q a∉names idx g S := by
      rintro h
      obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h
      exact ne (congrArg Sigma.fst (idx.injective eq)).symm
    simp [portion,← show nameOf idx q a=idx ⟨q,a⟩ from rfl,no]
  have own : portion idx (X∪names idx g S) g=S := by
    ext a
    have nx : idx ⟨g,a⟩∉X := by
      intro h
      have h' : a∈portion idx X g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      rw [fresh] at h'
      exact Finset.notMem_empty _ h'
    simp [portion,names,nameOf,nx,idx.injective.eq_iff]
  unfold rebate
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ g),own,← Finset.sum_erase_add _ (fun q => (((portion idx X q).card-1:Nat):Int)) (Finset.mem_univ g)]
  rw [fresh]
  simp only [Finset.card_empty,Nat.zero_sub,Nat.cast_zero,add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [other q (Finset.mem_erase.mp hq).1]
theorem leftLower {b l r : Nat} {k : Fin b → Nat} (idx : Labels k) (sizes : ∀ g,3≤k g)
    {E : Finset (Fin l × (Fin (Num k) ⊕ Fin r))} {u : Fin l → Nat} {z : Fin r → Nat}
    (c : Nat) (law : Law E u z (fun X => (c:Int)-rebate idx X)) : (∑ g,k g) ≤ l := by
  classical
  have score (g : Fin b) (S : Finset (Fin (k g))) : rebate idx (names idx g S)=((S.card-1:Nat):Int) := by
    simpa [rebate,portion] using rebateAdd idx ∅ g (by simp [portion]) S
  have each (g : Fin b) := manyWitness (sizes g) (nameOf idx g) (nameInj idx g) (nb E) (by
    intro i j ne
    apply gainWitness law (nameOf idx g i)
    have single := score g {j}
    have both := score g {i,j}
    simp [names,ne,Finset.card_insert_of_notMem] at single both
    omega)
  choose map inj extra using each
  let f (p : Σ g, Fin (k g)) := map p.1 p.2
  have inject : Function.Injective f := by
    rintro ⟨g,a⟩ ⟨h,d⟩ eq
    change map g a=map h d at eq
    obtain ⟨e,he⟩ := (extra g a).1
    obtain ⟨v,hv⟩ := (extra g a).2 e he
    obtain ⟨w,hw⟩ := (extra h d).2 e (eq ▸ he)
    have groups := congrArg Sigma.fst (idx.injective (hv.trans hw.symm))
    change g=h at groups
    subst h
    rw [inj g eq]
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective _ inject
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
theorem forcedAnti {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (B : Finset (Fin r))
    {X Y : Finset (Fin n)} (h : X ⊆ Y) : forced E Y B ⊆ forced E X B := by
  classical
  intro a ha
  obtain ⟨⟨x,p|q⟩,e,rfl,bad⟩ := (Finset.mem_filter.mp ha).2
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(x,Sum.inl p),e,rfl,fun hp => bad (h hp)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(x,Sum.inr q),e,rfl,bad⟩
theorem forcedInter {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (B : Finset (Fin r))
    (X Y : Finset (Fin n)) : forced E (X∩Y) B=forced E X B ∪ forced E Y B := by
  classical
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨⟨i,p|q⟩,e,rfl,bad⟩ := (Finset.mem_filter.mp ha).2
    · by_cases h : p∈X
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(i,Sum.inl p),e,rfl,fun hp => bad (Finset.mem_inter.mpr ⟨h,hp⟩)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(i,Sum.inl p),e,rfl,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(i,Sum.inr q),e,rfl,bad⟩)
  · exact Finset.union_subset (forcedAnti _ _ Finset.inter_subset_left) (forcedAnti _ _ Finset.inter_subset_right)
theorem cubeUnion {l : Nat} (u : Fin l → Nat) (F A B C : Finset (Fin l))
    (a : F ⊆ A) (b : F ⊆ B) (c : F ⊆ C) :
    F.sum u + (A∪B).sum u + (A∪C).sum u + (B∪C).sum u ≤ A.sum u + B.sum u + C.sum u + (A∪B∪C).sum u := by
  classical
  let v (S : Finset (Fin l)) (i : Fin l) := if i∈S then u i else 0
  have eq (S : Finset (Fin l)) : S.sum u = ∑ i, v S i := by simp [v,← Finset.sum_filter]
  simp only [eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i∈F
  · have ha := a h
    have hb := b h
    have hc := c h
    simp [v,h,ha,hb,hc]
  · by_cases ha : i∈A <;> by_cases hb : i∈B <;> by_cases hc : i∈C <;> simp [v,h,ha,hb,hc] <;> omega
theorem cubeFee {n l r : Nat} (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → Nat) (z : Fin r → Nat) (B : Finset (Fin r))
    (T A C D : Finset (Fin n)) (a : A⊆T) (c : C⊆T) (d : D⊆T) :
    let f := fun X => fee u z (forced E X B) B
    f T + f (A∩C) + f (A∩D) + f (C∩D) ≤ f A + f C + f D + f (A∩C∩D) := by
  have bound := cubeUnion u _ _ _ _ (forcedAnti E B a) (forcedAnti E B c) (forcedAnti E B d)
  dsimp only
  simp only [fee,forcedInter]
  convert Nat.add_le_add_right bound (4*B.sum z) using 1 <;> ring
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
theorem obstructTriple {n l r : Nat} {E : Finset (Fin l × (Fin n ⊕ Fin r))} {u : Fin l → Nat} {z : Fin r → Nat}
    (family : Finset (Fin 3) → Finset (Fin n)) (mono : Monotone family)
    (inter : ∀ S T, family (S∩T)=family S∩family T)
    (B : Finset (Fin r)) (q : Int)
    (value : ∀ S, (fee u z (forced E (family S) B) B : Int) = q-((S.card-1:Nat):Int)) : False := by
  let a : Finset (Fin 3) := {0,1}
  let c : Finset (Fin 3) := {0,2}
  let d : Finset (Fin 3) := {1,2}
  have bnd := cubeFee E u z B (family Finset.univ) (family a) (family c) (family d)
    (mono (Finset.subset_univ _)) (mono (Finset.subset_univ _)) (mono (Finset.subset_univ _))
  dsimp only at bnd
  simp only [← inter] at bnd
  have h : ((fee u z (forced E (family Finset.univ) B) B : Nat):Int) + fee u z (forced E (family (a∩c)) B) B
      + fee u z (forced E (family (a∩d)) B) B + fee u z (forced E (family (c∩d)) B) B ≤
      fee u z (forced E (family a) B) B + (fee u z (forced E (family c) B) B : Int) +
      fee u z (forced E (family d) B) B + fee u z (forced E (family (a∩c∩d)) B) B := by exact_mod_cast bnd
  simp only [value] at h
  have counts : Finset.univ.card (α:=Fin 3)=3 ∧ a.card=2 ∧ c.card=2 ∧ d.card=2 ∧
      (a∩c).card=1 ∧ (a∩d).card=1 ∧ (c∩d).card=1 ∧ (a∩c∩d).card=0 := by decide
  obtain ⟨one,two,three,four,five,six,seven,eight⟩ := counts
  rw [one,two,three,four,five,six,seven,eight] at h
  omega
def prefixPins {b : Nat} {k : Fin b → Nat} (idx : Labels k) (t : Nat) :=
  Finset.univ.filter (fun i => (idx.symm i).1.val<t)
theorem prefixMonotone {b : Nat} {k : Fin b → Nat} (idx : Labels k) : Monotone (prefixPins idx) := by
  intro a b ab z hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans_le ab⟩
def sample {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) (hk : 3≤k g) (S : Finset (Fin 3)) :=
  prefixPins idx g.val ∪ names idx g (S.image (Fin.castLE hk))
theorem sampleInter {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) (hk : 3≤k g) (S T : Finset (Fin 3)) :
    sample idx g hk (S∩T) = sample idx g hk S ∩ sample idx g hk T := by
  unfold sample names
  rw [Finset.image_inter _ _ (Fin.castLE_injective _),Finset.image_inter _ _ (nameInj idx g)]
  ext x
  simp only [Finset.mem_union,Finset.mem_inter]
  tauto
theorem sampleValue {b : Nat} {k : Fin b → Nat} (idx : Labels k) (g : Fin b) (hk : 3≤k g) (S : Finset (Fin 3)) :
    rebate idx (sample idx g hk S)=rebate idx (prefixPins idx g.val)+((S.card-1:Nat):Int) := by
  have fresh : portion idx (prefixPins idx g.val) g=∅ := by ext x; simp [portion,prefixPins]
  rw [sample,rebateAdd _ _ _ fresh,Finset.card_image_of_injective _ (Fin.castLE_injective _)]
end PEqualNP.Outside.L_lib_2629

namespace PEqualNP.Outside.L_lib_2629
theorem rightLower {b l r : Nat} {k : Fin b → Nat} (idx : Labels k) (sizes : ∀ g,3≤k g)
    {E : Finset (Fin l × (Fin (Num k) ⊕ Fin r))} {u : Fin l → Nat} {z : Fin r → Nat}
    (c : Nat) (law : Law E u z (fun X => (c:Int)-rebate idx X)) : b ≤ r := by
  classical
  have existsLeast (X) := leastExists (law X).1
  choose B least using existsLeast
  let D (t : Nat) := B (prefixPins idx t)
  have mono : Monotone B := fun _ _ h => leastMono h (least _) (least _)
  have strict (g : Fin b) : (D g.val).card < (D (g.val+1)).card := by
    apply Finset.card_lt_card
    apply ssubset_of_subset_of_ne (mono (prefixMonotone idx (Nat.le_succ _)))
    intro equal
    let F := sample idx g (sizes g)
    have fm : Monotone F := by
      intro S T h
      exact Finset.union_subset_union_right (Finset.image_subset_image (Finset.image_subset_image h))
    apply obstructTriple F fm (sampleInter _ _ _) (D g.val) ((c:Int)-rebate idx (prefixPins idx g.val))
    intro S
    have bot : prefixPins idx g.val ⊆ F S := Finset.subset_union_left
    have top : F S ⊆ prefixPins idx (g.val+1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with old|new
      · exact prefixMonotone idx (Nat.le_succ _) old
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp new
        simp [prefixPins,nameOf]
    have eq : B (F S)=D g.val := Finset.Subset.antisymm (by change B (F S) ⊆ B (prefixPins idx g.val); rw [equal]; exact mono top) (mono bot)
    obtain ⟨A,op⟩ := (least (F S)).1
    have cost := (law (F S)).2 _ _ (forcedOptimal op)
    rw [eq] at cost
    change _ = (c:Int)-rebate idx (sample idx g (sizes g) S) at cost
    rw [sampleValue] at cost
    linarith
  have bound (t : Nat) (ht : t≤b) : t ≤ (D t).card := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h := strict ⟨t,by omega⟩
      exact (Nat.succ_le_succ (ih (by omega))).trans h
  exact (bound b le_rfl).trans (by simpa using Finset.card_le_univ (D b))
end PEqualNP.Outside.L_lib_2629

open PEqualNP.Outside.L_lib_2629 in
theorem PEqualNP.Outside.L_lib_2629 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (b : ℕ) (k : Fin b → ℕ) (x : (j : Fin b) → Fin (k j) → ℕ),
  (∀ j, 3 ≤ k j) →
  let host := fun (n l r : ℕ) (v : Fin n → ℕ) (price : Finset (Fin n) → ℤ) =>
    ∃ (E : Finset (Fin l × (Fin n ⊕ Fin r))) (u : Fin l → ℕ) (z : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin n),
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ((A.sum u + X.sum v + B.sum z : ℕ) : ℤ)
        (∃ A B, legal A B ∧ cost A B = (c : ℤ) + price X) ∧
          ∀ A B, legal A B → (c : ℤ) + price X ≤ cost A B
  let P := Sigma (fun j : Fin b => Fin (k j))
  let K := Fintype.card P
  let idx := Fintype.equivFin P
  let v := fun i : Fin K => x (idx.symm i).1 (idx.symm i).2
  let block := fun (X : Finset (Fin K)) (j : Fin b) =>
    Finset.univ.filter (fun i : Fin (k j) => idx ⟨j,i⟩ ∈ X)
  ∀ l r : ℕ,
    host K l r v (fun X => ((X.sum v : ℕ) : ℤ) -
      ∑ j, ((((block X j).card - 1 : ℕ)) : ℤ)) ↔ (∑ j, k j) ≤ l ∧ b ≤ r) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro b k x hk host P K idx v block l r
  constructor
  · intro h
    have eq (X : Finset (Fin K)) (j : Fin b) : block X j = portion idx X j := by
      ext a
      simp [block,portion]
    simp only [eq] at h
    obtain ⟨E,u,z,c,law⟩ := hostLaw v (rebate idx) h
    exact ⟨leftLower idx hk c law,rightLower idx hk c law⟩
  · rintro ⟨hl,hr⟩
    have eq (X : Finset (Fin K)) (j : Fin b) : block X j = portion idx X j := by
      ext a
      simp [block,portion]
    simp only [eq]
    exact upperHost k idx v hl hr
