import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3284_aux
open Finset
open scoped Classical
variable {A B I G : Type} [Fintype A] [Fintype B] [Fintype I] [Nontrivial G]
def fits (f : A → I → G) (q : I → G) := ∃ a,∀ i,f a i≠q i

noncomputable def fill (f : A → I → G) (pos : A → I) (other : I → G) (i : I) : G :=
  if h : ∃ a,pos a=i then f h.choose i else other i
theorem fill_at (f : A → I → G) (pos : A → I) (inj : Function.Injective pos) (other : I → G) (a : A) :
    fill f pos other (pos a)=f a (pos a) := by
  have h : ∃ z,pos z=pos a := ⟨a,rfl⟩
  simp [fill,h,inj h.choose_spec]
theorem reject (f : A → I → G) (pos : A → I) (inj : Function.Injective pos) (other : I → G) :
    ¬fits f (fill f pos other) := by
  rintro ⟨a,ha⟩
  exact ha (pos a) (fill_at f pos inj other a).symm

theorem always (f : A → I → G) (distinct : ∀ i,Function.Injective (fun a => f a i)) :
    (∀ q,fits f q) ↔ Fintype.card I < Fintype.card A := by
  classical
  constructor
  · intro yes
    by_contra! le
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
    let other : I → G := fun _ => Classical.arbitrary G
    exact reject f e e.injective other (yes _)
  · intro big q
    by_contra no
    have hit (a : A) : ∃ i,f a i=q i := by
      by_contra! h
      exact no ⟨a,h⟩
    let pos (a : A) := (hit a).choose
    have eq (a : A) : f a (pos a)=q (pos a) := (hit a).choose_spec
    have inj : Function.Injective pos := by
      intro a b h
      apply distinct (pos b)
      simpa [h] using (eq a).trans (by rw [h];exact (eq b).symm)
    exact big.not_ge (Fintype.card_le_of_injective pos inj)

theorem separate (f : A → I → G) (distinct : ∀ i,Function.Injective (fun a => f a i))
    (le : Fintype.card A ≤ Fintype.card I) (y : I → G) (absent : ∀ a,f a ≠ y) :
    ∃ q,(∀ i,y i ≠ q i) ∧ ¬fits f q := by
  classical
  let M (a : A) := univ.filter (fun i => f a i ≠ y i)
  have hall (s : Finset A) : s.card ≤ (s.biUnion M).card := by
    by_cases empty : s=∅
    · simp [empty]
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
    by_cases two : 1<s.card
    · obtain ⟨b,hb,c,hc,ne⟩ := one_lt_card.mp two
      have full : s.biUnion M=univ := by
        apply eq_univ_of_forall
        intro i
        by_cases hit : f b i=y i
        · exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨mem_univ _,fun h => ne (distinct i (hit.trans h.symm))⟩⟩
        · exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,hit⟩⟩
      rw [full,card_univ];exact (card_le_univ s).trans le
    · have ex : ∃ i,f a i ≠ y i := by
        by_contra! h
        exact absent a (funext h)
      obtain ⟨i,hi⟩ := ex
      have non : (s.biUnion M).Nonempty := ⟨i,mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩
      have := card_pos.mpr non;omega
  obtain ⟨pos,inj,hits⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let other (i : I) := (exists_ne (y i)).choose
  refine ⟨fill f pos other,?_,reject f pos inj other⟩
  intro i
  by_cases h : ∃ a,pos a=i
  · obtain ⟨a,rfl⟩ := h
    rw [fill_at _ _ inj];exact ((mem_filter.mp (hits a)).2).symm
  · simpa [fill,h,other] using (exists_ne (y i)).choose_spec.symm

theorem classification (f : A → I → G) (g : B → I → G)
    (df : ∀ i,Function.Injective (fun a => f a i)) (dg : ∀ i,Function.Injective (fun a => g a i)) :
    (∀ q,fits f q ↔ fits g q) ↔
    (Fintype.card I<Fintype.card A ∧ Fintype.card I<Fintype.card B) ∨
    (Fintype.card A≤Fintype.card I ∧ Fintype.card B≤Fintype.card I ∧ Set.range f=Set.range g) := by
  classical
  constructor
  · intro eq
    have size : (Fintype.card I<Fintype.card A) ↔ (Fintype.card I<Fintype.card B) :=
      (always f df).symm.trans ((forall_congr' eq).trans (always g dg))
    by_cases big : Fintype.card I<Fintype.card A
    · exact Or.inl ⟨big,size.mp big⟩
    have sf := le_of_not_gt big
    have sg := le_of_not_gt (fun h => big (size.mpr h))
    refine Or.inr ⟨sf,sg,Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨a,rfl⟩
      by_contra h
      obtain ⟨q,yes,no⟩ := separate g dg sg (f a) (fun b e => h ⟨b,e⟩)
      exact no ((eq q).mp ⟨a,yes⟩)
    · rintro _ ⟨b,rfl⟩
      by_contra h
      obtain ⟨q,yes,no⟩ := separate f df sf (g b) (fun a e => h ⟨a,e⟩)
      exact no ((eq q).mpr ⟨b,yes⟩)
  · rintro (⟨a,b⟩|⟨_,_,same⟩) q
    · exact iff_of_true ((always f df).mpr a q) ((always g dg).mpr b q)
    · constructor
      · rintro ⟨a,h⟩
        obtain ⟨b,e⟩ := same ▸ (Set.mem_range_self a : f a∈Set.range f)
        exact ⟨b,by rwa [e]⟩
      · rintro ⟨b,h⟩
        obtain ⟨a,e⟩ := same.symm ▸ (Set.mem_range_self b : g b∈Set.range g)
        exact ⟨a,by rwa [e]⟩
end PEqualNP.Outside.L_lib_3284_aux

namespace PEqualNP.Outside.L_lib_3284_aux
open Finset
open scoped Classical
variable {G : Type} [Group G] {l r u : ℕ}
abbrev Triple (G : Type) (l r u : ℕ) := (Fin l → G) × (Fin r → G) × (Fin u → G)
abbrev Coord (l r u : ℕ) := Fin l ⊕ (Fin r ⊕ Fin u)
def pack (x : Triple G l r u) : Coord l r u → G := Sum.elim x.1 (Sum.elim x.2.1 x.2.2)
theorem pack_inj : Function.Injective (pack (G:=G) (l:=l) (r:=r) (u:=u)) := by
  intro x y h
  exact Prod.ext (funext fun i => congrFun h (.inl i))
    (Prod.ext (funext fun i => congrFun h (.inr (.inl i))) (funext fun i => congrFun h (.inr (.inr i))))
def row (x : Fin l → G) (z : Fin r → G) (g : G) : Triple G l r u :=
  (fun i => g*x i,fun j => g⁻¹*z j,fun _ => g)
noncomputable def rows (S : Finset G) (x : Fin l → G) (z : Fin r → G) : Finset (Triple G l r u) := S.image (row x z)
theorem distinct (S : Finset G) (x : Fin l → G) (z : Fin r → G) (i : Coord l r u) :
    Function.Injective (fun g : ↥S => pack (row x z g.val) i) := by
  intro a b h
  apply Subtype.ext
  rcases i with i|i|i
  · exact mul_right_cancel (show a.val*x i=b.val*x i from h)
  · exact inv_injective (mul_right_cancel (show a.val⁻¹*z i=b.val⁻¹*z i from h))
  · exact h
theorem range_iff (S T : Finset G) (x x' : Fin l → G) (z z' : Fin r → G) :
    Set.range (fun g : ↥S => pack (u:=u) (row x z g.val))=Set.range (fun g : ↥T => pack (u:=u) (row x' z' g.val)) ↔
      rows (u:=u) S x z=rows T x' z' := by
  classical
  constructor
  · intro eq
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      have h : pack (row x z a : Triple G l r u) ∈ Set.range (fun g : ↥T => pack (u:=u) (row x' z' g.val)) :=
        eq ▸ ⟨⟨a,ha⟩,rfl⟩
      obtain ⟨b,hb⟩ := h
      exact mem_image.mpr ⟨b,b.property,pack_inj hb⟩
    · intro t ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      have h : pack (row x' z' b : Triple G l r u) ∈ Set.range (fun g : ↥S => pack (u:=u) (row x z g.val)) :=
        eq.symm ▸ ⟨⟨b,hb⟩,rfl⟩
      obtain ⟨a,ha⟩ := h
      exact mem_image.mpr ⟨a,a.property,pack_inj ha⟩
  · intro eq
    ext w
    constructor
    · rintro ⟨g,rfl⟩
      have ht : row x z g.val∈rows (u:=u) T x' z' := eq ▸ mem_image.mpr ⟨g.val,g.property,rfl⟩
      obtain ⟨b,hb,h⟩ := mem_image.mp ht
      exact ⟨⟨b,hb⟩,congrArg pack h⟩
    · rintro ⟨g,rfl⟩
      have hs : row x' z' g.val∈rows (u:=u) S x z := eq.symm ▸ mem_image.mpr ⟨g.val,g.property,rfl⟩
      obtain ⟨a,ha,h⟩ := mem_image.mp hs
      exact ⟨⟨a,ha⟩,congrArg pack h⟩
theorem paired {S T : Finset G} {x x' : Fin l → G} {z z' : Fin r → G}
    (eq : rows (u:=u) S x z=rows T x' z') {g : G} (hg : g∈S) :
    ∃ t∈T,row (u:=u) x z g=row x' z' t := by
  classical
  have h : row x z g∈rows (u:=u) T x' z' := eq ▸ mem_image.mpr ⟨g,hg,rfl⟩
  obtain ⟨t,ht,hit⟩ := mem_image.mp h
  exact ⟨t,ht,hit.symm⟩
theorem visible {S T : Finset G} {x x' : Fin l → G} {z z' : Fin r → G} (up : 0<u) (non : S.Nonempty) :
    rows (u:=u) S x z=rows T x' z' ↔ S=T ∧ x=x' ∧ z=z' := by
  classical
  refine ⟨fun eq => ?_,?_⟩
  · have same {a b : G} {v w : Triple G l r u} (ev : v=w) (h : v.2.2 ⟨0,up⟩=a) (k : w.2.2 ⟨0,up⟩=b) : a=b :=
      h.symm.trans ((congrArg (fun f : Triple G l r u => f.2.2 ⟨0,up⟩) ev).trans k)
    have sets : S=T := by
      ext g
      constructor
      · intro hg;obtain ⟨t,ht,e⟩ := paired eq hg
        exact (show t=g from (same e rfl rfl).symm) ▸ ht
      · intro ht;obtain ⟨g',hg,e⟩ := paired eq.symm ht
        exact (show g'=g from (same e rfl rfl).symm) ▸ hg
    obtain ⟨g,hg⟩ := non
    obtain ⟨t,_,ee⟩ := paired eq hg
    have gt : g=t := same ee rfl rfl
    subst t
    exact ⟨sets,funext (fun i => mul_left_cancel (congrArg (fun f : Triple G l r u => f.1 i) ee)),
      funext (fun j => mul_left_cancel (congrArg (fun f : Triple G l r u => f.2.1 j) ee))⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

theorem gauge {S T : Finset G} {x x' : Fin l → G} {z z' : Fin r → G} (lp : 0<l) (non : S.Nonempty) :
    rows (u:=0) S x z=rows T x' z' ↔ ∃ h : G,T=S.image (fun g => g*h) ∧
      (∀ i,x' i=h⁻¹*x i) ∧ ∀ g∈S,∀ j,z' j=(g*h*g⁻¹)*z j := by
  classical
  constructor
  · intro eq
    let i : Fin l := ⟨0,lp⟩
    let h := x i*(x' i)⁻¹
    have matchG {g t : G} (e : row (u:=0) x z g=row x' z' t) : t=g*h := by
      have a : g*x i=t*x' i := congrArg (fun f : Triple G l r 0 => f.1 i) e
      simp [h,←mul_assoc,a]
    have fwd {g : G} (hg : g∈S) : g*h∈T ∧ row (u:=0) x z g=row x' z' (g*h) := by
      obtain ⟨t,ht,hit⟩ := paired eq hg
      rw [matchG hit] at ht hit
      exact ⟨ht,hit⟩
    refine ⟨h,?_,?_,?_⟩
    · ext t
      constructor
      · intro ht
        obtain ⟨g,hg,e⟩ := paired eq.symm ht
        exact mem_image.mpr ⟨g,hg,(matchG e.symm).symm⟩
      · intro ht
        obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
        exact (fwd hg).1
    · obtain ⟨g,hg⟩ := non
      intro j
      have e : g*x j=(g*h)*x' j := congrArg (fun f : Triple G l r 0 => f.1 j) (fwd hg).2
      have e' : x j=h*x' j := mul_left_cancel (e.trans (mul_assoc _ _ _))
      rw [e'];simp
    · intro g hg j
      have e : g⁻¹*z j=(g*h)⁻¹*z' j := congrArg (fun f : Triple G l r 0 => f.2.1 j) (fwd hg).2
      calc z' j = (g*h)*((g*h)⁻¹*z' j) := by group
           _ = (g*h)*(g⁻¹*z j) := by rw [e]
           _ = (g*h*g⁻¹)*z j := (mul_assoc _ _ _).symm
  · rintro ⟨h,rfl,left,right⟩
    have rwRow (g : G) (hg : g∈S) : row (u:=0) x z g=row x' z' (g*h) := by
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => Fin.elim0 i))
      · change g*x i=g*h*x' i
        rw [left];group
      · change g⁻¹*z j=(g*h)⁻¹*z' j
        rw [right _ hg];group
    ext t
    constructor
    · intro ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨g*h,mem_image.mpr ⟨g,hg,rfl⟩,(rwRow g hg).symm⟩
    · intro ht
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨g,hg,rwRow g hg⟩
end PEqualNP.Outside.L_lib_3284_aux

namespace PEqualNP.Outside.L_lib_3284_aux
open Finset
open scoped Classical
variable {G : Type} [Group G] {l r u : ℕ}
def accepts (S : Finset G) (x : Fin l → G) (z : Fin r → G) (v : Fin l → G) (w : Fin r → G) (p : Fin u → G) :=
  ∃ g∈S,(∀ i,g*x i≠v i) ∧ (∀ j,g⁻¹*z j≠w j) ∧ ∀ k,g≠p k
theorem fits_iff (S : Finset G) (x : Fin l → G) (z : Fin r → G) (q : Coord l r u → G) :
    fits (fun g : ↥S => pack (row x z g.val)) q ↔ accepts S x z (fun i => q (.inl i))
      (fun j => q (.inr (.inl j))) (fun k => q (.inr (.inr k))) := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g.val,g.property,fun i => h (.inl i),fun j => h (.inr (.inl j)),fun k => h (.inr (.inr k))⟩
  · rintro ⟨g,hg,a,b,c⟩
    refine ⟨⟨g,hg⟩,?_⟩
    rintro (i|j|k)
    · exact a i
    · exact b j
    · exact c k
theorem result [Nontrivial G] (S T : Finset G) (x x' : Fin l → G) (z z' : Fin r → G) :
    (∀ v w (p : Fin u → G),accepts S x z v w p ↔ accepts T x' z' v w p) ↔
      (l+r+u<S.card ∧ l+r+u<T.card) ∨
      (S.card≤l+r+u ∧ T.card≤l+r+u ∧ rows (u:=u) S x z=rows T x' z') := by
  classical
  have eq : (∀ v w (p : Fin u → G),accepts S x z v w p ↔ accepts T x' z' v w p) ↔
      (∀ q : Coord l r u → G,fits (fun g : ↥S => pack (row x z g.val)) q ↔ fits (fun g : ↥T => pack (row x' z' g.val)) q) := by
    constructor
    · intro h q;rw [fits_iff,fits_iff];apply h
    · intro h v w p
      exact (fits_iff S x z (pack (v,w,p))).symm.trans ((h (pack (v,w,p))).trans (fits_iff T x' z' _))
  have classif := classification (fun g : ↥S => pack (u:=u) (row x z g.val))
    (fun g : ↥T => pack (u:=u) (row x' z' g.val)) (distinct S x z) (distinct T x' z')
  simpa [Coord,Nat.add_assoc,range_iff] using eq.trans classif
end PEqualNP.Outside.L_lib_3284_aux
open PEqualNP.Outside.L_lib_3284_aux in

theorem PEqualNP.Outside.L_lib_3284 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
  ∀ (l r u : Nat) (S T : Finset G)
    (x x' : Fin l → G) (z z' : Fin r → G),
    let rows := fun (A : Finset G) (a : Fin l → G) (b : Fin r → G) =>
      A.image (fun g => ((fun i => g * a i), (fun j => g⁻¹ * b j), (fun _ : Fin u => g)))
    let fits := fun (A : Finset G) (a : Fin l → G) (b : Fin r → G)
      (v : Fin l → G) (w : Fin r → G) (p : Fin u → G) =>
      ∃ g ∈ A, (∀ i, g * a i ≠ v i) ∧ (∀ j, g⁻¹ * b j ≠ w j) ∧ (∀ k, g ≠ p k)
    let agree := ∀ v w p, fits S x z v w p ↔ fits T x' z' v w p
    let n := l+r+u
    (agree ↔ (n < S.card ∧ n < T.card) ∨
      (S.card ≤ n ∧ T.card ≤ n ∧ rows S x z = rows T x' z')) ∧
    (0 < u → S.Nonempty → S.card ≤ n → T.card ≤ n →
      (agree ↔ S = T ∧ x = x' ∧ z = z')) ∧
    (u = 0 → 0 < l → 0 < r → S.Nonempty → S.card ≤ n → T.card ≤ n →
      (agree ↔ ∃ h : G, T = S.image (fun g => g*h) ∧ (∀ i, x' i = h⁻¹ * x i) ∧
        ∀ g ∈ S, ∀ j, z' j = (g*h*g⁻¹) * z j))) := by
  classical
  intro G grp fin card l r u S T x x' z z'
  letI : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp card
  dsimp only
  have full := result (u:=u) S T x x' z z'
  refine ⟨?_,?_,?_⟩
  · convert full using 5 <;> first | rfl | (ext f <;> simp only [rows,row,Finset.mem_image])
  · intro up non s t
    have reduced : (∀ v w (p : Fin u → G),accepts S x z v w p ↔ accepts T x' z' v w p) ↔
        rows (u:=u) S x z=rows T x' z' := by
      simpa [s,t,not_lt_of_ge s] using full
    exact reduced.trans (visible up non)
  · rintro rfl lp _ non s t
    have reduced : (∀ v w (p : Fin 0 → G),accepts S x z v w p ↔ accepts T x' z' v w p) ↔
        rows (u:=0) S x z=rows T x' z' := by
      simpa only [show ¬l+r+0<S.card from not_lt_of_ge s,false_and,false_or,s,t,true_and] using full
    convert reduced.trans (gauge lp non) using 5 <;> first | rfl | (ext f <;> simp only [Finset.mem_image])

