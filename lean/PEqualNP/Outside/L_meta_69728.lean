import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}
abbrev V (n : Nat) := Fin n
abbrev C (q : Nat) := Fin q
abbrev W (n q : Nat) := V n → C q

def cls (z : W n q) (i : C q) := univ.filter (fun v => z v = i)
def edges (z : W n q) := (univ : Finset (V n × V n)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)
noncomputable def words (z : W n q) (F : Finset (V n × V n)) : Finset (W n q) := by
  classical
  exact univ.filter (fun w => ∀ e ∈ edges z \ F, w e.1 ≠ w e.2)

def clean (F : Finset (V n × V n)) (u : V n) := ∀ e ∈ F, e.1 ≠ u ∧ e.2 ≠ u

theorem cleanExists (z : W n q) (F : Finset (V n × V n)) (sub : F ⊆ edges z)
    (i : C q) (lt : F.card < (cls z i).card) : ∃ u, z u = i ∧ clean F u := by
  classical
  let endpoint := fun e : V n × V n => if z e.1=i then e.1 else e.2
  by_contra! none
  have incl : cls z i ⊆ F.image endpoint := by
    intro v hv
    have zv : z v=i := (mem_filter.mp hv).2
    have no := none v zv
    unfold clean at no
    push_neg at no
    obtain ⟨e,he,hh⟩ := no
    have cross := (mem_filter.mp (sub he)).2.2
    refine mem_image.mpr ⟨e,he,?_⟩
    by_cases eq : e.1=v
    · simp [endpoint,eq,zv]
    · have eq2 : e.2=v := by tauto
      have ne : z e.1≠i := by simpa [eq2,zv] using cross
      simp [endpoint,ne,eq2]
  exact (Nat.not_lt_of_ge ((card_le_card incl).trans card_image_le)) lt

theorem distinct (z w : W n q) (F : Finset (V n × V n)) (hw : w ∈ words z F)
    {a b : V n} (diff : z a ≠ z b) (hb : clean F b) : w a ≠ w b := by
  classical
  have correct := (mem_filter.mp (show w ∈ (univ : Finset (W n q)).filter _ from hw)).2
  have ne : a≠b := fun e => diff (congrArg z e)
  rcases lt_or_gt_of_ne ne with lt|gt
  · apply correct (a,b) (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt,diff⟩,?_⟩)
    exact fun h => (hb (a,b) h).2 rfl
  · apply Ne.symm (correct (b,a) (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,gt,diff.symm⟩,?_⟩))
    exact fun h => (hb (b,a) h).1 rfl

noncomputable def orbit (z : W n q) : Finset (W n q) := by
  classical
  exact (univ : Finset (Equiv.Perm (C q))).image fun g v => g (z v)

theorem orbitCard (z : W n q) (onto : Function.Surjective z) : (orbit z).card = q.factorial := by
  classical
  have inj : Function.Injective (fun (g : Equiv.Perm (C q)) (v : V n) => g (z v)) := by
    intro g h eq
    apply Equiv.ext
    intro i
    obtain ⟨v,rfl⟩ := onto i
    exact congrFun eq v
  simp [orbit,card_image_of_injective _ inj,Fintype.card_perm]

theorem cleanWords (z : W n q) (F : Finset (V n × V n))
    (allClean : ∀ i, ∃ v, z v=i ∧ clean F v) : words z F = orbit z := by
  classical
  choose pick same safe using allClean
  ext w
  constructor
  · intro hw
    let f : C q → C q := fun i => w (pick i)
    have inj : Function.Injective f := by
      intro i j eq
      by_contra h
      have neq : z (pick i) ≠ z (pick j) := by rwa [same,same]
      exact distinct z w F hw neq (safe _) eq
    let g := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    refine mem_image.mpr ⟨g,mem_univ _,?_⟩
    funext v
    obtain ⟨j,hj⟩ := g.surjective (w v)
    have co : z v=j := by
      by_contra ne
      exact distinct z w F hw (by rwa [same]) (safe j) hj.symm
    simpa [co] using hj
  · intro hw
    obtain ⟨g,_,rfl⟩ := mem_image.mp hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro e he
    exact fun eq => (mem_filter.mp (mem_sdiff.mp he).1).2.2 (g.injective eq)

theorem smallCard (z : W n q) (F : Finset (V n × V n)) (sub : F ⊆ edges z)
    (lt : ∀ i, F.card < (cls z i).card) : (words z F).card=q.factorial := by
  have cleanAll := fun i => cleanExists z F sub i (lt i)
  rw [cleanWords z F cleanAll]
  exact orbitCard z (fun i => (cleanAll i).imp fun _ h => h.1)

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset Fintype
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem coordBound (s : ι → Finset α) (i : ι) (a : α) :
    ((piFinset s).filter (fun f => f i=a)).card * (s i).card ≤ (piFinset s).card := by
  by_cases ha : a ∈ s i
  · rw [card_filter_piFinset_eq_of_mem s i ha,card_piFinset,prod_erase_mul _ _ (mem_univ i)]
  · have empty : (piFinset s).filter (fun f => f i=a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro f hf eq
      exact ha (eq ▸ (mem_piFinset.mp hf i))
    simp [empty]

theorem pairBound (s : ι → Finset α) {i j : ι} (diff : j≠i) (a b : α) :
    ((piFinset s).filter (fun f => f i=a ∧ f j=b)).card * (s j).card * (s i).card ≤
      (piFinset s).card := by
  by_cases ha : a ∈ s i
  · let rest := Function.update s i {a}
    have first := coordBound s i a
    have second := coordBound rest j b
    have rst : rest j=s j := Function.update_of_ne diff _ _
    have cut : piFinset rest = (piFinset s).filter (fun f => f i=a) :=
      piFinset_update_singleton_eq_filter_piFinset_eq s i ha
    rw [rst,cut,filter_filter] at second
    exact le_trans (Nat.mul_le_mul_right _ second) first
  · have empty : (piFinset s).filter (fun f => f i=a ∧ f j=b) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro f hf eq
      exact ha (eq.1 ▸ (mem_piFinset.mp hf i))
    simp [empty]

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset

theorem budgetAverage {m t : Nat} (hm : 3 ≤ m) (ht : t ≤ 2*m-2) :
    t * (2*m+2) < 4*m^2 := by
  have h : t+2 ≤ 2*m := by omega
  have mul := Nat.mul_le_mul_right (2*m+2) h
  nlinarith

theorem lowSample {ι : Type*} (S : Finset ι) (D I : ι → Nat) (inside : ∀ a∈S, 2*I a ≤ D a)
    (small : (∑ a ∈ S, (D a+2*I a)) < 4*S.card) :
    ∃ a ∈ S, I a = 0 ∧ D a ≤ 3 := by
  by_contra none
  have each (a) (ha : a∈S) : 4 ≤ D a+2*I a := by
    have h := inside a ha
    by_contra bad
    exact none ⟨a,ha,by omega,by omega⟩
  have h := Finset.sum_le_sum each
  simp only [Finset.sum_const,smul_eq_mul] at h
  omega

theorem threePenalty {α : Type*} [DecidableEq α] (a b c x y z : α)
    (A : a≠x) (B : b≠y) (C : c≠z) :
    (if x=b then 1 else 0) + (if x=c then 1 else 0) +
    (if y=a then 1 else 0) + (if y=c then 1 else 0) +
    (if z=a then 1 else 0) + (if z=b then 1 else 0) ≤ (4 : Nat) := by
  split_ifs <;> simp_all

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset

theorem edgeAverage {ι E : Type*} (S : Finset ι) (F : Finset E) (m : Nat)
    (hm : 3 ≤ m) (budget : F.card ≤ 2*m-2) (nonempty : S.Nonempty)
    (l r b : E → ι → Nat)
    (left : ∀ e∈F, (∑ a ∈ S, l e a)*m ≤ S.card)
    (right : ∀ e∈F, (∑ a ∈ S, r e a)*m ≤ S.card)
    (both : ∀ e∈F, (∑ a ∈ S, b e a)*m^2 ≤ S.card)
    (internal : ∀ e∈F, ∀ a∈S, 2*b e a ≤ l e a+r e a) :
    ∃ a∈S, (∑ e ∈ F, b e a)=0 ∧ (∑ e ∈ F, (l e a+r e a))≤3 := by
  let d := fun a => ∑ e ∈ F, (l e a+r e a)
  let i := fun a => ∑ e ∈ F, b e a
  have inc (a) (ha : a∈S) : 2*i a ≤ d a := by
    unfold i d
    rw [Finset.mul_sum]
    exact sum_le_sum (fun e he => internal e he a ha)
  apply lowSample S d i inc
  have one (e) (he : e∈F) :
      (∑ a ∈ S, (l e a+r e a+2*b e a))*m^2 ≤ (2*m+2)*S.card := by
    simp only [sum_add_distrib,← Finset.mul_sum]
    have L := Nat.mul_le_mul_right m (left e he)
    have R := Nat.mul_le_mul_right m (right e he)
    have B := both e he
    nlinarith
  have total := sum_le_sum one
  rw [← Finset.sum_mul] at total
  simp only [sum_const,smul_eq_mul] at total
  have eq : (∑ a ∈ S, (d a+2*i a)) = ∑ e ∈ F, ∑ a ∈ S, (l e a+r e a+2*b e a) := by
    unfold d i
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact sum_comm
  rw [eq]
  have scalar := budgetAverage hm budget
  have pos := card_pos.mpr nonempty
  by_contra! bad
  have lo := Nat.mul_le_mul_right (m^2) bad
  have hi := Nat.mul_lt_mul_of_pos_right scalar pos
  nlinarith

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset Fintype
variable {n q : Nat}

def selected (z : W n q) (pick : C q → V n) (v : V n) := pick (z v)=v
def degreeSum (z : W n q) (F : Finset (V n × V n)) (pick : C q → V n) :=
  ∑ e ∈ F, ((if pick (z e.1)=e.1 then 1 else 0) + (if pick (z e.2)=e.2 then 1 else 0) : Nat)

theorem sparseClique (z : W n q) (F : Finset (V n × V n)) (m : Nat)
    (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2) :
    ∃ pick : C q → V n, (∀ i, z (pick i)=i) ∧ degreeSum z F pick ≤ 3 ∧
      ∀ e ∈ F, ¬(selected z pick e.1 ∧ selected z pick e.2) := by
  classical
  choose s hs count using (fun i => exists_subset_card_eq (size i))
  let S := piFinset s
  let vhit (v : V n) (p : C q → V n) : Nat := if p (z v)=v then 1 else 0
  let both (e : V n × V n) (p : C q → V n) : Nat := if p (z e.1)=e.1 ∧ p (z e.2)=e.2 then 1 else 0
  have single (v : V n) : (∑ p ∈ S, vhit v p)*m ≤ S.card := by
    simpa only [vhit,S,Finset.sum_boole,Nat.cast_id,count] using (show _ from coordBound s (z v) v)
  have joint (e) (he : e∈F) : (∑ p ∈ S, both e p)*m^2 ≤ S.card := by
    have diff := (mem_filter.mp (sub he)).2.2
    simpa only [both,S,Finset.sum_boole,Nat.cast_id,count,pow_two,Nat.mul_assoc] using pairBound s diff.symm e.1 e.2
  have sn : S.Nonempty := by
    have h (i) : (s i).Nonempty := Finset.card_pos.mp (by rw [count]; omega)
    choose v hv using h
    exact ⟨v,mem_piFinset.mpr hv⟩
  obtain ⟨p,hp,hzero,hle⟩ := edgeAverage S F m hm budget sn
    (fun e => vhit e.1) (fun e => vhit e.2) both
    (fun e _ => single e.1) (fun e _ => single e.2) joint
    (fun e _ a _ => by by_cases h : a (z e.1)=e.1 <;> by_cases k : a (z e.2)=e.2 <;> simp [vhit,both,h,k])
  refine ⟨p,fun i => (mem_filter.mp (hs i (mem_piFinset.mp hp i))).2,hle,?_⟩
  intro e he eq
  have v : both e p=1 := if_pos eq
  have low := Finset.single_le_sum (f := fun k => both k p) (fun _ _ => Nat.zero_le _) he
  omega

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

def pair (a b : V n) : V n × V n := if a<b then (a,b) else (b,a)
def star (z : W n q) (v : V n) (j : C q) := (cls z j).image (pair v)

theorem pairInjective (v : V n) : Function.Injective (pair v) := by
  intro a b h
  unfold pair at h
  split at h <;> split at h <;> simp_all

theorem starCard (z : W n q) (v : V n) (j : C q) : (star z v j).card = (cls z j).card :=
  card_image_of_injective _ (pairInjective v)

theorem starSub (z : W n q) (v : V n) (j : C q) (ne : z v ≠ j) : star z v j ⊆ edges z := by
  intro e he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp he
  have col := (mem_filter.mp hu).2
  have diff : v≠u := fun eq => ne (eq ▸ col)
  unfold pair
  split
  next h => exact mem_filter.mpr ⟨mem_univ _,h,fun eq => ne (eq.trans col)⟩
  next h =>
    have lt : u<v := lt_of_le_of_ne (le_of_not_gt h) diff.symm
    exact mem_filter.mpr ⟨mem_univ _,lt,fun eq => ne (eq.symm.trans col)⟩

theorem starCount (z : W n q) (v : V n) (j : C q) (ne : z v≠j) (t : Nat) (enough : (cls z j).card ≤ t) :
    (((edges z).powersetCard t).filter (star z v j ⊆ ·)).card =
      Nat.choose ((edges z).card - (cls z j).card) (t-(cls z j).card) := by
  have h := card_filter_powersetCard_subset (star z v j) (edges z) t (starSub z v j ne) (by simpa [starCard] using enough)
  simpa only [starCard] using h

def moved (z : W n q) (v : V n) (j : C q) : W n q := fun u => if u=v then j else z u

theorem moveLegal (z : W n q) (v : V n) (j : C q) (F : Finset (V n × V n)) :
    moved z v j ∈ words z F ↔ star z v j ⊆ F ∨ z v=j := by
  classical
  by_cases orig : z v=j
  · simp only [orig,or_true,iff_true]
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun e he => ?_⟩
    have eq : moved z v j=z := by funext u; by_cases h:u=v <;> simp [moved,h,orig]
    rw [eq]
    exact (mem_filter.mp (mem_sdiff.mp he).1).2.2
  simp only [orig,or_false]
  constructor
  · intro hw e he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have col := (mem_filter.mp hu).2
    have ne : u≠v := by rintro rfl; exact orig col
    have legal := (mem_filter.mp (show moved z v j ∈ (univ : Finset (W n q)).filter _ from hw)).2
    by_contra absent
    have diff := legal (pair v u) (mem_sdiff.mpr ⟨starSub z v j orig (mem_image.mpr ⟨u,hu,rfl⟩),absent⟩)
    unfold pair at diff
    split at diff <;> simp_all [moved]
  · intro sub
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨a,b⟩ he eq
    obtain ⟨hed,notF⟩ := mem_sdiff.mp he
    obtain ⟨lt,ne⟩ := (mem_filter.mp hed).2
    change a<b at lt
    have ab := ne_of_lt lt
    by_cases av : a=v
    · subst a
      have h : z b=j := by simpa [moved,ab.symm] using eq.symm
      exact notF (sub (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [pair,lt]⟩))
    by_cases bv : b=v
    · subst b
      have h : z a=j := by simpa [moved,ab] using eq
      exact notF (sub (mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [pair,not_lt_of_gt lt]⟩))
    exact ne (by simpa [moved,av,bv] using eq)

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

theorem orbitLegal {z w : W n q} {F : Finset (V n × V n)}
    (legal : w ∈ words z F) : orbit w ⊆ words z F := by
  classical
  intro y hy
  obtain ⟨g,_,rfl⟩ := mem_image.mp hy
  have orig := (mem_filter.mp (show w ∈ (univ : Finset (W n q)).filter _ from legal)).2
  exact mem_filter.mpr ⟨mem_univ _,fun e he eq => orig e he (g.injective eq)⟩

theorem baseLegal (z : W n q) (F : Finset (V n × V n)) : z ∈ words z F := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,fun _ he => (mem_filter.mp (mem_sdiff.mp he).1).2.2⟩

theorem disjointColors {z w : W n q} {u v : V n} (same : z u=z v) (diff : w u ≠ w v) :
    Disjoint (orbit z) (orbit w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨g,_,rfl⟩ := mem_image.mp hy
  obtain ⟨h,_,e⟩ := mem_image.mp hz
  exact diff (h.injective ((congrFun e u).trans ((congrArg g same).trans (congrFun e v).symm)))

theorem mate (z : W n q) (i : C q) (v : V n) (size : 2 ≤ (cls z i).card) :
    ∃ u, z u=i ∧ u≠v := by
  classical
  by_contra! none
  have incl : cls z i ⊆ {v} := by
    intro u hu
    exact mem_singleton.mpr (none u (mem_filter.mp hu).2)
  have small := card_le_card incl
  simp at small
  omega

theorem moveTwoOrbits (z : W n q) (v : V n) (j : C q) (ne : z v≠j)
    (size : ∀ i, 2 ≤ (cls z i).card) (F : Finset (V n × V n)) (lost : star z v j ⊆ F) :
    2*q.factorial ≤ (words z F).card := by
  classical
  have near (i : C q) := mate z i v (size i)
  have onto : Function.Surjective z := fun i => (near i).imp fun _ h => h.1
  have onto' : Function.Surjective (moved z v j) := by
    intro i; obtain ⟨u,col,h⟩ := near i; exact ⟨u,by simpa [moved,h] using col⟩
  obtain ⟨u,col,h⟩ := near (z v)
  have diff : moved z v j u ≠ moved z v j v := by simpa [moved,h,col] using ne
  have disj := disjointColors col diff
  have sub : orbit z ∪ orbit (moved z v j) ⊆ words z F :=
    union_subset (orbitLegal (baseLegal z F)) (orbitLegal ((moveLegal z v j F).mpr (Or.inl lost)))
  have bound := card_le_card sub
  rw [card_union_of_disjoint disj,orbitCard z onto,orbitCard _ onto'] at bound
  omega

theorem scoreOrbit (w : W n q) (onto : Function.Surjective w) (weight : W n q → ℚ) :
    (orbit w).sum weight = (univ : Finset (Equiv.Perm (C q))).sum (fun g => weight (fun v => g (w v))) := by
  classical
  apply sum_image
  intro g _ h _ eq
  apply Equiv.ext
  intro i
  obtain ⟨v,rfl⟩ := onto i
  exact congrFun eq v

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

def changed (z w : W n q) := univ.filter fun v => w v ≠ z v

theorem collision (z w : W n q) (F : Finset (V n × V n)) (hw : w∈words z F)
    {a b : V n} (cross : z a ≠ z b) (same : w a = w b) : pair a b ∈ F := by
  classical
  have edge := starSub z a (z b) cross (show pair a b ∈ star z a (z b) from mem_image.mpr ⟨b,by simp [cls],rfl⟩)
  by_contra no
  have bad := (mem_filter.mp (show w ∈ (univ : Finset (W n q)).filter _ from hw)).2 _ (mem_sdiff.mpr ⟨edge,no⟩)
  unfold pair at bad
  split at bad <;> simp_all

theorem pairOptions {a b c d : V n} (h : pair a b = pair c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold pair at h
  split at h <;> split at h <;> simp_all

theorem atMostThree (z w : W n q) (F : Finset (V n × V n)) (hw : w∈words z F)
    (p : C q → V n) (orig : ∀ i, z (p i)=i) (fixed : ∀ i, w (p i)=i) :
    (changed z w).card ≤ degreeSum z F p := by
  classical
  let touched := F.filter (fun e => p (z e.1)=e.1 ∨ p (z e.2)=e.2)
  let f := fun v => pair v (p (w v))
  have landed (v) (hv : v ∈ changed z w) : f v∈touched := by
    have diff := (mem_filter.mp hv).2
    have he := collision z w F hw (a:=v) (b:=p (w v)) (by simpa [orig] using diff.symm) (fixed _).symm
    refine mem_filter.mpr ⟨he,?_⟩
    dsimp [f,pair]
    split <;> simp [orig]
  have inj : Set.InjOn f (changed z w) := by
    intro v hv u hu eq
    rcases pairOptions eq with h|h
    · exact h.1
    · have on := (mem_filter.mp (show v ∈ changed z w from hv)).2
      exact False.elim (on (by rw [h.1,fixed,orig]))
  have less := card_le_card_of_injOn f landed inj
  have cost : touched.card ≤ degreeSum z F p := by
    unfold degreeSum
    change (F.filter _).card ≤ _
    convert Finset.sum_le_sum (s := F) (f := fun e => if p (z e.1)=e.1 ∨ p (z e.2)=e.2 then (1:Nat) else 0) (g := fun e => (if p (z e.1)=e.1 then 1 else 0)+(if p (z e.2)=e.2 then 1 else 0)) ?_ using 1
    · simp
    intro e he
    by_cases a : p (z e.1)=e.1 <;> by_cases b : p (z e.2)=e.2 <;> simp [a,b]
  exact less.trans cost

theorem normalize (z w : W n q) (F : Finset (V n × V n)) (m : Nat)
    (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2)
    (hw : w∈words z F) : ∃ g : Equiv.Perm (C q),
    let u := fun v => g (w v)
    u ∈ words z F ∧ (changed z u).card ≤ 3 := by
  classical
  obtain ⟨p,orig,cost,clq⟩ := sparseClique z F m hm size sub budget
  let f : C q → C q := fun i => w (p i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have cross : z (p i) ≠ z (p j) := by simpa only [orig] using ne
    have lost := collision z w F hw cross eq
    apply clq (pair (p i) (p j)) lost
    unfold pair selected
    split <;> simp [orig]
  let g := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨g.symm,?_,?_⟩
  · exact orbitLegal hw (mem_image.mpr ⟨g.symm,mem_univ _,rfl⟩)
  · apply le_trans (atMostThree z _ F _ p orig _) cost
    · exact orbitLegal hw (mem_image.mpr ⟨g.symm,mem_univ _,rfl⟩)
    · exact fun i => g.symm_apply_apply i

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

def outsideClass (z w : W n q) (v : V n) := cls z (w v) \ changed z w
def charge (z w : W n q) (v : V n) := (outsideClass z w v).image (pair v)
def charges (z w : W n q) := (changed z w).biUnion (charge z w)
def departures (z w : W n q) (v : V n) := ((changed z w).filter fun u => z u=w v).card

theorem chargeSub (z w : W n q) (F : Finset (V n × V n)) (hw : w∈words z F) :
    charges z w ⊆ F := by
  intro e he
  obtain ⟨v,hv,hh⟩ := mem_biUnion.mp he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
  obtain ⟨hc,unch⟩ := mem_sdiff.mp hu
  have col := (mem_filter.mp hc).2
  have wu : w u=z u := by simpa [changed] using unch
  exact collision z w F hw (fun eq => (mem_filter.mp hv).2 (col.symm.trans eq.symm)) (col.symm.trans wu.symm)

theorem chargeCount (z w : W n q) : (charges z w).card =
    (changed z w).sum (fun v => (outsideClass z w v).card) := by
  have dis : ((changed z w) : Set (V n)).PairwiseDisjoint (charge z w) := by
    intro v hv u hu ne
    apply Finset.disjoint_left.mpr
    intro e ev eu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ev
    obtain ⟨b,hb,eq⟩ := mem_image.mp eu
    rcases pairOptions eq with h|h
    · exact ne h.1.symm
    · exact (mem_sdiff.mp ha).2 (h.1 ▸ (show u∈changed z w from hu))
  unfold charges
  rw [card_biUnion dis]
  apply sum_congr rfl
  intro v _
  exact card_image_of_injective _ (pairInjective v)

theorem classSplit (z w : W n q) (v : V n) :
    (outsideClass z w v).card + departures z w v = (cls z (w v)).card := by
  let A := cls z (w v)
  let D := changed z w
  have eq : D.filter (fun u => z u=w v) = A ∩ D := by ext; simp [A,cls,and_comm]
  change (A \ D).card + (D.filter _).card=A.card
  rw [eq]
  exact Finset.card_sdiff_add_card_inter A D

theorem budgetLoss (z w : W n q) (F : Finset (V n × V n)) (hw : w∈words z F) :
    (changed z w).sum (fun v => (cls z (w v)).card) ≤ F.card + (changed z w).sum (departures z w) := by
  have low := card_le_card (chargeSub z w F hw)
  rw [chargeCount] at low
  simp_rw [← classSplit z w,Finset.sum_add_distrib]
  exact Nat.add_le_add_right low _

theorem sixOffDiagonal {i : Type*} [DecidableEq i] (A : Finset i) (a b c : i)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (h : A={a,b,c}) (P : i → Prop) [DecidablePred P] :
    (A.filter P).card = (if P a then 1 else 0)+(if P b then 1 else 0)+(if P c then 1 else 0) := by
  rw [h]
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c <;> simp [*,Finset.filter_insert,Finset.filter_singleton]

theorem noThree (z w : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (hw : w∈words z F) (budget : F.card ≤ 2*m-2) :
    (changed z w).card ≠ 3 := by
  intro h
  obtain ⟨a,b,c,ab,ac,bc,hd⟩ := card_eq_three.mp h
  have diff (i) (hi : i∈changed z w) : z i≠w i := (mem_filter.mp hi).2.symm
  have A := diff a (by simp [hd])
  have B := diff b (by simp [hd])
  have C := diff c (by simp [hd])
  have pen := threePenalty (z a) (z b) (z c) (w a) (w b) (w c) A B C
  have dep (v) : departures z w v = (if z a=w v then 1 else 0)+(if z b=w v then 1 else 0)+(if z c=w v then 1 else 0) := sixOffDiagonal (changed z w) a b c ab ac bc hd (fun u => z u=w v)
  have paid := budgetLoss z w F hw
  rw [hd] at paid
  simp [ab,ac,bc] at paid
  simp only [dep, A,B,C,if_false,zero_add,add_zero] at paid
  simp only [eq_comm] at pen paid
  have la := size (w a); have lb := size (w b); have lc := size (w c)
  omega

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

def swapWord (z : W n q) (a b : V n) : W n q := fun u =>
  if u=a then z b else if u=b then z a else z u
def swapSet (z : W n q) (a b : V n) :=
  (((cls z (z b)).erase b).image (pair a)) ∪ (((cls z (z a)).erase a).image (pair b))

theorem twoTight (z w : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (hw : w∈words z F) (budget : F.card ≤ 2*m-2)
    {a b : V n} (ne : a≠b) (hD : changed z w={a,b}) :
    w a=z b ∧ w b=z a ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧ F.card=2*m-2 := by
  have A : z a≠w a := ((mem_filter.mp (show a∈changed z w by simp [hD])).2).symm
  have B : z b≠w b := ((mem_filter.mp (show b∈changed z w by simp [hD])).2).symm
  have d (v) : departures z w v = (if z a=w v then 1 else 0)+(if z b=w v then 1 else 0) := by
    unfold departures; rw [hD]
    by_cases h : z a=w v <;> by_cases k : z b=w v <;> simp [*,filter_insert,filter_singleton]
  have paid := budgetLoss z w F hw
  rw [hD] at paid
  simp [ne,d,A,B] at paid
  have la := size (w a); have lb := size (w b)
  by_cases H : z a=w b <;> by_cases K : z b=w a <;> simp [H,K] at paid
  · rw [← H] at lb paid; rw [← K] at la paid
    exact ⟨K.symm,H.symm,by omega,by omega,by omega⟩
  all_goals omega

theorem movedForm (z w : W n q) {a : V n} (hD : changed z w={a}) : w=moved z a (w a) := by
  funext u
  by_cases same : u=a
  · simp [moved,same]
  · have out : u∉changed z w := by simp [hD,same]
    simpa [changed,moved,same] using out

theorem swapForm (z w : W n q) {a b : V n} (ne : a≠b) (hD : changed z w={a,b})
    (A : w a=z b) (B : w b=z a) : w=swapWord z a b := by
  funext u
  by_cases h : u=a
  · simp [h,swapWord,A]
  by_cases k : u=b
  · simp [k,swapWord,ne.symm,B]
  have out : u∉changed z w := by simp [hD,h,k]
  simpa [changed,swapWord,h,k] using out

theorem swapCharges (z w : W n q) {a b : V n} (ne : a≠b) (hD : changed z w={a,b})
    (A : w a=z b) (B : w b=z a) (diff : z a≠z b) : charges z w=swapSet z a b := by
  have ea : outsideClass z w a=(cls z (z b)).erase b := by
    ext u; simp only [outsideClass,hD,A,cls,mem_sdiff,mem_erase,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    grind
  have eb : outsideClass z w b=(cls z (z a)).erase a := by
    ext u; simp only [outsideClass,hD,B,cls,mem_sdiff,mem_erase,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    grind
  simp [charges,hD,charge,ea,eb,swapSet]

theorem swapCard (z : W n q) {a b : V n} (diff : z a≠z b) :
    (swapSet z a b).card=(cls z (z a)).card-1+((cls z (z b)).card-1) := by
  let A := ((cls z (z b)).erase b).image (pair a)
  let B := ((cls z (z a)).erase a).image (pair b)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,eq⟩ := mem_image.mp hf
    rcases pairOptions eq with h|h
    · exact diff (congrArg z h.1.symm)
    · exact (mem_erase.mp hu).1 h.1.symm
  rw [show swapSet z a b=A∪B from rfl,card_union_of_disjoint dis]
  simp [A,B,card_image_of_injective _ (pairInjective _),card_erase_of_mem,cls,add_comm]

theorem exactSwap (z w : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (hw : w∈words z F) (budget : F.card ≤ 2*m-2)
    {a b : V n} (ne : a≠b) (hD : changed z w={a,b}) :
    w=swapWord z a b ∧ F=swapSet z a b ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧
      F.card=2*m-2 ∧ z a≠z b := by
  obtain ⟨A,B,sa,sb,card⟩ := twoTight z w F m hm size hw budget ne hD
  have diff : z a≠z b := by
    have ch := (mem_filter.mp (show a∈changed z w by simp [hD])).2
    rw [A] at ch; exact ch.symm
  have sub := chargeSub z w F hw
  rw [swapCharges z w ne hD A B diff] at sub
  have eq : swapSet z a b=F := eq_of_subset_of_card_le sub (by rw [swapCard z diff,sa,sb,card]; omega)
  exact ⟨swapForm z w ne hD A B,eq.symm,sa,sb,card,diff⟩

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

theorem classification (z w : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2)
    (hw : w∈words z F) : w∈orbit z ∨
      (∃ v j, j≠z v ∧ star z v j ⊆ F ∧ w∈orbit (moved z v j)) ∨
      (∃ a b, a<b ∧ z a≠z b ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧
        F=swapSet z a b ∧ w∈orbit (swapWord z a b)) := by
  classical
  obtain ⟨g,legal,small⟩ := normalize z w F m hm size sub budget hw
  let u : W n q := fun v => g (w v)
  have undo : w∈orbit u := mem_image.mpr ⟨g.symm,mem_univ _,funext fun v => g.symm_apply_apply (w v)⟩
  change u ∈ words z F at legal
  change (changed z u).card ≤ 3 at small
  have notThree := noThree z u F m hm size legal budget
  by_cases zero : (changed z u).card=0
  · have same : u=z := by
      funext v
      have ne : v∉changed z u := by rw [card_eq_zero.mp zero]; simp
      simpa [changed] using ne
    exact Or.inl (same ▸ undo)
  by_cases one : (changed z u).card=1
  · obtain ⟨a,hd⟩ := card_eq_one.mp one
    have ch := (mem_filter.mp (show a∈changed z u by simp [hd])).2
    have eq := movedForm z u hd
    have l := (moveLegal z a (u a) F).mp (eq ▸ legal)
    exact Or.inr (Or.inl ⟨a,u a,ch,l.resolve_right ch.symm,eq ▸ undo⟩)
  have two : (changed z u).card=2 := by omega
  obtain ⟨a,b,ne,hd⟩ := card_eq_two.mp two
  have run (a b : V n) (lt : a<b) (D : changed z u={a,b}) :
      ∃ a b, a<b ∧ z a≠z b ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧
        F=swapSet z a b ∧ w∈orbit (swapWord z a b) := by
    obtain ⟨eq,full,sa,sb,_,diff⟩ := exactSwap z u F m hm size legal budget (ne_of_lt lt) D
    exact ⟨a,b,lt,diff,sa,sb,full,eq ▸ undo⟩
  rcases lt_or_gt_of_ne ne with h|h
  · exact Or.inr (Or.inr (run a b h hd))
  · exact Or.inr (Or.inr (run b a h (by rwa [Finset.pair_comm])))

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

def incident (F : Finset (V n × V n)) (c : V n) := F.filter fun e => e.1=c ∨ e.2=c

theorem incPair (a b c : V n) : ((pair a b).1=c ∨ (pair a b).2=c) ↔ (a=c ∨ b=c) := by
  unfold pair; split <;> simp [or_comm]

theorem incFan (a u : V n) (S : Finset (V n)) :
    incident (S.image (pair a)) u =
      if a=u then S.image (pair a) else if u∈S then {pair a u} else ∅ := by
  classical
  ext e
  simp only [incident,mem_filter,mem_image]
  by_cases eq : a=u
  · subst u; simp only [ite_true,mem_image,and_iff_left_iff_imp]
    rintro ⟨b,h,rfl⟩; exact (incPair ..).mpr (Or.inl rfl)
  simp only [eq,ite_false]
  by_cases h : u∈S
  · simp only [h,ite_true,mem_singleton]
    constructor
    · rintro ⟨⟨b,hb,rfl⟩,atU⟩
      exact congrArg (pair a) (((incPair ..).mp atU).resolve_left eq)
    · rintro rfl
      exact ⟨⟨u,h,rfl⟩,(incPair ..).mpr (Or.inr rfl)⟩
  · simp only [h,ite_false,notMem_empty,iff_false]
    rintro ⟨⟨b,hb,rfl⟩,atU⟩
    exact h ((((incPair ..).mp atU).resolve_left eq) ▸ hb)

theorem incSwap (z : W n q) (a b u : V n) :
    incident (swapSet z a b) u =
      incident (((cls z (z b)).erase b).image (pair a)) u ∪
      incident (((cls z (z a)).erase a).image (pair b)) u := by
  unfold incident swapSet
  exact filter_union ..

theorem degSwapA (z : W n q) {a b : V n} (ne : a≠b) :
    (incident (swapSet z a b) a).card=(cls z (z b)).card-1 := by
  rw [incSwap,incFan,incFan]
  simp [ne.symm,card_image_of_injective _ (pairInjective _),card_erase_of_mem,cls]

theorem degSwapB (z : W n q) {a b : V n} (ne : a≠b) :
    (incident (swapSet z a b) b).card=(cls z (z a)).card-1 := by
  rw [incSwap,incFan,incFan]
  simp [ne,card_image_of_injective _ (pairInjective _),card_erase_of_mem,cls]

theorem degSwapOther (z : W n q) {a b u : V n} (diff : z a≠z b) (ha : a≠u) (hb : b≠u) :
    (incident (swapSet z a b) u).card≤1 := by
  rw [incSwap,incFan,incFan]
  simp only [ha,hb,ite_false]
  by_cases ca : z u=z a <;> by_cases cb : z u=z b <;> simp_all [cls,ha.symm,hb.symm]

theorem swapUnique (z : W n q) (m : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    {a b u v : V n} (ab : a<b) (uv : u<v) (diff : z u≠z v) (same : swapSet z a b=swapSet z u v) :
    a=u ∧ b=v := by
  have endpoints (c) (hc : 2 ≤ (incident (swapSet z a b) c).card) : c=u ∨ c=v := by
    rw [same] at hc
    by_contra! h
    have := degSwapOther z diff h.1.symm h.2.symm
    omega
  have left := endpoints a (by rw [degSwapA z (ne_of_lt ab)]; have := size (z b); omega)
  have right := endpoints b (by rw [degSwapB z (ne_of_lt ab)]; have := size (z a); omega)
  rcases left with h|h <;> rcases right with k|k <;> grind

theorem noStarInSwap (z : W n q) (m : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    {a b : V n} (ab : a<b) (diff : z a≠z b) (sa : (cls z (z a)).card=m) (sb : (cls z (z b)).card=m)
    (u : V n) (j : C q) : ¬star z u j ⊆ swapSet z a b := by
  intro sub
  have small := card_le_card (filter_subset_filter (p := fun e : V n × V n => e.1=u ∨ e.2=u) sub)
  change (incident ((cls z j).image (pair u)) u).card ≤ (incident (swapSet z a b) u).card at small
  rw [incFan,if_pos rfl,card_image_of_injective _ (pairInjective _)] at small
  have lower := size j
  by_cases ha : a=u
  · subst u; rw [degSwapA z (ne_of_lt ab),sb] at small; omega
  by_cases hb : b=u
  · subst u; rw [degSwapB z (ne_of_lt ab),sa] at small; omega
  have := degSwapOther z diff ha hb; omega

theorem starUnique (z : W n q) (F : Finset (V n × V n)) (m : Nat) (size : ∀ i, m ≤ (cls z i).card)
    (budget : F.card ≤ 2*m-2) (hm : 3 ≤ m) {a b : V n} {i j : C q}
    (s : star z a i ⊆ F) (t : star z b j ⊆ F) : a=b ∧ i=j := by
  classical
  by_contra contra
  have small : ((star z a i) ∩ (star z b j)).card≤1 := by
    by_cases eq : a=b
    · subst b
      have ne : i≠j := fun h => contra ⟨rfl,h⟩
      have dis : Disjoint (star z a i) (star z a j) := by
        apply disjoint_left.mpr
        intro e si tj
        obtain ⟨u,hu,rfl⟩ := mem_image.mp si
        obtain ⟨v,hv,h⟩ := mem_image.mp tj
        have e := pairInjective a h
        exact ne ((mem_filter.mp hu).2.symm.trans ((congrArg z e.symm).trans (mem_filter.mp hv).2))
      simp [disjoint_iff_inter_eq_empty.mp dis]
    · have sub : star z a i ∩ star z b j ⊆ {pair a b} := by
        intro e h
        obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp h).1
        obtain ⟨v,hv,k⟩ := mem_image.mp (mem_inter.mp h).2
        rcases pairOptions k with p|p
        · exact False.elim (eq p.1.symm)
        · exact mem_singleton.mpr (congrArg (pair a) p.1.symm)
      simpa using card_le_card sub
  have total := card_union_add_card_inter (star z a i) (star z b j)
  have bound := card_le_card (union_subset s t)
  rw [starCard,starCard] at total
  have := size i; have := size j
  omega

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

theorem swapLegal (z : W n q) {a b : V n} (ne : a≠b) (diff : z a≠z b) :
    swapWord z a b ∈ words z (swapSet z a b) := by
  classical
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rintro ⟨u,v⟩ he eq
  obtain ⟨edge,kept⟩ := mem_sdiff.mp he
  obtain ⟨lt,cross⟩ := (mem_filter.mp edge).2
  change u<v at lt
  change z u≠z v at cross
  have uv := ne_of_lt lt
  apply kept
  unfold swapSet
  by_cases ua : u=a
  · subst u
    by_cases vb : v=b
    · subst v; simp [swapWord,ne,ne.symm,diff,diff.symm] at eq
    have col : z b=z v := by simpa [swapWord,uv.symm,vb] using eq
    exact mem_union_left _ (mem_image.mpr ⟨v,mem_erase.mpr ⟨vb,by simp [cls,col]⟩,by simp [pair,lt]⟩)
  by_cases ub : u=b
  · subst u
    by_cases va : v=a
    · subst v; simp [swapWord,ne,ne.symm,diff,diff.symm] at eq
    have col : z a=z v := by simpa [swapWord,ne.symm,uv.symm,va] using eq
    exact mem_union_right _ (mem_image.mpr ⟨v,mem_erase.mpr ⟨va,by simp [cls,col]⟩,by simp [pair,lt]⟩)
  by_cases va : v=a
  · subst v
    have col : z u=z b := by simpa [swapWord,ua,ub] using eq
    exact mem_union_left _ (mem_image.mpr ⟨u,mem_erase.mpr ⟨ub,by simp [cls,col]⟩,by simp [pair,not_lt_of_gt lt]⟩)
  by_cases vb : v=b
  · subst v
    have col : z u=z a := by simpa [swapWord,ua,ub,ne.symm] using eq
    exact mem_union_right _ (mem_image.mpr ⟨u,mem_erase.mpr ⟨ua,by simp [cls,col]⟩,by simp [pair,not_lt_of_gt lt]⟩)
  exact False.elim (cross (by simpa [swapWord,ua,ub,va,vb] using eq))

theorem swapOnto (z : W n q) (onto : Function.Surjective z) {a b : V n} (ne : a≠b) :
    Function.Surjective (swapWord z a b) := by
  intro i; obtain ⟨v,rfl⟩ := onto i
  by_cases ha : v=a
  · subst v; exact ⟨b,by simp [swapWord,ne.symm]⟩
  by_cases hb : v=b
  · subst v; exact ⟨a,by simp [swapWord]⟩
  exact ⟨v,by simp [swapWord,ha,hb]⟩

theorem swapDisjoint (z : W n q) {a b : V n} (diff : z a≠z b) (size : 2 ≤ (cls z (z a)).card) :
    Disjoint (orbit z) (orbit (swapWord z a b)) := by
  obtain ⟨u,h,ua⟩ := mate z (z a) a size
  have ub : u≠b := by rintro rfl; exact diff h.symm
  apply disjointColors h
  simpa [swapWord,ua,ub,h] using diff

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}
abbrev Tag (n q : Nat) := Sum (V n × C q) (V n × V n)
def model (z : W n q) : Tag n q → W n q
  | .inl (v,j) => moved z v j
  | .inr (a,b) => swapWord z a b
def event (z : W n q) (F : Finset (V n × V n)) (m : Nat) : Tag n q → Prop
  | .inl (v,j) => j≠z v ∧ star z v j ⊆ F
  | .inr (a,b) => a<b ∧ z a≠z b ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧ F=swapSet z a b

theorem uniqueTag (z : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (budget : F.card ≤ 2*m-2)
    (x y : Tag n q) (hx : event z F m x) (hy : event z F m y) : x=y := by
  rcases x with ⟨v,j⟩|⟨a,b⟩ <;> rcases y with ⟨u,i⟩|⟨c,d⟩
  · obtain ⟨rfl,rfl⟩ := starUnique z F m size budget hm hx.2 hy.2
    rfl
  · obtain ⟨lt,dc,sc,sd,rfl⟩ := hy
    exact (noStarInSwap z m hm size lt dc sc sd v j hx.2).elim
  · obtain ⟨lt,dc,sc,sd,rfl⟩ := hx
    exact (noStarInSwap z m hm size lt dc sc sd u i hy.2).elim
  · obtain ⟨ab,_,_,_,first⟩ := hx
    obtain ⟨cd,dc,_,_,second⟩ := hy
    obtain ⟨rfl,rfl⟩ := swapUnique z m hm size ab cd dc (first.symm.trans second)
    rfl

theorem eventProper (z : W n q) (F : Finset (V n × V n)) (m : Nat) (x : Tag n q)
    (hx : event z F m x) : model z x ∈ words z F := by
  rcases x with ⟨v,j⟩|⟨a,b⟩
  · exact (moveLegal z v j F).mpr (Or.inl hx.2)
  · obtain ⟨ab,diff,_,_,rfl⟩ := hx
    exact swapLegal z (ne_of_lt ab) diff

theorem eventGeometry (z : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (x : Tag n q) (hx : event z F m x) :
    Function.Surjective z ∧ Function.Surjective (model z x) ∧ Disjoint (orbit z) (orbit (model z x)) := by
  have two (i) : 2 ≤ (cls z i).card := by have := size i; omega
  have onto : Function.Surjective z := by
    intro i; obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (cls z i).card by have := two i; omega)
    exact ⟨v,(mem_filter.mp hv).2⟩
  refine ⟨onto,?_⟩
  rcases x with ⟨v,j⟩|⟨a,b⟩
  · constructor
    · intro i; obtain ⟨u,col,h⟩ := mate z i v (two i)
      exact ⟨u,by simpa [model,moved,h] using col⟩
    · obtain ⟨u,col,h⟩ := mate z (z v) v (two _)
      exact disjointColors col (show model z (Sum.inl (v,j)) u ≠ model z (Sum.inl (v,j)) v by simpa [model,moved,h,col] using hx.1.symm)
  · exact ⟨swapOnto z onto (ne_of_lt hx.1),swapDisjoint z hx.2.1 (two _)⟩

theorem classTag (z w : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2)
    (hw : w∈words z F) : w∈orbit z ∨ ∃ l : Tag n q, event z F m l ∧ w∈orbit (model z l) := by
  rcases classification z w F m hm size sub budget hw with H|⟨v,j,ne,star,mem⟩|⟨a,b,lt,d,sa,sb,f,mem⟩
  · exact Or.inl H
  · exact Or.inr ⟨.inl (v,j),⟨ne,star⟩,mem⟩
  · exact Or.inr ⟨.inr (a,b),⟨lt,d,sa,sb,f⟩,mem⟩

theorem wordsTagged (z : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2)
    (l : Tag n q) (hl : event z F m l) : words z F = orbit z ∪ orbit (model z l) := by
  apply Subset.antisymm _ (union_subset (orbitLegal (baseLegal z F)) (orbitLegal (eventProper z F m l hl)))
  intro w hw
  rcases classTag z w F m hm size sub budget hw with h|⟨k,hk,h⟩
  · exact mem_union_left _ h
  · obtain rfl := uniqueTag z F m hm size budget l k hl hk
    exact mem_union_right _ h

theorem wordsUntagged (z : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2)
    (hl : ¬∃ l, event z F m l) : words z F=orbit z := by
  apply Subset.antisymm _ (orbitLegal (baseLegal z F))
  intro w hw
  rcases classTag z w F m hm size sub budget hw with h|⟨k,hk,_⟩
  · exact h
  · exact (hl ⟨k,hk⟩).elim

theorem zOnto (z : W n q) {m : Nat} (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card) :
    Function.Surjective z := by
  intro i
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (cls z i).card by have := size i; omega)
  exact ⟨v,(mem_filter.mp hv).2⟩

theorem allCard (z : W n q) (F : Finset (V n × V n)) (m : Nat) (hm : 3 ≤ m)
    (size : ∀ i, m ≤ (cls z i).card) (sub : F ⊆ edges z) (budget : F.card ≤ 2*m-2) :
    (words z F).card=q.factorial ∨ (words z F).card=2*q.factorial := by
  classical
  by_cases H : ∃ l, event z F m l
  · obtain ⟨l,hl⟩ := H
    obtain ⟨a,b,dis⟩ := eventGeometry z F m hm size l hl
    right; rw [wordsTagged z F m hm size sub budget l hl,card_union_of_disjoint dis,orbitCard z a,orbitCard _ b]; omega
  · exact Or.inl ((congrArg Finset.card (wordsUntagged z F m hm size sub budget H)).trans (orbitCard z (zOnto z hm size)))

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

theorem swapSubset (z : W n q) {a b : V n} (diff : z a≠z b) : swapSet z a b ⊆ edges z := by
  apply union_subset
  · exact (image_mono (pair a) (erase_subset _ _)).trans (starSub z a (z b) diff)
  · exact (image_mono (pair b) (erase_subset _ _)).trans (starSub z b (z a) diff.symm)

noncomputable def layer (z : W n q) (m t : Nat) (G : Tag n q → Prop) (l : Tag n q) := by
  classical
  exact ((edges z).powersetCard t).filter fun F => event z F m l ∧ G l

theorem moveLayer (z : W n q) (m t : Nat) (G : Tag n q → Prop) (v : V n) (j : C q) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (layer z m t G (.inl (v,j))).card =
      if j≠z v ∧ (cls z j).card≤t ∧ G (.inl (v,j)) then
        Nat.choose ((edges z).card-(cls z j).card) (t-(cls z j).card) else 0 := by
  classical
  try dsimp only
  split_ifs with h
  · obtain ⟨ne,lt,good⟩ := h
    convert starCount z v j ne.symm t lt using 1
    congr 1
    ext F
    simp [layer,event,ne,good]
  · unfold layer
    rw [card_eq_zero,filter_eq_empty_iff]
    intro F hF hit
    obtain ⟨⟨ne,contain⟩,good⟩ := hit
    exact h ⟨ne, by simpa only [starCard,(mem_powersetCard.mp hF).2] using card_le_card contain,good⟩

theorem swapLayer (z : W n q) (m t : Nat) (G : Tag n q → Prop) (a b : V n) (hm : 3 ≤ m) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (layer z m t G (.inr (a,b))).card =
    if t=2*m-2 ∧ a<b ∧ z a≠z b ∧ (cls z (z a)).card=m ∧ (cls z (z b)).card=m ∧ G (.inr (a,b)) then 1 else 0 := by
  classical
  try dsimp only
  split_ifs with h
  · obtain ⟨rfl,lt,d,sa,sb,good⟩ := h
    have eligible : swapSet z a b∈(edges z).powersetCard (2*m-2) :=
      mem_powersetCard.mpr ⟨swapSubset z d,by rw [swapCard z d,sa,sb]; omega⟩
    apply card_eq_one.mpr
    refine ⟨swapSet z a b,?_⟩
    ext F
    simp only [layer,mem_filter,event,lt,d,sa,sb,good,true_and,and_true,mem_singleton]
    exact ⟨fun h => h.2.2,fun h => ⟨h ▸ eligible,d,h⟩⟩
  · unfold layer
    rw [card_eq_zero,filter_eq_empty_iff]
    intro F hF hit
    obtain ⟨⟨lt,d,sa,sb,rfl⟩,good⟩ := hit
    have count := (mem_powersetCard.mp hF).2
    rw [swapCard z d,sa,sb] at count
    exact h ⟨by omega,lt,d,sa,sb,good⟩

noncomputable def exceptional (z : W n q) (m t : Nat) (G : Tag n q → Prop) := by
  classical
  exact ((edges z).powersetCard t).filter fun F => ∃ l, event z F m l ∧ G l

theorem layersSum (z : W n q) (m t : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    (budget : t ≤ 2*m-2) (G : Tag n q → Prop) :
    (exceptional z m t G).card = ∑ l : Tag n q, (layer z m t G l).card := by
  classical
  have eq : exceptional z m t G = univ.biUnion (layer z m t G) := by
    ext F
    simp only [exceptional,mem_filter,mem_biUnion,layer,mem_univ,true_and]; aesop
  rw [eq]
  apply card_biUnion
  intro l _ k _ ne
  apply disjoint_left.mpr
  intro F f g
  have first := mem_filter.mp (show F∈layer z m t G l from f)
  have second := mem_filter.mp (show F∈layer z m t G k from g)
  have card := (mem_powersetCard.mp first.1).2
  exact ne (uniqueTag z F m hm size (card ▸ budget) l k first.2.1 second.2.1)

theorem countTags (z : W n q) (m t : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    (budget : t ≤ 2*m-2) (G : Tag n q → Prop) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (exceptional z m t G).card =
      (∑ v, ((univ : Finset (C q)).filter (fun j => j≠z v ∧ (cls z j).card≤t ∧ G (.inl (v,j)))).sum
        (fun j => Nat.choose ((edges z).card-(cls z j).card) (t-(cls z j).card))) +
       (if t=2*m-2 then ((edges z).filter fun e => (cls z (z e.1)).card=m ∧ (cls z (z e.2)).card=m ∧ G (.inr e)).card else 0) := by
  classical
  try dsimp only
  rw [layersSum z m t hm size budget G,Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    convert moveLayer z m t G v j using 1 <;> congr!
  · by_cases endpt : t=2*m-2
    · rw [if_pos endpt]
      simp_rw [show ∀ e : V n × V n, (layer z m t G (.inr e)).card =
          if e.1<e.2 ∧ z e.1≠z e.2 ∧ (cls z (z e.1)).card=m ∧ (cls z (z e.2)).card=m ∧ G (.inr e) then 1 else 0 by
            rintro ⟨a,b⟩; simpa [endpt] using swapLayer z m t G a b hm]
      simp [edges,Finset.filter_filter,and_assoc]
    · rw [if_neg endpt]
      apply sum_eq_zero
      rintro ⟨a,b⟩ _
      simpa [endpt] using swapLayer z m t G a b hm

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}
def eligibleColors (z : W n q) (m : Nat) := univ.filter fun i => (cls z i).card=m
def live (z : W n q) (m : Nat) := univ.filter fun v => (cls z (z v)).card=m
def eligibleEdges (z : W n q) (m : Nat) := (edges z).filter fun e => (cls z (z e.1)).card=m ∧ (cls z (z e.2)).card=m

theorem liveCard (z : W n q) (m : Nat) : (live z m).card=(eligibleColors z m).card*m := by
  have h : ((live z m) : Set (V n)).MapsTo z (eligibleColors z m) := by intro v hv; simpa [live,eligibleColors] using hv
  rw [card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _i ∈ eligibleColors z m, m := by
      apply sum_congr rfl
      intro i hi
      have val := (mem_filter.mp hi).2
      have eq : (live z m).filter (fun v => z v=i)=cls z i := by
        ext u
        change (u∈(univ.filter _).filter _) ↔ u∈univ.filter _
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨fun H => H.2,fun H => ⟨H ▸ val,H⟩⟩
      rw [eq]; exact val
    _ = _ := by simp

theorem eligibleCard (z : W n q) (m : Nat) : (eligibleEdges z m).card =
    Nat.choose (eligibleColors z m).card 2 * m^2 := by
  classical
  let L := live z m
  let O := (L ×ˢ L).filter (fun e => z e.1≠z e.2)
  let E := eligibleEdges z m
  have separate (v) (hv : v∈L) : (L.filter (fun u => z v≠z u)).card=L.card-m := by
    have eq : L.filter (fun u => z v=z u)=cls z (z v) := by
      ext u
      have h := (mem_filter.mp (show v∈live z m from hv)).2
      simp only [L,live,mem_filter,mem_univ,true_and]
      constructor
      · exact fun k => mem_filter.mpr ⟨mem_univ _,k.2.symm⟩
      · intro k
        have zv := (mem_filter.mp k).2
        exact ⟨zv ▸ h,zv.symm⟩
    have H := card_filter_add_card_filter_not (s:=L) (fun u => z v=z u)
    rw [eq,(mem_filter.mp (show v∈live z m from hv)).2] at H
    change m + (L.filter (fun u => z v≠z u)).card = L.card at H
    omega
  have oriented : O.card = L.card*(L.card-m) := by
    calc
      O.card = ∑ v ∈ L, ∑ u ∈ L, (if z v≠z u then 1 else 0 : Nat) := by
        rw [← sum_product']; simp only [sum_boole,Nat.cast_id,O]
      _ = _ := by
        simp only [sum_boole,Nat.cast_id]
        rw [sum_congr rfl separate]
        simp
  let opp := E.image Prod.swap
  have dis : Disjoint E opp := by
    apply disjoint_left.mpr
    rintro ⟨a,b⟩ h1 h2
    obtain ⟨⟨u,v⟩,hsrc,eq⟩ := mem_image.mp h2
    have lt1 := (mem_filter.mp (mem_filter.mp (show (a,b)∈eligibleEdges z m from h1)).1).2.1
    have lt2 := (mem_filter.mp (mem_filter.mp (show (u,v)∈eligibleEdges z m from hsrc)).1).2.1
    change a<b at lt1; change u<v at lt2
    simp at eq; grind
  have cover : O=E∪opp := by
    ext e; obtain ⟨a,b⟩ := e
    have rev : (a,b)∈opp ↔ (b,a)∈E := by
      constructor
      · intro h; obtain ⟨⟨u,v⟩,hh,e⟩ := mem_image.mp h; simpa using (show (b,a)=(u,v) from congrArg Prod.swap e.symm) ▸ hh
      · exact fun h => mem_image.mpr ⟨(b,a),h,rfl⟩
    rw [mem_union,rev]
    simp [O,E,L,live,eligibleEdges,edges]; grind
  have doubled := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,show opp.card=E.card from card_image_of_injective _ Prod.swap_injective] at doubled
  rw [oriented,show L.card=(eligibleColors z m).card*m from liveCard z m] at doubled
  let k := (eligibleColors z m).card
  change k*m*(k*m-m)=E.card+E.card at doubled
  change E.card=k.choose 2*m^2
  have two : k.choose 2 * 2=k*(k-1) := by
    rw [Nat.choose_two_right,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)]
  cases K : k with
  | zero =>
    rw [K] at doubled
    simp only [Nat.zero_mul] at doubled
    have zeroE : E.card=0 := Nat.eq_zero_of_add_eq_zero_left doubled.symm
    rw [zeroE]
    norm_num
  | succ j =>
    rw [K,Nat.succ_mul,Nat.add_sub_cancel] at doubled
    rw [K,Nat.succ_sub_one] at two
    nlinarith [congrArg (fun a : Nat => a*m^2) two]

end PEqualNP.Outside.L_meta_69728

namespace PEqualNP.Outside.L_meta_69728
open Finset
variable {n q : Nat}

theorem weightedMoves (z : W n q) (t : Nat) (f : C q → Nat) :
    (∑ v, ((univ : Finset (C q)).filter fun j => j≠z v ∧ (cls z j).card≤t).sum f) =
    ∑ j, if (cls z j).card≤t then (n-(cls z j).card)*f j else 0 := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : (cls z j).card≤t
  · simp only [h,and_true,ite_true]
    have card : ((univ : Finset (V n)).filter (fun v => j≠z v)).card=n-(cls z j).card := by
      have all := card_filter_add_card_filter_not (s:=(univ : Finset (V n))) (fun v => z v=j)
      change (cls z j).card + ((univ : Finset (V n)).filter (fun v => z v≠j)).card=_ at all
      simp only [card_univ,Fintype.card_fin] at all
      have sym : ((univ : Finset (V n)).filter fun v => j≠z v)=univ.filter (fun v => z v≠j) := by
        ext v; simp [eq_comm]
      rw [sym]; omega
    rw [← sum_filter,Finset.sum_const,smul_eq_mul,card]
  · simp [h]

theorem totalBad (z : W n q) (m t : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    (budget : t ≤ 2*m-2) :
    (exceptional z m t (fun _ => True)).card =
    (∑ j, if (cls z j).card≤t then (n-(cls z j).card)*Nat.choose ((edges z).card-(cls z j).card) (t-(cls z j).card) else 0)
    + (if t=2*m-2 then Nat.choose (eligibleColors z m).card 2*m^2 else 0) := by
  classical
  have H := countTags z m t hm size budget (fun _ => True)
  simp only [and_true] at H
  convert H.trans ?_ using 1
  rw [weightedMoves]
  by_cases en : t=2*m-2
  · simp only [en,ite_true,add_right_inj]
    exact eligibleCard z m
  · simp [en]

noncomputable def orbitWt {h : Nat} (w : W n q) (wt : W n q → Fin h → ℚ) (i : Fin h) :=
  (univ : Finset (Equiv.Perm (C q))).sum (fun g => wt (fun v => g (w v)) i)

theorem representedScore (z : W n q) (m t : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    (budget : t ≤ 2*m-2) {h : Nat} (wt : W n q → Fin h → ℚ) (A : (Fin h → ℚ) → Prop) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (((edges z).powersetCard t).filter fun F => q.factorial<(words z F).card ∧
      A (fun i => (words z F).sum fun w => wt w i)) =
    exceptional z m t (fun l => A (fun i => orbitWt z wt i + orbitWt (model z l) wt i)) := by
  classical
  ext F
  simp only [exceptional,mem_filter]
  refine and_congr_right fun hf => ?_
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hf
  have bound : F.card ≤ 2*m-2 := card ▸ budget
  by_cases existsTag : ∃ l, event z F m l
  · obtain ⟨l,hl⟩ := existsTag
    have W := wordsTagged z F m hm size sub bound l hl
    obtain ⟨onto,onto',dis⟩ := eventGeometry z F m hm size l hl
    have extra : q.factorial<(words z F).card := by
      rw [W,card_union_of_disjoint dis,orbitCard z onto,orbitCard _ onto']
      exact Nat.lt_add_of_pos_right (Nat.factorial_pos q)
    have score : (fun i => (words z F).sum (fun w => wt w i)) =
        fun i => orbitWt z wt i + orbitWt (model z l) wt i := by
      funext i
      rw [W,sum_union dis,scoreOrbit z onto,scoreOrbit _ onto']; rfl
    rw [score]
    constructor
    · exact fun hit => ⟨l,hl,hit.2⟩
    · rintro ⟨k,hk,ok⟩
      obtain rfl := uniqueTag z F m hm size bound l k hl hk
      exact ⟨extra,ok⟩
  · have cardEq := congrArg Finset.card (wordsUntagged z F m hm size sub bound existsTag)
    rw [orbitCard z (zOnto z hm size)] at cardEq
    constructor
    · exact fun h => False.elim ((Nat.ne_of_lt h.1) cardEq.symm)
    · exact fun ⟨l,hl,_⟩ => (existsTag ⟨l,hl⟩).elim

theorem representedBad (z : W n q) (m t : Nat) (hm : 3 ≤ m) (size : ∀ i, m ≤ (cls z i).card)
    (budget : t ≤ 2*m-2) : (((edges z).powersetCard t).filter fun F => q.factorial<(words z F).card) =
    exceptional z m t (fun _ => True) := by
  classical
  simpa only [and_true] using representedScore z m t hm size budget (h:=0) (fun _ _ => 0) (fun _ => True)

end PEqualNP.Outside.L_meta_69728
namespace PEqualNP.Outside.L_meta_69728

noncomputable def canonicalFilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (fun a => Classical.propDecidable (p a)) s

theorem filterCanon {α : Type*} (p : α → Prop) (inst : DecidablePred p) (s : Finset α) :
    @Finset.filter α p inst s = canonicalFilter p s := by
  unfold canonicalFilter
  congr

noncomputable def canonicalIf {α : Sort*} (p : Prop) (a b : α) := @ite α p (Classical.propDecidable p) a b

theorem ifCanon {α : Sort*} (p : Prop) (inst : Decidable p) (a b : α) :
    @ite α p inst a b = canonicalIf p a b := by
  unfold canonicalIf
  congr

end PEqualNP.Outside.L_meta_69728

open PEqualNP.Outside.L_meta_69728 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_69728 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m : Nat), 2 ≤ q → 3 ≤ m →
  let C := Fin q
  let V := Fin n
  let W := V → C
  let sites := (Finset.univ : Finset V)
  let colors := (Finset.univ : Finset C)
  let perms := (Finset.univ : Finset (Equiv.Perm C))
  ∀ z : W,
    let a := fun i : C => (sites.filter (fun v => z v = i)).card
    let edges := (Finset.univ : Finset (V × V)).filter (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2)
    (∀ i, m ≤ a i) →
    let words := fun F : Finset (V × V) => (Finset.univ : Finset W).filter
      (fun w => ∀ e ∈ edges \ F, w e.1 ≠ w e.2)
    let M := edges.card
    let Q := Nat.factorial q
    ∀ t ≤ 2*m-2,
      let sets := edges.powersetCard t
      let s := colors.sum (fun j => if a j ≤ t then (n-a j)*Nat.choose (M-a j) (t-a j) else 0)
      let p := Nat.choose ((colors.filter (fun i => a i = m)).card) 2 * m^2
      (∀ F ∈ sets, (words F).card = Q ∨ (words F).card = 2*Q) ∧
      (sets.filter (fun F => Q < (words F).card)).card = s + (if t = 2*m-2 then p else 0) ∧
      ∀ (h : Nat) (x : Fin h → W) (B : ℚ) (A : (Fin h → ℚ) → Prop),
        let wt := fun (w : W) (i : Fin h) => B^((sites.filter (fun v => x i v = w v)).card)
        let orb := fun (w : W) (i : Fin h) => perms.sum (fun g => wt (fun v => g (w v)) i)
        let score := fun (F : Finset (V × V)) (i : Fin h) => (words F).sum (fun w => wt w i)
        let hit := fun w : W => A (fun i => orb z i + orb w i)
        let one := sites.sum (fun v => (colors.filter (fun j => j ≠ z v ∧ a j ≤ t ∧
          hit (fun u => if u=v then j else z u))).sum (fun j => Nat.choose (M-a j) (t-a j)))
        let two := (edges.filter (fun e => a (z e.1) = m ∧ a (z e.2) = m ∧
          hit (fun u => if u=e.1 then z e.2 else if u=e.2 then z e.1 else z u))).card
        (sets.filter (fun F => Q < (words F).card ∧ A (score F))).card =
          one + (if t = 2*m-2 then two else 0)) := by
  classical
  dsimp only
  intro n q m hq hm z given t budget
  have size (i : Fin q) : m ≤ (cls z i).card := by
    convert given i using 1 <;> unfold cls <;> congr!
  constructor
  · intro F hF
    have hf : F∈(edges z).powersetCard t := by convert hF using 1 <;> unfold edges <;> congr!
    obtain ⟨sub,ct⟩ := Finset.mem_powersetCard.mp hf
    convert allCard z F m hm size sub (ct ▸ budget) using 1 <;> unfold words edges <;> congr!
  constructor
  · have answer := (congrArg Finset.card (representedBad z m t hm size budget)).trans (totalBad z m t hm size budget)
    convert answer using 1 <;> simp only [eligibleColors,words,edges,cls,filterCanon,ifCanon] <;> congr!
  · intro h x B A
    let wt : W n q → Fin h → ℚ := fun w i => B^((Finset.univ.filter (fun v => x i v=w v)).card)
    let G := fun l : Tag n q => A (fun i => orbitWt z wt i + orbitWt (model z l) wt i)
    have lhs := congrArg Finset.card (representedScore z m t hm size budget wt A)
    have rhs := countTags z m t hm size budget G
    have answer := lhs.trans rhs
    convert answer using 1 <;> simp only [words,edges,cls,G,wt,orbitWt,model,moved,swapWord,filterCanon,ifCanon] <;> congr!
