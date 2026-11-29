import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

-- Graph-fiber identities used in L_meta_56939 and L_meta_53216.
namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples
open Finset
open scoped Classical

variable {n c : ℕ} (color : Fin n → Fin c)

noncomputable def comp (j : Fin c) : Finset (Fin n) := univ.filter (fun i => color i = j)
noncomputable def nm (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ comp color (color i) ⊆ x)
noncomputable def U (T : Finset (Fin c)) : Finset (Fin n) := univ.filter (fun i => color i ∈ T)
noncomputable def fl (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), min (w x) (w (x ∪ comp color j))
noncomputable def ms (w : Finset (Fin n) → ℕ) (z : Finset (Fin n)) : ℕ :=
  ∑ x ∈ univ.filter (fun x => nm color x = z), w x
noncomputable def gp (w : Finset (Fin n) → ℕ) (f g : Finset (Fin n) → Bool) : ℕ :=
  ∑ x ∈ univ.filter (fun x => f x ≠ g x), w x
noncomputable def fr (z : Finset (Fin n)) : Finset (Fin c) :=
  univ.filter (fun j => Disjoint z (comp color j))
noncomputable def tt (x : Finset (Fin n)) : Finset (Fin c) := univ.filter (fun j => comp color j ⊆ x)
noncomputable def ps (w : Finset (Fin n) → ℕ) (j : Fin c) : ℕ :=
  ∑ x ∈ univ.filter (fun x => Disjoint x (comp color j)), (w x + w (x ∪ comp color j))

theorem mem_comp {i : Fin n} {j : Fin c} : i ∈ comp color j ↔ color i = j := by simp [comp]

theorem comp_ne (onto : Function.Surjective color) (j : Fin c) : (comp color j).Nonempty := by
  obtain ⟨i, hi⟩ := onto j
  exact ⟨i, (mem_comp color).2 hi⟩

theorem comp_disj {j j' : Fin c} (h : j ≠ j') : Disjoint (comp color j) (comp color j') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [mem_comp] at hi hi'
  exact h (hi.symm.trans hi')

theorem mem_nm {i : Fin n} {x : Finset (Fin n)} :
    i ∈ nm color x ↔ i ∈ x ∧ ¬ comp color (color i) ⊆ x := by simp [nm]

theorem nm_sub (x : Finset (Fin n)) : nm color x ⊆ x := filter_subset _ _

theorem nm_union {x : Finset (Fin n)} {j : Fin c} (h : Disjoint x (comp color j)) :
    nm color (x ∪ comp color j) = nm color x := by
  ext i
  simp only [mem_nm, mem_union]
  constructor
  · rintro ⟨hi, hns⟩
    rcases hi with hi | hi
    · refine ⟨hi, fun hs => hns (hs.trans subset_union_left)⟩
    · exfalso
      apply hns
      rw [(mem_comp color).1 hi]
      exact subset_union_right
  · rintro ⟨hi, hns⟩
    refine ⟨Or.inl hi, fun hs => hns ?_⟩
    have hij : color i ≠ j := by
      intro e
      exact Finset.disjoint_left.1 h hi ((mem_comp color).2 e)
    intro k hk
    rcases mem_union.1 (hs hk) with h1 | h1
    · exact h1
    · exfalso
      exact hij (((mem_comp color).1 hk).symm.trans ((mem_comp color).1 h1))

theorem nm_disj (x : Finset (Fin n)) (j : Fin c) :
    Disjoint (nm color x) (comp color j) ↔ Disjoint x (comp color j) ∨ comp color j ⊆ x := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    obtain ⟨hd, hs⟩ := hn
    rw [Finset.not_disjoint_iff] at hd
    obtain ⟨i, hx, hc⟩ := hd
    have hci := (mem_comp color).1 hc
    have : i ∈ nm color x := by
      rw [mem_nm, hci]
      exact ⟨hx, hs⟩
    exact Finset.disjoint_left.1 h this hc
  · rintro (h | h)
    · exact Finset.disjoint_of_subset_left (nm_sub color x) h
    · rw [Finset.disjoint_left]
      intro i hi hc
      rw [mem_nm, (mem_comp color).1 hc] at hi
      exact hi.2 h

theorem dec (x : Finset (Fin n)) : x = nm color x ∪ U color (tt color x) := by
  ext i
  simp only [mem_union, mem_nm, U, tt, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    by_cases h : comp color (color i) ⊆ x
    · exact Or.inr h
    · exact Or.inl ⟨hi, h⟩
  · rintro (h | h)
    · exact h.1
    · exact h ((mem_comp color).2 rfl)

theorem tt_fr (x : Finset (Fin n)) : tt color x ⊆ fr color (nm color x) := by
  intro j hj
  simp only [tt, fr, mem_filter, mem_univ, true_and] at hj ⊢
  exact (nm_disj color x j).2 (Or.inr hj)

theorem U_insert (j : Fin c) (T : Finset (Fin c)) :
    U color (insert j T) = U color T ∪ comp color j := by
  ext i
  simp [U, comp, or_comm]

theorem U_disj {j : Fin c} {T : Finset (Fin c)} (h : j ∉ T) : Disjoint (U color T) (comp color j) := by
  rw [Finset.disjoint_left]
  intro i hi hc
  simp only [U, mem_filter, mem_univ, true_and] at hi
  rw [(mem_comp color).1 hc] at hi
  exact h hi

theorem U_empty : U color (∅ : Finset (Fin c)) = ∅ := by
  ext i
  simp [U]

theorem nm_orbit (z : Finset (Fin n)) (T : Finset (Fin c)) (hT : T ⊆ fr color z) :
    nm color (z ∪ U color T) = nm color z := by
  induction T using Finset.induction_on with
  | empty => simp [U_empty]
  | insert j T hj ih =>
    have hT' : T ⊆ fr color z := (subset_insert _ _).trans hT
    have hjz : Disjoint z (comp color j) := by
      have := hT (mem_insert_self _ _)
      simpa [fr] using this
    have hd : Disjoint (z ∪ U color T) (comp color j) :=
      disjoint_union_left.2 ⟨hjz, U_disj color hj⟩
    rw [U_insert, ← union_assoc, nm_union color hd, ih hT']

end PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
variable {α : Type} [DecidableEq α]
abbrev Row (α : Type) := Finset α
theorem notBoth {B x : Row α} (ne : B.Nonempty) (l : Disjoint x B) : ¬ B⊆x := by
  obtain ⟨a,ha⟩ := ne;exact fun h => Finset.disjoint_left.mp l (h ha) ha
theorem loErase (x B : Row α) : Disjoint (x\B) B := Finset.sdiff_disjoint
theorem recover {B x : Row α} (h : Disjoint x B) : (x∪B)\B=x := Finset.union_sdiff_cancel_right h
theorem restore {B x : Row α} (h : B⊆x) : x\B∪B=x := Finset.sdiff_union_of_subset h
theorem high (x B : Row α) : B⊆x∪B := Finset.subset_union_right
theorem pairsSum (S : Finset (Row α)) (B : Row α) (ne : B.Nonempty)
    (closed : ∀x,Disjoint x B → (x∈S ↔ x∪B∈S)) (f : Row α → ℕ) :
    S.sum f=(S.filter (fun x => Disjoint x B)).sum (fun x => f x+f (x∪B))+
      (S.filter (fun x => ¬Disjoint x B ∧ ¬B⊆x)).sum f := by
  classical
  let L := S.filter (fun x => Disjoint x B)
  let H := S.filter (fun x => B⊆x)
  let R := S.filter (fun x => ¬Disjoint x B ∧ ¬B⊆x)
  have hi : H=L.image (fun x => x∪B) := by
    ext x;simp only [H,L,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨inside,h⟩; have eq := restore h
      exact ⟨x\B,⟨(closed _ (loErase _ _)).mpr (by rwa [eq]),loErase _ _⟩,eq⟩
    · rintro ⟨y,⟨inside,h⟩,rfl⟩;exact ⟨(closed _ h).mp inside,high _ _⟩
  have hl : Disjoint L H := Finset.disjoint_left.mpr (fun x h k => notBoth ne (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2)
  have hr : Disjoint (L∪H) R := by
    apply Finset.disjoint_left.mpr;intro x h k;rcases Finset.mem_union.mp h with l|u
    · exact (Finset.mem_filter.mp k).2.1 (Finset.mem_filter.mp l).2
    · exact (Finset.mem_filter.mp k).2.2 (Finset.mem_filter.mp u).2
  have decomp : (L∪H)∪R=S := by ext x;simp [L,H,R];tauto
  have inj : Set.InjOn (fun x : Row α => x∪B) L := by
    intro x hx y hy h
    simpa only [recover (Finset.mem_filter.mp hx).2,recover (Finset.mem_filter.mp hy).2] using congrArg (fun t : Row α => t\B) h
  change S.sum f=L.sum _+R.sum f
  calc
    S.sum f = ((L∪H)∪R).sum f := by rw [decomp]
    _ = (L.sum f+H.sum f)+R.sum f := by rw [Finset.sum_union hr,Finset.sum_union hl]
    _ = _ := by rw [hi,Finset.sum_image inj,Finset.sum_add_distrib]
theorem pairCompare (S : Finset (Row α)) (B : Row α) (ne : B.Nonempty)
    (closed : ∀x,Disjoint x B → (x∈S ↔ x∪B∈S)) (f g : Row α → ℕ)
    (pairs : ∀x∈S,Disjoint x B → f x+f (x∪B) ≤ g x+g (x∪B))
    (other : ∀x∈S,¬Disjoint x B → ¬ B⊆x → f x≤g x) : S.sum f ≤ S.sum g := by
  rw [pairsSum S B ne closed f,pairsSum S B ne closed g];apply Nat.add_le_add
  · apply Finset.sum_le_sum; intro x h;exact pairs x (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2
  · apply Finset.sum_le_sum; intro x h;obtain ⟨h,a,b⟩ := Finset.mem_filter.mp h;exact other x h a b
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α]
def lowSet (C : Row α) := Finset.univ.filter (fun x : Row α => Disjoint x C)
def overlap (C : Row α) (w : Row α → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
abbrev Word (n : ℕ) := Finset (Fin n)
def block (color : Fin n → Fin c) (j : Fin c) := Finset.univ.filter (fun i => color i=j)
theorem inBlock (color : Fin n → Fin c) (a : Fin n) (j : Fin c) : a∈block color j ↔ color a=j := by simp [block]
theorem blocksApart (color : Fin n → Fin c) {j k : Fin c} (ne : j≠k) : Disjoint (block color j) (block color k) := by
  apply Finset.disjoint_left.mpr;intro a hj hk;exact ne (((inBlock _ _ _).mp hj).symm.trans ((inBlock _ _ _).mp hk))
theorem blockNe {color : Fin n → Fin c} (onto : Function.Surjective color) (j) : (block color j).Nonempty := by
  obtain ⟨a,h⟩ := onto j;exact ⟨a,(inBlock _ _ _).mpr h⟩
noncomputable def norm (color : Fin n → Fin c) (x : Word n) := x.filter (fun i => ¬ block color (color i) ⊆ x)
theorem normPair (color : Fin n → Fin c) (j : Fin c) {x : Word n} (l : Disjoint x (block color j)) :
    norm color (x∪block color j)=norm color x := by
  ext i; by_cases s : color i=j
  · have no : i∉x := fun hi => Finset.disjoint_left.mp l hi ((inBlock _ _ _).mpr s)
    simp [norm,s,no,high]
  · have absent : i∉block color j := by simpa only [inBlock] using s
    have eq : block color (color i) ⊆ x∪block color j ↔ block color (color i) ⊆ x := by
      constructor
      · intro h a ha;rcases Finset.mem_union.mp (h ha) with hx|hj
        · exact hx
        · exact (Finset.disjoint_left.mp (blocksApart color s) ha hj).elim
      · intro h;exact h.trans Finset.subset_union_left
    simp only [norm,Finset.mem_filter,Finset.mem_union,absent,or_false,eq]
noncomputable def zMass (color : Fin n → Fin c) (w : Word n → Nat) (z : Word n) := (Finset.univ.filter (fun x => norm color x=z)).sum w
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
def val (f : Word n → Bool) (x : Word n) : Int := (f x).toNat
def delta (color : Fin n → Fin c) (f : Word n → Bool) (j : Fin c) := val f (block color j)-val f ∅
def regular (color : Fin n → Fin c) (f : Word n → Bool) := ∀ j x, Disjoint x (block color j) →
    val f (x∪block color j)-val f x=delta color f j
theorem constantReg (color : Fin n → Fin c) (b : Bool) : regular color (fun _ => b) := by simp [regular,val,delta]
def pin (a : Fin n) (x : Word n) := decide (a∈x)
theorem twoReg (color : Fin n → Fin c) (a b : Fin n) (eqc : color a=color b) (p : Bool → Bool → Bool) :
    regular color (fun x => p (pin a x) (pin b x)) := by
  intro j x lo;by_cases u : color a=j
  · have v := eqc.symm.trans u
    have ha := (inBlock color a j).mpr u;have hb := (inBlock color b j).mpr v
    have na : a∉x := fun z => Finset.disjoint_left.mp lo z ha
    have nb : b∉x := fun z => Finset.disjoint_left.mp lo z hb
    simp [delta,val,pin,ha,hb,na,nb]
  · have v : color b≠j := fun z => u (eqc.trans z)
    have ha : a∉block color j := by simpa only [inBlock] using u
    have hb : b∉block color j := by simpa only [inBlock] using v
    simp [delta,val,pin,ha,hb]
theorem edgeColors {color : Fin n → Fin c} (E : Finset (Fin n × Fin n))
    (part : ∀Z : Word n,(∀e∈E,e.1∈Z ↔ e.2∈Z) ↔ ∀i j,color i=color j → (i∈Z ↔ j∈Z))
    {e : Fin n × Fin n} (he : e∈E) : color e.1=color e.2 := by
  let B := block color (color e.2)
  have h := (part B).mpr (by intro i j eq; simp [B,inBlock,eq])
  exact (inBlock _ _ _).mp ((h e he).mpr ((inBlock _ _ _).mpr rfl))
theorem differenceNorm {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (same : delta color f=delta color g) (x : Word n) :
    val f x-val g x=val f (norm color x)-val g (norm color x) := by
  induction x using Finset.strongInductionOn
  rename_i x ih
  by_cases found : ∃ j,block color j⊆x
  · obtain ⟨j,sub⟩ := found
    let B := block color j
    let y := x\B
    have low : Disjoint y B := loErase _ _
    have up : y∪B=x := restore sub
    have lt : y ⊂ x := by
      apply Finset.ssubset_iff_subset_ne.mpr;refine ⟨Finset.sdiff_subset,?_⟩
      intro eq; have h : Disjoint x B := eq ▸ low
      exact notBoth (blockNe onto j) h sub
    have h := ih y lt
    have normEq := normPair color j low; rw [show y∪block color j=x from up] at normEq
    have hf := rf j y low; have hg := rg j y low
    rw [show y∪block color j=x from up] at hf hg
    rw [show delta color f j=delta color g j from congrFun same j] at hf
    rw [normEq];omega
  · have unchanged : norm color x=x := by ext a;simp [norm,show ∀j,¬block color j⊆x from not_exists.mp found]
    rw [unchanged]
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
noncomputable def distance (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
theorem distanceNorm {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (same : delta color f=delta color g) (w : Word n → ℕ) : distance (zMass color w) f g=distance w f g := by
  classical
  have nz (a b : Bool) : (a.toNat : Int)-b.toNat ≠ 0 ↔ a≠b := by cases a <;> cases b <;> decide
  have agree (x : Word n) : f (norm color x)≠g (norm color x) ↔ f x≠g x := by
    rw [←nz,←nz]; exact (not_congr (congrArg (·=0) (differenceNorm onto rf rg same x)).to_iff).symm
  unfold distance zMass
  rw [Finset.sum_fiberwise_eq_sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x;simp [agree]
theorem distanceFlip {color : Fin n → Fin c} (onto : Function.Surjective color)
    {f g : Word n → Bool} (rf : regular color f) (rg : regular color g)
    (j : Fin c) (diff : delta color f j≠delta color g j) (w : Word n → ℕ) :
    overlap (block color j) w ≤ distance w f g := by
  classical
  let B := block color j
  let a (x : Word n) := if Disjoint x B then min (w x) (w (x∪B)) else 0
  let b (x : Word n) := if f x≠g x then w x else 0
  have c : Finset.univ.sum a ≤ Finset.univ.sum b := by
    apply pairCompare Finset.univ B (blockNe onto _) (by simp)
    · intro x _ l
      have hit : f x≠g x ∨ f (x∪B)≠g (x∪B) := by
        by_contra! h
        have v := rf j x l; have z := rg j x l
        change val f (x∪B)-val f x=_ at v
        change val g (x∪B)-val g x=_ at z
        unfold val at v z; rw [h.1,h.2] at v; exact diff (v.symm.trans z)
      have nl : ¬Disjoint (x∪B) B := fun k => notBoth (blockNe onto j) k (high _ _)
      simp only [a,l,nl,ite_true,ite_false,Nat.add_zero,b]
      rcases hit with hit|hit <;> simp [hit]
    · intro x _ l _;simp [a,l]
  simpa only [a,b,←Finset.sum_filter,overlap,lowSet,distance,B] using c
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
theorem asInj : Function.Injective (@asWord n) := by
  intro f g eq;funext s
  let x := Finset.univ.filter (fun i => s i=true)
  have read : (fun i => decide (i∈x))=s := by funext i;cases h : s i <;> simp [x,h]
  have h := congrFun eq x
  unfold asWord at h
  convert h using 1 <;> rw [←read]
theorem fromPins {color : Fin n → Fin c} (a b : Fin n) (eq : color a=color b) (p : Bool → Bool → Bool) :
    regular color (asWord (fun x => p (x a) (x b))) := by
  have e : asWord (fun x => p (x a) (x b)) = (fun x => p (pin a x) (pin b x)) := by
    funext x;unfold asWord pin;congr 1
  rw [e];exact twoReg color a b eq p
theorem targetReg {color : Fin n → Fin c} (E : Finset (Edge n)) (part : GraphPriceCalibration.classes E color)
    (f : F n) (hf : f∈target E) : regular color (asWord f) := by
  simp only [target,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with ((⟨i,rfl⟩|⟨e,he,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
  · exact fromPins i i rfl (fun a _ => !a)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => !a && !b)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => a && !b)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => !a && b)
theorem rawReg {color : Fin n → Fin c} (E : Finset (Edge n)) (part : GraphPriceCalibration.classes E color)
    (f : F n) (hf : f∈raw E) : regular color (asWord f) := by
  simp only [raw,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and] at hf
  rcases hf with (((rfl|rfl)|⟨i,rfl⟩)|⟨e,he,rfl⟩)|⟨e,he,rfl⟩
  · exact constantReg color false
  · exact constantReg color true
  · exact fromPins i i rfl (fun a _ => a)
  · exact fromPins e.1 e.2 (edgeColors E part he) (fun a b => a==b)
  · exact fromPins e.1 e.2 (edgeColors E part he) xor
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
def valid (E : Finset (Edge n)) (color : Fin n → Fin c) (D : Nat) (w : Word n → Nat) :=
  ∀ lost : Word n → Nat, (∑x,lost x)<D → keeps (Finset.univ.filter (fun x => lost x<w x)) E color
noncomputable def fullGap (w : Word n → Nat) (f g : Word n → Bool) :=
  (Finset.univ.filter (fun x => f x≠g x)).sum w
theorem fullCriterion (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀e∈E,e.1<e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (w : Word n → Nat) (D : Nat) :
    valid E color D w ↔ (∀ j,D≤overlap (block color j) w) ∧
    (∀ f∈target E,∀g∈target E,f≠g → D≤fullGap w (asWord f) (asWord g)) ∧
    ∀ f∈target E,∀g∈raw E,D≤fullGap w (asWord f) (asWord g) := by
  classical
  cases D with
  | zero => simp [valid]
  | succ d =>
    let A := Finset.univ.filter (fun x => 0<w x)
    have mem (x) : x∈A ↔ 0<w x := by simp [A]
    let gap (f g : F n) := (A.filter (fun x => asWord f x≠asWord g x)).sum w
    have h := GraphSampleDistance.criterion n c E color onto sorted part A w d (fun x hx => (mem x).mp hx)
    change (∀ lost : Word n → Nat, A.sum lost≤d → keeps (A.filter (fun x => lost x<w x)) E color) ↔
      (∀ j,d<(A.filter (fun x => Disjoint x (block color j) ∧ x∪block color j∈A)).sum
        (fun x => min (w x) (w (x∪block color j)))) ∧
      (∀f∈target E,∀g∈target E,f≠g → d<gap f g) ∧ ∀f∈target E,∀g∈raw E,d<gap f g at h
    have geq (f g) : gap f g=fullGap w (asWord f) (asWord g) := by
      simp only [gap,fullGap,A,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · simp [hx]
      · have z : w x=0 := by omega
        simp [z]
    have oeq (j) : (A.filter (fun x => Disjoint x (block color j) ∧ x∪block color j∈A)).sum
        (fun x => min (w x) (w (x∪block color j))) = overlap (block color j) w := by
      simp only [mem,A,overlap,lowSet,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro x _
      by_cases hx : 0<w x
      · by_cases hy : 0<w (x∪block color j)
        · simp [hx,hy]
        · have z : w (x∪block color j)=0 := by omega
          simp [hx,z]
      · have z : w x=0 := by omega
        simp [z]
    simp only [oeq,geq] at h
    apply Iff.trans _ h
    constructor
    · intro good lost cost
      let cut (x : Word n) := if x∈A then lost x else 0
      have bill : (∑x,cut x)=A.sum lost := by
        simp only [cut,←Finset.sum_filter]
        congr 1;ext x;simp
      have same : Finset.univ.filter (fun x => cut x<w x) = A.filter (fun x => lost x<w x) := by
        ext x;by_cases hx : x∈A
        · simp [cut,hx]
        · have z : w x=0 := by have := (mem x).not.mp hx;omega
          simp [cut,hx,z]
      rw [←same];exact good cut (by omega)
    · intro good lost cost
      have bill : A.sum lost≤∑x,lost x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have same : A.filter (fun x => lost x<w x)=Finset.univ.filter (fun x => lost x<w x) := by
        ext x;simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem];omega
      rw [←same];exact good lost (by omega)
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
open scoped Classical
open GraphInversionSeeds GraphSampleDistance
noncomputable def inputs (E : Finset (Edge n)) := (raw E).image asWord
def compare (E : Finset (Edge n)) (color : Fin n → Fin c) (f g : Word n → Bool) :=
  f∈req E ∧ (g∈inputs E ∨ (g∈req E ∧ f≠g)) ∧ delta color f=delta color g
theorem exactCriterion (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀e∈E,e.1<e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (w : Word n → Nat) (D : Nat) : valid E color D w ↔
    (∀j,D≤overlap (block color j) w) ∧ ∀f g,compare E color f g → D≤distance (zMass color w) f g := by
  classical
  rw [fullCriterion E color sorted onto part]
  constructor
  · rintro ⟨axes,tt,tr⟩;refine ⟨axes,?_⟩
    rintro _ g ⟨ft,hg,same⟩
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ft
    rcases hg with hr|⟨ht,ne⟩
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hr
      rw [distanceNorm onto (targetReg E part f hf) (rawReg E part g hg) same];exact tr f hf g hg
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp ht
      rw [distanceNorm onto (targetReg E part f hf) (targetReg E part g hg) same]
      exact tt f hf g hg (fun eq => ne (congrArg asWord eq))
  · rintro ⟨axes,all⟩
    have bound (f g : Word n → Bool) (ft : f∈req E) (gg : g∈inputs E ∨ (g∈req E ∧ f≠g))
        (rf : regular color f) (rg : regular color g) : D≤distance w f g := by
      by_cases same : delta color f=delta color g
      · rw [←distanceNorm onto rf rg same]; exact all f g ⟨ft,gg,same⟩
      · obtain ⟨j,ne⟩ : ∃j,delta color f j≠delta color g j := by
          by_contra! h;exact same (funext h)
        exact (axes j).trans (distanceFlip onto rf rg j ne w)
    refine ⟨axes,?_,?_⟩
    · intro f hf g hg ne;apply bound _ _ (Finset.mem_image_of_mem _ hf)
        (Or.inr ⟨Finset.mem_image_of_mem _ hg,fun eq => ne (asInj eq)⟩)
        (targetReg E part f hf) (targetReg E part g hg)
    · intro f hf g hg;apply bound _ _ (Finset.mem_image_of_mem _ hf)
        (Or.inl (Finset.mem_image_of_mem _ hg)) (targetReg E part f hf) (rawReg E part g hg)
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance

namespace PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
noncomputable def chooseF {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem normFilter {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) : @Finset.filter α P d A=chooseF P A := by
  ext j; simp only [chooseF,Finset.mem_filter]
def allRows (n : ℕ) : Finset (Word n) := Finset.univ
theorem anyUniverse (n : ℕ) (h : Fintype (Word n)) : @Finset.univ (Word n) h=allRows n := by
  ext x;simp [allRows]
def merged (x y : Word n) := x∪y
theorem anyUnion (d : DecidableEq (Fin n)) (x y : Word n) :
    (letI : DecidableEq (Fin n) := d; x∪y)=merged x y := by
  ext i;simp only [merged,Finset.mem_union]
end PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
namespace PEqualNP.Outside.L_meta_59367_aux
open PEqualNP PEqualNP.Outside.L_meta_59367_aux.CanonicalDistance
theorem canonicalCriterion : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  ∀ (w : W → Nat) (D : Nat), valid D w ↔
    (∀ j, D ≤ overlap w j) ∧ ∀ f g, comparable f g → D ≤ dist (canonMass w) f g := by
  classical
  intro n c E color edges onto part
  intro W' bit' neg' same' raw' need' keeps' valid' comp' norm' delta' mass' comparable' dist' low' overlap'
  have bitEq (i : Fin n) (x : W') : bit' i x=GraphSeedSamples.bit i x := by
    dsimp only [bit',GraphSeedSamples.bit]; congr 1
  have negEq (i : Fin n) : neg' i=GraphSeedSamples.inv i := by
    funext x; by_cases h : i∈x <;> simp [neg',bit',GraphSeedSamples.inv,h]
  have sameEq (e : Fin n × Fin n) : same' e=GraphSeedSamples.same e := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [same',bit',GraphSeedSamples.same,h,k]
  have valEq (i : Fin n) (x : W') (dec : Decidable (i∈x)) : @decide _ dec=bit' i x := by
    dsimp only [bit']; congr 1
  have valN (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.neg i)=(fun x => !bit' i x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.neg]
    simp only [valEq]
  have valZ (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zz e)=(fun x => !bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.zz]
    simp only [valEq]
  have valO (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.oz e)=(fun x => bit' e.1 x && !bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.oz]
    simp only [valEq]
  have valT (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.zo e)=(fun x => !bit' e.1 x && bit' e.2 x) := by
    funext x
    dsimp only [GraphSampleDistance.asWord,GraphInversionSeeds.zo]
    simp only [valEq]
  have reqEq : GraphSampleDistance.req E=need' := by
    ext f
    simp only [GraphSampleDistance.req,GraphInversionSeeds.target,Finset.image_union,
      Finset.image_image,Function.comp_def,Finset.mem_union,Finset.mem_image,
      Finset.mem_univ,true_and,need',neg',valN,valZ,valO,valT]
  have keepEq (A : Finset W') : keeps' A ↔ GraphSampleDistance.keeps A E color := by
    unfold keeps' GraphSampleDistance.keeps
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    dsimp only
    generalize hl : Finset.toList _ = actual
    have eq : actual=GraphSampleDistance.wire E S := by
      rw [←hl]
      congr 1
      ext f
      simp only [raw',GraphSeedSamples.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_image,Finset.mem_univ,true_and,funext (fun i => funext (bitEq i)),funext negEq,
        funext sameEq,GraphSeedSamples.cross]
      rfl
    rw [eq]
    simp only [GraphSampleDistance.fitsAt,reqEq,GraphSeedSamples.cover]
    rfl
  have valP (i : Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.pos i)=bit' i := by
    funext x; exact valEq i x _
  have valE (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.eqBit e)=same' e := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [GraphSampleDistance.asWord,GraphInversionSeeds.eqBit,same',bit',h,k]
  have valX (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e)=(fun x => !(same' e x)) := by
    funext x; by_cases h : e.1∈x <;> by_cases k : e.2∈x <;> simp [GraphSampleDistance.asWord,GraphInversionSeeds.xorBit,same',bit',h,k]
  have rawEq : inputs E=raw' := by
    ext f
    simp only [inputs,GraphInversionSeeds.raw,Finset.image_union,Finset.image_image,Function.comp_def,
      Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,raw',Finset.image_insert,Finset.image_singleton,
      Finset.mem_insert,Finset.mem_singleton,valP,valE,valX]
    rfl
  have compEq (j) : comp' j=block color j := by ext i;simp only [comp',block,Finset.mem_filter]
  have normEq (x) : norm' x=norm color x := by ext i;simp only [norm',CanonicalDistance.norm,compEq,Finset.mem_filter]
  have massEq (w) : mass' w=zMass color w := by funext z;simp only [mass',zMass,normEq,normFilter,W',Word,Row,anyUniverse]
  have deltaEq (f) : delta' f=delta color f := by funext j;simp only [delta',delta,val,compEq]
  have cmpEq (f g) : comparable' f g ↔ compare E color f g := by
    simp only [comparable',CanonicalDistance.compare,reqEq,rawEq,deltaEq]
  have lowEq (j) : low' j=lowSet (block color j) := by
    ext x;simp only [low',lowSet,compEq,Finset.mem_filter]
  have overlapEq (w) (j) : overlap' w j=overlap (block color j) w := by
    simp only [overlap',overlap,lowEq,compEq,W',Word,Row,anyUnion]
  have distEq (w f g) : dist' w f g=distance w f g := by simp only [dist',distance,normFilter,W',Word,Row,anyUniverse]
  have validEq (D w) : valid' D w ↔ valid E color D w := by
    simp only [valid',valid,keepEq,normFilter,W',Word,Row,anyUniverse]
  intro w D
  simpa only [validEq,overlapEq,cmpEq,distEq,massEq] using exactCriterion E color edges onto part w D
end PEqualNP.Outside.L_meta_59367_aux


namespace PEqualNP.Outside.L_meta_59367_aux.SmallResidue
open Finset

def flip {k : ℕ} (i : Fin k) (x : Fin (2^k)) : Fin (2^k) :=
  ⟨x.val ^^^ (2^i.val), Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩
def mass {k : ℕ} (w : Fin (2^k) → ℕ) := ∑ x, w x
def edgeGap {k : ℕ} (w : Fin (2^k) → ℕ) (i : Fin k) :=
  ∑ x : Fin (2^k), if x.val.testBit i.val then 0 else Nat.dist (w x) (w (flip i x))
def gap {k : ℕ} (w : Fin (2^k) → ℕ) := ∑ i, edgeGap w i

def profile (k m : ℕ) : ℕ :=
  if k = 2 then #[0,2,2,2][m % 4]!
  else #[0,3,4,5,4,5,4,3][m % 8]!

private theorem sub2 : ∀ a b : Fin 4, profile 2 (a.val+b.val) ≤ profile 2 a.val + profile 2 b.val := by decide +kernel
private theorem sub3 : ∀ a b : Fin 8, profile 3 (a.val+b.val) ≤ profile 3 a.val + profile 3 b.val := by decide +kernel
theorem profile_sub {k : ℕ} (hk : k=2 ∨ k=3) (a b : ℕ) :
    profile k (a+b) ≤ profile k a + profile k b := by
  rcases hk with rfl | rfl
  · have h := sub2 ⟨a % 4,by omega⟩ ⟨b % 4,by omega⟩
    simp only [profile,if_pos rfl,Nat.mod_mod] at h ⊢
    rwa [Nat.add_mod a b 4]
  · have h := sub3 ⟨a % 8,by omega⟩ ⟨b % 8,by omega⟩
    simp only [profile,if_neg (by decide : (3:ℕ) ≠ 2),Nat.mod_mod] at h ⊢
    rwa [Nat.add_mod a b 8]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem one2 : ∀ f : Fin 4 → Bool,
    profile 2 (mass (k:=2) (fun x => (f x).toNat)) ≤ gap (k:=2) (fun x => (f x).toNat) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem one3 : ∀ f : Fin 8 → Bool,
    profile 3 (mass (k:=3) (fun x => (f x).toNat)) ≤ gap (k:=3) (fun x => (f x).toNat) := by decide +kernel

def layer (v : ℕ) := (decide (0 < v)).toNat
theorem layer_add (v : ℕ) : v = (v-1) + layer v := by cases v <;> simp [layer]
theorem dist_peel (u v : ℕ) : Nat.dist u v = Nat.dist (u-1) (v-1) + Nat.dist (layer u) (layer v) := by
  cases u <;> cases v <;> simp [layer,Nat.dist] <;> omega

theorem peel {k : ℕ} (w : Fin (2^k) → ℕ) :
    gap w = gap (fun x => w x-1) + gap (fun x => layer (w x)) := by
  unfold gap edgeGap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  split <;> simp [*,dist_peel (w x) (w (flip i x))]

/-- Peeling unit layers adds their edge boundaries. The residue profile is subadditive. -/
theorem weighted {k : ℕ} (hk : k=2 ∨ k=3) (w : Fin (2^k) → ℕ) : profile k (mass w) ≤ gap w := by
  by_cases pos : ∃ x, 0 < w x
  · obtain ⟨x,hx⟩ := pos
    let v := fun x => w x-1
    let l := fun x => layer (w x)
    have hm : mass w = mass v + mass l := by
      unfold mass
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => layer_add _)
    have hl : 0 < mass l := by
      have h := Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (2^k)))) => Nat.zero_le (l i)) (Finset.mem_univ x)
      have h1 : l x = 1 := by simp [l,layer,hx]
      unfold mass
      omega
    have hv : mass v < mass w := by omega
    have ih := weighted hk v
    have h1 : profile k (mass l) ≤ gap l := by
      rcases hk with rfl | rfl
      · exact one2 (fun i => decide (0 < w i))
      · exact one3 (fun i => decide (0 < w i))
    rw [hm,peel]
    exact (profile_sub hk _ _).trans (Nat.add_le_add ih h1)
  · have zero : w = fun _ => 0 := funext (fun x => by by_contra! h; exact pos ⟨x,by omega⟩)
    subst w
    rcases hk with rfl | rfl <;> simp [mass,gap,edgeGap,profile]
termination_by mass w

theorem family {α : Type*} {k : ℕ} (hk : k=2 ∨ k=3) (I : Finset α) (w : α → Fin (2^k) → ℕ) :
    profile k (∑ t ∈ I, mass (w t)) ≤ ∑ t ∈ I, gap (w t) := by
  classical
  induction I using Finset.induction_on with
  | empty => rcases hk with rfl | rfl <;> simp only [Finset.sum_empty] <;> decide
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (profile_sub hk _ _).trans (Nat.add_le_add (weighted hk _) ih)

end PEqualNP.Outside.L_meta_59367_aux.SmallResidue

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaPrices
open Finset
variable {J E Z : Type*} [DecidableEq J] [DecidableEq E]

def capacity (I : Finset Z) (axes : Z → Finset J) (budget : Z → ℕ) (T : Finset J) :=
  ∑ z ∈ I, min (budget z) (axes z ∩ T).card

theorem capacity_mono (I : Finset Z) (axes : Z → Finset J) (b : Z → ℕ) :
    Monotone (capacity I axes b) := by
  intro S T h
  exact Finset.sum_le_sum fun z _ => min_le_min_left _ (card_le_card (inter_subset_inter_left h))

theorem capacity_submod (I : Finset Z) (axes : Z → Finset J) (b : Z → ℕ) (S T : Finset J) :
    capacity I axes b (S∪T) + capacity I axes b (S∩T) ≤ capacity I axes b S + capacity I axes b T := by
  unfold capacity
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  let X := axes z ∩ S
  let Y := axes z ∩ T
  have hu : axes z ∩ (S∪T) = X ∪ Y := by ext; simp [X,Y]; tauto
  have hi : axes z ∩ (S∩T) = X ∩ Y := by ext; simp [X,Y]; tauto
  rw [hu,hi]
  change min _ _ + min _ _ ≤ min _ X.card + min _ Y.card
  have h := card_union_add_card_inter X Y
  have l := card_le_card (inter_subset_left (s₁:=X) (s₂:=Y))
  have r := card_le_card (inter_subset_right (s₁:=X) (s₂:=Y))
  omega

def chosen (col : E → J) (A : Finset E) (T : Finset J) := A.filter (fun e => col e ∈ T)
def feasible (col : E → J) (C : Finset J → ℕ) (A : Finset E) := ∀ T, (chosen col A T).card ≤ C T
def maximal (col : E → J) (C : Finset J → ℕ) (A S : Finset E) :=
  A ⊆ S ∧ feasible col C A ∧ ∀ e ∈ S, e ∉ A → ¬feasible col C (insert e A)

theorem hereditary {col : E → J} {C : Finset J → ℕ} {A B : Finset E} (h : A ⊆ B)
    (hb : feasible col C B) : feasible col C A :=
  fun T => (card_le_card (filter_subset_filter _ h)).trans (hb T)

theorem extend {col : E → J} {C : Finset J → ℕ} {A S : Finset E} (ha : feasible col C A)
    (hs : A ⊆ S) : ∃ B, A ⊆ B ∧ maximal col C B S := by
  classical
  let pool := S.powerset.filter (fun B => A ⊆ B ∧ feasible col C B)
  have hm (B) : B ∈ pool ↔ B ⊆ S ∧ A ⊆ B ∧ feasible col C B := by simp [pool]
  obtain ⟨B,hB,maxB⟩ := pool.exists_max_image Finset.card ⟨A,(hm A).2 ⟨hs,Subset.rfl,ha⟩⟩
  obtain ⟨bs,ab,fb⟩ := (hm B).1 hB
  refine ⟨B,ab,bs,fb,?_⟩
  intro e es eb fbe
  have hle := maxB (insert e B) ((hm _).2 ⟨Finset.insert_subset es bs,ab.trans (subset_insert _ _),fbe⟩)
  simp [eb] at hle

theorem tight_union {col : E → J} {C : Finset J → ℕ} {A : Finset E} (ok : feasible col C A)
    (subm : ∀ S T, C (S∪T)+C (S∩T) ≤ C S + C T) {S T : Finset J}
    (s : (chosen col A S).card = C S) (t : (chosen col A T).card = C T) :
    (chosen col A (S∪T)).card = C (S∪T) := by
  have hu : chosen col A (S∪T) = chosen col A S ∪ chosen col A T := by ext; simp [chosen]; tauto
  have hi : chosen col A (S∩T) = chosen col A S ∩ chosen col A T := by ext; simp [chosen]; tauto
  have h := card_union_add_card_inter (chosen col A S) (chosen col A T)
  rw [← hu,← hi,s,t] at h
  have := ok (S∪T)
  have := ok (S∩T)
  have := subm S T
  omega

theorem deficit_le {col : E → J} {C : Finset J → ℕ} {A S : Finset E} (ok : feasible col C A)
    (hs : A ⊆ S) (T : Finset J) : (chosen col S T).card - C T ≤ S.card-A.card := by
  have part : chosen col S T ⊆ chosen col A T ∪ (S\A) := by
    intro e he
    obtain ⟨es,et⟩ := mem_filter.mp he
    by_cases ea : e ∈ A <;> simp [chosen,ea,es,et]
  have h := (card_le_card part).trans (card_union_le ..)
  rw [card_sdiff_of_subset hs] at h
  have := ok T
  omega

/-- The union of tight sets contains every rejected demand copy. -/
theorem rank_formula {col : E → J} {C : Finset J → ℕ}
    (cz : C ∅ = 0) (mono : Monotone C) (subm : ∀ S T, C (S∪T)+C (S∩T) ≤ C S + C T)
    {A S : Finset E} {H : Finset J} (supp : ∀ e ∈ S, col e ∈ H) (mx : maximal col C A S) :
    H.powerset.sup (fun T => (chosen col S T).card - C T) = S.card-A.card := by
  classical
  obtain ⟨hs,ok,block⟩ := mx
  apply Nat.le_antisymm (Finset.sup_le (fun T _ => deficit_le ok hs T))
  let pool := H.powerset.filter (fun T => (chosen col A T).card = C T)
  have hm (T) : T ∈ pool ↔ T ⊆ H ∧ (chosen col A T).card = C T := by simp [pool]
  have he : ∅ ∈ pool := (hm _).2 ⟨empty_subset _,by simp [chosen,cz]⟩
  obtain ⟨T,hT,maxT⟩ := pool.exists_max_image Finset.card ⟨_,he⟩
  obtain ⟨th,tight⟩ := (hm T).1 hT
  have missed : ∀ e ∈ S, e ∉ A → col e ∈ T := by
    intro e es ea
    have hn := block e es ea
    unfold feasible at hn
    push_neg at hn
    obtain ⟨U,hu⟩ := hn
    by_cases eu : col e ∈ U
    · have eqU : chosen col (insert e A) U = insert e (chosen col A U) := by ext; simp [chosen,eu]; aesop
      rw [eqU,card_insert_of_notMem (by simp [chosen,ea])] at hu
      have cut : chosen col A (U∩H) = chosen col A U := by
        ext a
        simp only [chosen,mem_filter,mem_inter]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,supp a (hs h.1)⟩⟩
      have cap := mono (inter_subset_left (s₁:=U) (s₂:=H))
      have okU := ok U
      have okV := ok (U∩H)
      have v : (chosen col A (U∩H)).card = C (U∩H) := by rw [cut] at okV ⊢; omega
      have hv := (hm _).2 ⟨union_subset th inter_subset_right,tight_union ok subm tight v⟩
      have eqT := Finset.eq_of_subset_of_card_le (subset_union_left (s₂:=U∩H) (s₁:=T)) (maxT _ hv)
      rw [eqT]
      exact mem_union_right _ (mem_inter.mpr ⟨eu,supp _ es⟩)
    · have eqU : chosen col (insert e A) U = chosen col A U := by ext; simp [chosen]; aesop
      rw [eqU] at hu
      exact False.elim ((Nat.not_lt_of_ge (ok U)) hu)
  have part : chosen col S T = chosen col A T ∪ (S\A) := by
    ext e
    simp only [chosen,mem_filter,mem_union,mem_sdiff]
    constructor
    · intro h
      by_cases ea : e ∈ A <;> tauto
    · rintro (h|h)
      · exact ⟨hs h.1,h.2⟩
      · exact ⟨h.1,missed _ h.1 h.2⟩
  have disj : Disjoint (chosen col A T) (S\A) :=
    Finset.disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 (mem_filter.mp hx).1)
  have h := Finset.le_sup (f:= fun U => (chosen col S U).card-C U) (Finset.mem_powerset.mpr th)
  rw [part,card_union_of_disjoint disj,tight,card_sdiff_of_subset hs] at h
  omega

theorem nested {col : E → J} {C : Finset J → ℕ} (S : ℕ → Finset E) (chain : Monotone S) (n : ℕ) :
    ∃ A, maximal col C A (S n) ∧ ∀ i ≤ n, maximal col C (A ∩ S i) (S i) := by
  classical
  induction n with
  | zero =>
    have he : feasible col C ∅ := fun T => by simp [chosen]
    obtain ⟨A,_,mx⟩ := extend he (Finset.empty_subset (S 0))
    refine ⟨A,mx,?_⟩
    intro i h
    obtain rfl : i=0 := by omega
    rwa [inter_eq_left.mpr mx.1]
  | succ n ih =>
    obtain ⟨A,mx,tiers⟩ := ih
    obtain ⟨B,ab,bx⟩ := extend mx.2.1 (mx.1.trans (chain (Nat.le_succ n)))
    refine ⟨B,bx,?_⟩
    intro i hi
    by_cases h : i ≤ n
    · have ax := tiers i h
      have eq : B ∩ S i = A ∩ S i := by
        apply Finset.Subset.antisymm
        · intro e he
          obtain ⟨eb,es⟩ := mem_inter.mp he
          by_contra ea
          have bad := ax.2.2 e es ea
          exact bad (hereditary (Finset.insert_subset eb (inter_subset_left.trans ab)) bx.2.1)
        · exact inter_subset_inter_right ab
      rwa [eq]
    · have eq : i=n+1 := by omega
      subst i
      rwa [inter_eq_left.mpr bx.1]

end PEqualNP.Outside.L_meta_59367_aux.QuotaPrices

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaPrices
open Finset
variable {J E Z : Type*} [DecidableEq J] [Fintype J] [DecidableEq E] [DecidableEq Z]

theorem change_one (I : Finset Z) {z : Z} (hz : z ∈ I) (f g : Z → ℕ) (h : ∀ y ∈ I, y ≠ z → f y = g y) :
    (∑ y ∈ I, f y) + g z = (∑ y ∈ I, g y) + f z := by
  have e : ∑ y ∈ I.erase z, f y = ∑ y ∈ I.erase z, g y := by
    apply sum_congr rfl
    intro y hy
    exact h y (mem_erase.mp hy).2 (mem_erase.mp hy).1
  have a := I.sum_erase_add f hz
  have b := I.sum_erase_add g hz
  omega

/-- Outside the largest tight set avoiding a demand axis, at least one fiber has a free place for it. -/
theorem allocate (I : Finset Z) (axes : Z → Finset J) (budget : Z → ℕ) (col : E → J) (A : Finset E)
    (ok : feasible col (capacity I axes budget) A) :
    ∃ pick : Z → Finset J, (∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ budget z) ∧
      ∀ j, (I.filter (fun z => j ∈ pick z)).card = (chosen col A {j}).card := by
  classical
  by_cases ne : A.Nonempty
  · obtain ⟨e,he⟩ := ne
    let j := col e
    let C := capacity I axes budget
    let H := (univ : Finset J).erase j
    let pool := H.powerset.filter (fun T => (chosen col A T).card = C T)
    have hm (T) : T ∈ pool ↔ T ⊆ H ∧ (chosen col A T).card = C T := by simp [pool]
    have empty : ∅ ∈ pool := (hm _).2 ⟨empty_subset _,by simp [chosen,C,capacity]⟩
    obtain ⟨T,hT,maxT⟩ := pool.exists_max_image Finset.card ⟨_,empty⟩
    obtain ⟨th,tight⟩ := (hm T).1 hT
    have jt : j ∉ T := fun hj => (mem_erase.mp (th hj)).1 rfl
    have subsetT (U : Finset J) (ju : j ∉ U) (tu : (chosen col A U).card = C U) : U ⊆ T := by
      have uh : U ⊆ H := fun x hx => mem_erase.mpr ⟨fun h => ju (h ▸ hx),mem_univ _⟩
      have hp := (hm _).2 ⟨union_subset th uh,tight_union ok (capacity_submod I axes budget) tight tu⟩
      have eq := eq_of_subset_of_card_le (subset_union_left (s₂:=U) (s₁:=T)) (maxT _ hp)
      exact eq.symm ▸ (subset_union_right (s₁:=T) (s₂:=U))
    have incl : insert e (chosen col A T) ⊆ chosen col A (insert j T) := by
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact mem_filter.mpr ⟨he,mem_insert_self ..⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hu).1,mem_insert_of_mem (mem_filter.mp hu).2⟩
    have en : e ∉ chosen col A T := fun h => jt (mem_filter.mp h).2
    have gain : C T < C (insert j T) := by
      have h := (card_le_card incl).trans (ok _)
      change (insert e (chosen col A T)).card ≤ C (insert j T) at h
      rw [card_insert_of_notMem en,tight] at h
      omega
    have source : ∃ z ∈ I, j ∈ axes z ∧ (axes z ∩ T).card < budget z := by
      by_contra! h
      apply (Nat.not_le_of_gt gain)
      apply Finset.sum_le_sum
      intro z hz
      by_cases ja : j ∈ axes z
      · exact (min_le_left ..).trans (le_min (by rfl) (h z hz ja))
      · have eq : axes z ∩ insert j T = axes z ∩ T := by ext; simp; aesop
        rw [eq]
    obtain ⟨z,hz,jz,space⟩ := source
    let axes' := Function.update axes z ((axes z).erase j)
    let b' := Function.update budget z (budget z-1)
    let C' := capacity I axes' b'
    have diff (U : Finset J) : C' U + min (budget z) (axes z ∩ U).card =
        C U + min (budget z-1) ((axes z).erase j ∩ U).card := by
      have h := change_one I hz (fun y => min (b' y) (axes' y ∩ U).card) (fun y => min (budget y) (axes y ∩ U).card)
        (fun y _ hy => by simp [axes',b',Function.update_of_ne hy])
      simpa only [C,C',capacity,axes',b',Function.update_self] using h
    have ok' : feasible col C' (A.erase e) := by
      intro U
      have old := ok U
      change (chosen col A U).card ≤ C U at old
      have step := diff U
      have eq : (axes z).erase j ∩ U = (axes z ∩ U).erase j := by ext; simp
      rw [eq] at step
      by_cases ju : j ∈ U
      · have mem : j ∈ axes z ∩ U := mem_inter.mpr ⟨jz,ju⟩
        rw [card_erase_of_mem mem] at step
        have eqA : chosen col (A.erase e) U = (chosen col A U).erase e := by ext; simp [chosen]; tauto
        rw [eqA,card_erase_of_mem (show e ∈ chosen col A U from mem_filter.mpr ⟨he,ju⟩)]
        omega
      · have nm : j ∉ axes z ∩ U := fun h => ju (mem_inter.mp h).2
        rw [erase_eq_of_notMem nm] at step
        have eqA : chosen col (A.erase e) U = chosen col A U := by
          ext x
          simp only [chosen,mem_filter,mem_erase]
          constructor
          · rintro ⟨⟨_,h⟩,g⟩; exact ⟨h,g⟩
          · rintro ⟨h,g⟩; exact ⟨⟨fun hx => ju (by simpa only [j,hx] using g),h⟩,g⟩
        rw [eqA]
        by_cases tu : (chosen col A U).card=C U
        · have ct := card_le_card (inter_subset_inter_left (s:=axes z) (subsetT U ju tu))
          omega
        · omega
    have dec : (A.erase e).card < A.card := card_erase_lt_of_mem he
    obtain ⟨pick,hp,hd⟩ := allocate I axes' b' col (A.erase e) ok'
    have pz := hp z hz
    simp only [axes',b',Function.update_self] at pz
    have jp : j ∉ pick z := fun h => (mem_erase.mp (pz.1 h)).1 rfl
    let v := Function.update pick z (insert j (pick z))
    refine ⟨v,?_,?_⟩
    · intro y hy
      by_cases yz : y=z
      · subst y
        simp only [v,Function.update_self,card_insert_of_notMem jp]
        exact ⟨insert_subset jz (pz.1.trans (erase_subset ..)),by omega⟩
      · simpa [v,axes',b',Function.update_of_ne yz] using hp y hy
    · intro i
      by_cases ij : i=j
      · subst i
        have eq : I.filter (fun y => j ∈ v y) = insert z (I.filter (fun y => j ∈ pick y)) := by
          ext y
          by_cases yz : y=z <;> simp [v,yz,hz,Function.update_of_ne]
        have eqA : chosen col (A.erase e) {j} = (chosen col A {j}).erase e := by ext; simp [chosen]; tauto
        have h := hd j
        rw [eqA,card_erase_of_mem (show e ∈ chosen col A {j} from mem_filter.mpr ⟨he,mem_singleton_self _⟩)] at h
        rw [eq,card_insert_of_notMem (by simp [jp])]
        have pos := card_pos.mpr (show (chosen col A {j}).Nonempty from ⟨e,mem_filter.mpr ⟨he,mem_singleton_self _⟩⟩)
        omega
      · have eq : I.filter (fun y => i ∈ v y) = I.filter (fun y => i ∈ pick y) := by
          ext y
          by_cases yz : y=z <;> simp [v,yz,ij,Function.update_of_ne]
        have eqA : chosen col (A.erase e) {i} = chosen col A {i} := by
          ext x
          simp [chosen]
          aesop
        rw [eq,hd,eqA]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    subst A
    exact ⟨fun _ => ∅,by simp,by simp [chosen]⟩
termination_by A.card

end PEqualNP.Outside.L_meta_59367_aux.QuotaPrices

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaPrices
open Finset
variable {J Z : Type*} [Fintype J] [DecidableEq J] [DecidableEq Z]

def copies (d : J → ℕ) (T : Finset J) : Finset (Σ _ : J, ℕ) := T.sigma (fun j => range (d j))
def tier (p : J → ℕ) (h : ℕ) : Finset J := univ.filter (h < p ·)
def shortfall (d : J → ℕ) (C : Finset J → ℕ) (T : Finset J) := T.powerset.sup (fun U => U.sum d - C U)
def awards (I : Finset Z) (pick : Z → Finset J) (j : J) := (I.filter (fun z => j ∈ pick z)).card

theorem copies_card (d : J → ℕ) (T : Finset J) : (copies d T).card = T.sum d := by simp [copies]
theorem copies_mono (d : J → ℕ) : Monotone (copies d) := by
  intro S T h e he
  exact mem_sigma.mpr ⟨h (mem_sigma.mp he).1,(mem_sigma.mp he).2⟩
theorem chosen_copies (d : J → ℕ) {H T : Finset J} (th : T ⊆ H) :
    chosen Sigma.fst (copies d H) T = copies d T := by
  ext e
  simp only [chosen,copies,mem_filter,mem_sigma]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨th h.1,h.2⟩,h.1⟩⟩

theorem layer_bill (p v : J → ℕ) :
    ∑ j, p j * v j = ∑ h ∈ range (univ.sup p), (tier p h).sum v := by
  classical
  let N := univ.sup p
  have pe (j : J) : p j ≤ N := Finset.le_sup (mem_univ j)
  have eq (j : J) : (range N).filter (fun h => h < p j) = range (p j) := by
    ext h
    have hp := pe j
    simp only [mem_filter,mem_range]
    omega
  calc
    _ = ∑ j, ∑ h ∈ range N, if h < p j then v j else 0 := by
      apply sum_congr rfl; intro j hj
      rw [← sum_filter,eq]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp [tier,sum_filter,N]

theorem awards_bound (I : Finset Z) (axes : Z → Finset J) (b : Z → ℕ) (pick : Z → Finset J)
    (ok : ∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ b z) (T : Finset J) :
    T.sum (awards I pick) ≤ capacity I axes b T := by
  calc
    _ = ∑ j ∈ T, ∑ z ∈ I, if j ∈ pick z then 1 else 0 := by unfold awards; simp
    _ = ∑ z ∈ I, ((pick z) ∩ T).card := by
      rw [sum_comm]
      apply sum_congr rfl; intro z hz
      have eq : T.filter (fun j => j ∈ pick z) = pick z ∩ T := by ext; simp; tauto
      simp [Finset.inter_comm]
    _ ≤ _ := sum_le_sum fun z hz => le_min
      ((card_le_card inter_subset_left).trans (ok z hz).2)
      (card_le_card (inter_subset_inter_right (ok z hz).1))

theorem lower_bill (I : Finset Z) (axes : Z → Finset J) (b : Z → ℕ) (d p : J → ℕ) (pick : Z → Finset J)
    (ok : ∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ b z) :
    (range (univ.sup p)).sum (fun h => shortfall d (capacity I axes b) (tier p h))
      ≤ ∑ j, p j * (d j - awards I pick j) := by
  rw [layer_bill]
  apply sum_le_sum; intro h _
  apply Finset.sup_le; intro T ht
  have sub := Finset.mem_powerset.mp ht
  have a := awards_bound I axes b pick ok T
  have pay := Finset.sum_le_sum_of_subset (f:=fun j => d j - awards I pick j) sub
  have tot : T.sum d ≤ T.sum (awards I pick) + T.sum (fun j => d j - awards I pick j) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => by omega
  omega

theorem attain_bill (I : Finset Z) (axes : Z → Finset J) (b : Z → ℕ) (d p : J → ℕ) :
    ∃ pick : Z → Finset J, (∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ b z) ∧
    (∑ j, p j * (d j - awards I pick j)) =
      (range (univ.sup p)).sum (fun h => shortfall d (capacity I axes b) (tier p h)) := by
  classical
  let N := univ.sup p
  let S := fun i => copies d (tier p (N-i))
  let C := capacity I axes b
  have chain : Monotone S := by
    intro i k ik; apply copies_mono
    intro j hj
    simp only [tier,mem_filter,mem_univ,true_and] at hj ⊢
    omega
  obtain ⟨A,mx,all⟩ := nested (col:=Sigma.fst) (C:=C) S chain N
  obtain ⟨pick,good,counts⟩ := allocate I axes b Sigma.fst A mx.2.1
  refine ⟨pick,good,?_⟩
  rw [layer_bill]
  apply sum_congr rfl
  intro h hh
  have hN : h ≤ N := Nat.le_of_lt (Finset.mem_range.mp hh)
  let H := tier p h
  let B := A ∩ copies d H
  have hn := all (N-h) (Nat.sub_le ..)
  have sub : N-(N-h)=h := by omega
  change maximal Sigma.fst C (A ∩ copies d (tier p (N-(N-h)))) (copies d (tier p (N-(N-h)))) at hn
  rw [sub] at hn
  have form := rank_formula (show C ∅=0 by simp [C,capacity]) (capacity_mono I axes b)
    (capacity_submod I axes b) (H:=H) (fun e he => (mem_sigma.mp he).1) hn
  have eq : shortfall d C H = H.powerset.sup (fun T => (chosen Sigma.fst (copies d H) T).card - C T) := by
    unfold shortfall
    apply le_antisymm
    · apply Finset.sup_le; intro T hT
      have q := le_sup (f:=fun T => (chosen Sigma.fst (copies d H) T).card - C T) hT
      rwa [chosen_copies d (mem_powerset.mp hT),copies_card] at q
    · apply Finset.sup_le; intro T hT
      rw [chosen_copies d (mem_powerset.mp hT),copies_card]
      exact Finset.le_sup (f:=fun U => U.sum d-C U) hT
  change (H.powerset.sup (fun T => (chosen Sigma.fst (copies d H) T).card-C T)) = (copies d H).card-B.card at form
  change H.sum _ = shortfall d C H
  rw [eq,form,copies_card]
  have fibers (j : J) (hj : j ∈ H) :
      B.filter (fun e => e.1=j) = chosen Sigma.fst A {j} := by
    ext e
    simp only [B,chosen,mem_filter,mem_inter,copies,mem_sigma,mem_singleton]
    constructor
    · rintro ⟨⟨ha,_⟩,hj'⟩; exact ⟨ha,hj'⟩
    · rintro ⟨ha,eq⟩
      have ed := (mem_sigma.mp (mx.1 ha)).2
      exact ⟨⟨ha,eq ▸ hj,ed⟩,eq⟩
  have sumB : B.card = H.sum (awards I pick) := by
    rw [Finset.card_eq_sum_card_fiberwise (s:=B) (f:=Sigma.fst) (t:=H) (fun e he => (mem_sigma.mp (mem_inter.mp he).2).1)]
    exact sum_congr rfl fun j hj => by rw [fibers j hj]; exact (counts j).symm
  change H.sum _ = H.sum d - B.card
  rw [sumB]
  have bound (j : J) : awards I pick j ≤ d j := by
    have e := card_le_card (s:=chosen Sigma.fst A {j}) (t:=chosen Sigma.fst (copies d univ) {j})
      (filter_subset_filter _ (mx.1.trans (copies_mono d (subset_univ _))))
    rw [chosen_copies d (subset_univ _),copies_card,Finset.sum_singleton] at e
    exact (counts j).trans_le e
  have add : H.sum (fun j => d j-awards I pick j) + H.sum (awards I pick) = H.sum d := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => Nat.sub_add_cancel (bound j)
  omega

end PEqualNP.Outside.L_meta_59367_aux.QuotaPrices

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaPrices
open Finset
variable {J Z W F : Type*} [Fintype J] [DecidableEq J] [DecidableEq Z]

/-- The two directions needed to transfer a quota allocation to physical weights. -/
structure Representation (I : Finset Z) (axes : Z → Finset J) (budget : Z → ℕ)
    (base : J → ℕ) (fiber : W → Prop) (overlap : W → J → ℕ) : Prop where
  bound : ∀ w, fiber w → ∃ pick : Z → Finset J,
    (∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ budget z) ∧
    ∀ j, overlap w j ≤ base j + awards I pick j
  realize : ∀ pick : Z → Finset J, (∀ z ∈ I, pick z ⊆ axes z ∧ (pick z).card ≤ budget z) →
    ∃ w, fiber w ∧ ∀ j, base j + awards I pick j ≤ overlap w j

theorem physical_min {I : Finset Z} {axes : Z → Finset J} {budget : Z → ℕ}
    {base : J → ℕ} {fiber : W → Prop} {overlap : W → J → ℕ}
    (rep : Representation I axes budget base fiber overlap) (q price : J → ℕ) :
    let bill := fun w => ∑ j, price j * (q j-overlap w j)
    let cost := (range (univ.sup price)).sum fun h =>
      shortfall (fun j => q j-base j) (capacity I axes budget) (tier price h)
    (∃ w, fiber w ∧ bill w = cost) ∧ ∀ w, fiber w → cost ≤ bill w := by
  dsimp only
  let d := fun j => q j-base j
  have lower (w) (hw : fiber w) : (range (univ.sup price)).sum (fun h => shortfall d (capacity I axes budget) (tier price h)) ≤ ∑ j, price j * (q j-overlap w j) := by
    obtain ⟨pick,ok,upper⟩ := rep.bound w hw
    apply (lower_bill I axes budget d price pick ok).trans
    exact sum_le_sum (g:=fun j => price j*(q j-overlap w j)) fun j _ =>
      Nat.mul_le_mul_left _ (by dsimp [d]; have := upper j; omega)
  refine ⟨?_,lower⟩
  obtain ⟨pick,ok,cost⟩ := attain_bill I axes budget d price
  obtain ⟨w,hw,le⟩ := rep.realize pick ok
  refine ⟨w,hw,le_antisymm (?_ : _ ≤ _) (lower w hw)⟩
  rw [← cost]
  exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (by dsimp [d]; have := le j; omega)

theorem physical_valid {I : Finset Z} {axes : Z → Finset J} {budget : Z → ℕ}
    {base : J → ℕ} {fiber : W → Prop} {overlap : W → J → ℕ}
    (rep : Representation I axes budget base fiber overlap) (D : ℕ) (valid : W → Prop)
    (distanceTest : Prop) (criterion : ∀ w, fiber w → (valid w ↔ (∀ j, D ≤ overlap w j) ∧ distanceTest)) :
    (∃ w, fiber w ∧ valid w) ↔ shortfall (fun j => D-base j) (capacity I axes budget) univ = 0 ∧ distanceTest := by
  classical
  let d := fun j => D-base j
  let C := capacity I axes budget
  constructor
  · rintro ⟨w,hw,hv⟩
    obtain ⟨enough,dist⟩ := (criterion w hw).1 hv
    obtain ⟨pick,ok,upper⟩ := rep.bound w hw
    refine ⟨Nat.eq_zero_of_le_zero (Finset.sup_le ?_),dist⟩
    intro T _
    apply Nat.sub_le_iff_le_add.mpr
    simp only [zero_add,add_zero]
    exact (Finset.sum_le_sum (g:=awards I pick) fun j _ => by have := enough j; have := upper j; omega).trans
      (awards_bound I axes budget pick ok T)
  · rintro ⟨hz,dist⟩
    have ok : feasible Sigma.fst C (copies d univ) := by
      intro T
      have h := Finset.le_sup (f:=fun U => U.sum d - C U) (Finset.mem_powerset.mpr (Finset.subset_univ T))
      change shortfall d C univ = 0 at hz
      change T.sum d - C T ≤ shortfall d C univ at h
      rw [hz] at h
      rw [chosen_copies d (subset_univ T),copies_card]
      omega
    obtain ⟨pick,good,counts⟩ := allocate I axes budget Sigma.fst (copies d univ) ok
    obtain ⟨w,hw,lo⟩ := rep.realize pick good
    refine ⟨w,hw,(criterion w hw).2 ⟨?_,dist⟩⟩
    intro j
    have eq := counts j
    rw [chosen_copies d (subset_univ _),copies_card,sum_singleton] at eq
    have h := lo j
    change awards I pick j = D-base j at eq
    omega

end PEqualNP.Outside.L_meta_59367_aux.QuotaPrices

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaCube
open Finset
abbrev V (α : Type*) := α → Bool
def toggle {α : Type*} [DecidableEq α] (i : α) (x : V α) : V α := Function.update x i (!(x i))
def total {α : Type*} [Fintype α] [DecidableEq α] (w : V α → ℕ) := ∑ x, w x
def axisGap {α : Type*} [Fintype α] [DecidableEq α] (w : V α → ℕ) (i : α) :=
  ∑ x : V α, if x i then 0 else Nat.dist (w x) (w (toggle i x))
def overlap {α : Type*} [Fintype α] [DecidableEq α] (w : V α → ℕ) (i : α) :=
  ∑ x : V α, if x i then 0 else min (w x) (w (toggle i x))
def bits {k : ℕ} (u : Fin (2^k)) : V (Fin k) := fun i => u.val.testBit i.val

private theorem bino {k : ℕ} (hk : k=2 ∨ k=3) : Function.Bijective (@bits k) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro a b eq
    have h : ∀ i, bits a i = bits b i := congrFun eq
    rcases hk with rfl|rfl
    · exact (by decide +kernel : ∀ a b : Fin 4, (∀ i : Fin 2, bits (k:=2) a i=bits b i) → a=b) a b h
    · exact (by decide +kernel : ∀ a b : Fin 8, (∀ i : Fin 3, bits (k:=3) a i=bits b i) → a=b) a b h
  · simp [V]

private theorem tbit {k : ℕ} (hk : k=2 ∨ k=3) (i : Fin k) (a : Fin (2^k)) :
    bits (SmallResidue.flip i a) = toggle i (bits a) := by
  funext j
  rcases hk with rfl|rfl
  · exact (by decide +kernel : ∀ i a j, bits (SmallResidue.flip (k:=2) i a) j = toggle i (bits a) j) i a j
  · exact (by decide +kernel : ∀ i a j, bits (SmallResidue.flip (k:=3) i a) j = toggle i (bits a) j) i a j

theorem toggle_self {α : Type*} [DecidableEq α] (i : α) (x : V α) : toggle i (toggle i x) = x := by
  funext j; by_cases h : j=i <;> simp [toggle,h,Function.update_of_ne]

theorem gap_overlap {α : Type*} [Fintype α] [DecidableEq α] (w : V α → ℕ) (i : α) :
    axisGap w i + 2*overlap w i = total w := by
  let e : V α ≃ V α := ⟨toggle i,toggle i,toggle_self i,toggle_self i⟩
  have pair : (∑ x : V α, if x i then w x else 0) =
      ∑ x : V α, if x i then 0 else w (toggle i x) := by
    apply Fintype.sum_equiv e.symm
    intro x
    change (if x i then w x else 0) = if toggle i x i then 0 else w (toggle i (toggle i x))
    rw [toggle_self]
    cases h : x i <;> simp [toggle,h]
  unfold axisGap overlap total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ x : V α, ((if x i then 0 else w x) + (if x i then 0 else w (toggle i x))) := by
      apply sum_congr rfl; intro x _
      cases h : x i <;> simp [Nat.dist] <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib,← pair,← Finset.sum_add_distrib]
      apply sum_congr rfl; intro x _; cases x i <;> simp

def split {α β : Type*} {k : ℕ} (e : Fin k ⊕ β ≃ α) : V α ≃ V (Fin k) × V β :=
  (e.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem slice_bound {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {k : ℕ} (hk : k=2 ∨ k=3) (e : Fin k ⊕ β ≃ α) (w : V α → ℕ) :
    SmallResidue.profile k (total w) ≤ ∑ i : Fin k, axisGap w (e (.inl i)) := by
  classical
  let u := Equiv.ofBijective (@bits k) (bino hk)
  let g := (Equiv.prodCongr u (Equiv.refl (V β))).trans (split e).symm
  let row := fun (b : V β) (t : Fin (2^k)) => w (g (t,b))
  have val (t : Fin (2^k)) (b : V β) (i : Fin k) : g (t,b) (e (.inl i)) = bits t i := by
    change Sum.elim (bits t) b (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]; rfl
  have sw (t : Fin (2^k)) (b : V β) (i : Fin k) :
      g (SmallResidue.flip i t,b) = toggle (e (.inl i)) (g (t,b)) := by
    funext a
    obtain ⟨j,rfl⟩ := e.surjective a
    cases j with
    | inl j =>
      rw [val,tbit hk]
      by_cases ij : j=i <;> simp [toggle,ij,Function.update_of_ne,e.injective.eq_iff,val]
    | inr j =>
      have h : e (.inr j) ≠ e (.inl i) := fun h => by cases e.injective h
      rw [toggle,Function.update_of_ne h]
      change Sum.elim _ b (e.symm (e (.inr j))) = Sum.elim _ b (e.symm (e (.inr j)))
      rw [e.symm_apply_apply]; rfl
  have mass : (∑ b : V β, SmallResidue.mass (row b)) = total w := by
    unfold SmallResidue.mass total
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : Fin (2^k) × V β => row p.2 p.1)]
    exact Fintype.sum_equiv g _ _ fun _ => rfl
  have side (i : Fin k) : (∑ b : V β, SmallResidue.edgeGap (row b) i) = axisGap w (e (.inl i)) := by
    unfold SmallResidue.edgeGap axisGap
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p : Fin (2^k) × V β => if p.1.val.testBit i.val then 0 else Nat.dist (row p.2 p.1) (row p.2 (SmallResidue.flip i p.1)))]
    apply Fintype.sum_equiv g
    rintro ⟨t,b⟩
    simp only [row,val,sw,bits]
  have key := SmallResidue.family hk (univ : Finset (V β)) row
  rw [mass] at key
  unfold SmallResidue.gap at key
  rw [Finset.sum_comm] at key
  simpa only [side] using key
end PEqualNP.Outside.L_meta_59367_aux.QuotaCube

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaCube
open Finset

def residue (m k : ℕ) := min (m % 2^k) (2^k - m % 2^k)

theorem residue_mod (m k h : ℕ) (hk : h ≤ k) :
    m % 2^h = residue m k % 2^h ∨ (m + residue m k) % 2^h = 0 := by
  let s := 2^k
  have pos : 0 < s := by positivity
  have hr := Nat.mod_lt m pos
  have div : 2^h ∣ s := pow_dvd_pow 2 hk
  have mod := Nat.mod_mod_of_dvd m div
  change m % 2^h = min (m % s) (s-m % s) % 2^h ∨ (m+min (m % s) (s-m % s)) % 2^h=0
  by_cases le : m % s ≤ s-m % s
  · left; rw [min_eq_left le,mod]
  · right
    rw [min_eq_right (by omega : s-m % s ≤ m % s)]
    have eq : m % s + (s-m % s) = s := by omega
    calc
      _ = ((m % s)+(s-m % s)) % 2^h := by rw [Nat.add_mod m, Nat.add_mod (m % s), mod]
      _ = 0 := by rw [eq]; exact Nat.mod_eq_zero_of_dvd div

theorem any_slice {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : k=2 ∨ k=3)
    (f : Fin k ↪ α) (w : V α → ℕ) :
    SmallResidue.profile k (total w) ≤ ∑ i : Fin k, axisGap w (f i) := by
  classical
  let R := Set.range (f : Fin k → α)
  let e := (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl (↥(Rᶜ)))).trans (Equiv.Set.sumCompl R)
  exact slice_bound hk e w

/-- Two perfect axes at residue two, or three nearly perfect axes at residue three, violate the slice bound. -/
theorem bonus_limit {α : Type*} [DecidableEq α] [Fintype α] (w : V α → ℕ)
    (small : residue (total w) (Fintype.card α) ≤ 3) :
    let m := total w
    let r := residue m (Fintype.card α)
    let base := (m-r)/2
    let winners := univ.filter (fun j => base < overlap w j)
    (∀ j, overlap w j ≤ base + (if j ∈ winners then 1 else 0)) ∧ winners.card ≤ r-1 := by
  classical
  intro m r base winners
  have sm : r ≤ 3 := small
  have rm : r ≤ m := (min_le_left ..).trans (Nat.mod_le ..)
  have cardpos (j : α) : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨j⟩
  have parity (j : α) : m % 2 = r % 2 := by
    have h := residue_mod m _ 1 (cardpos j)
    change m % 2=r % 2 ∨ (m+r) % 2=0 at h
    omega
  have maxov (j : α) := gap_overlap w j
  change ∀ j, axisGap w j + 2 * overlap w j = m at maxov
  constructor
  · intro j
    have := parity j
    have := maxov j
    by_cases win : j ∈ winners
    · simp only [win,ite_true]
      dsimp only [base]; omega
    · simp only [win,ite_false,Nat.add_zero]
      exact Nat.le_of_not_gt (fun h => win (mem_filter.mpr ⟨mem_univ _,h⟩))
  · by_contra! bad
    have non : winners.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j,hj⟩ := non
    have good (i) (hi : i ∈ winners) : (m-r)/2 < overlap w i := (mem_filter.mp hi).2
    have pr := parity j
    have := good j hj
    have := maxov j
    have hr : r=2 ∨ r=3 := by omega
    have enough : r ≤ winners.card := by omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin r) (β:=↥winners) (by simpa using enough)
    let f : Fin r ↪ α := g.trans (Function.Embedding.subtype (· ∈ winners))
    have sz : r ≤ Fintype.card α := by simpa using Fintype.card_le_of_embedding f
    have mod := residue_mod m _ r sz
    change m % 2^r = r % 2^r ∨ (m+r) % 2^r=0 at mod
    have up (i : Fin r) : axisGap w (f i) ≤ r-2 := by
      have := good (f i) (g i).property
      have := maxov (f i)
      omega
    have bound := (any_slice hr f w).trans (Finset.sum_le_sum (s:=univ) fun i _ => up i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    change SmallResidue.profile r m ≤ r * (r-2) at bound
    rcases hr with h|h
    · rw [h] at mod bound
      have v : m % 4=2 := by norm_num at mod; omega
      simp [SmallResidue.profile,v] at bound
    · rw [h] at mod bound
      have v : m % 8=3 ∨ m % 8=5 := by norm_num at mod; omega
      rcases v with h|h <;> simp [SmallResidue.profile,h] at bound
end PEqualNP.Outside.L_meta_59367_aux.QuotaCube

namespace PEqualNP.Outside.L_meta_59367_aux.QuotaCube
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def ind (S : Finset (V α)) (x : V α) : ℕ := if x ∈ S then 1 else 0

/-- A center and the selected neighbors create a matched pair on each chosen axis. -/
theorem star (r : ℕ) (hr : r ≤ 2^Fintype.card α) (P : Finset α) (hp : P.card ≤ r-1) :
    ∃ S : Finset (V α), S.card = r ∧ ∀ j ∈ P, 1 ≤ overlap (ind S) j := by
  classical
  by_cases zr : r=0
  · subst r
    have ep : P=∅ := card_eq_zero.mp (by omega)
    exact ⟨∅,rfl,by simp [ep]⟩
  let o : V α := fun _ => false
  let T := insert o (P.image (fun j => toggle j o))
  have ct : T.card ≤ r := (card_insert_le ..).trans (by have := card_image_le (s:=P) (f:=fun j => toggle j o); omega)
  obtain ⟨S,ts,_,sc⟩ := exists_subsuperset_card_eq (subset_univ T) ct (by simpa [V] using hr)
  refine ⟨S,sc,?_⟩
  intro j hj
  have first : o ∈ S := ts (mem_insert_self ..)
  have next : toggle j o ∈ S := ts (mem_insert_of_mem (mem_image_of_mem _ hj))
  unfold overlap
  have h := single_le_sum (s:=(univ : Finset (V α)))
    (f:=fun x : V α => if x j then 0 else min (ind S x) (ind S (toggle j x)))
    (fun i _ => Nat.zero_le _) (mem_univ o)
  simpa only [o,ind,first,next,ite_true,ite_false,min_self,Bool.false_eq_true] using h

theorem realize (m : ℕ) (P : Finset α) (hp : P.card ≤ residue m (Fintype.card α)-1) :
    ∃ w : V α → ℕ, total w = m ∧ ∀ j, (m-residue m (Fintype.card α))/2 + (if j ∈ P then 1 else 0) ≤ overlap w j := by
  classical
  let s := 2^Fintype.card α
  let r := residue m (Fintype.card α)
  have pos : 0 < s := by positivity
  have rem := Nat.mod_lt m pos
  have rm : r ≤ m := (min_le_left ..).trans (Nat.mod_le ..)
  have hr : r ≤ s := (min_le_left ..).trans rem.le
  obtain ⟨S,hs,benefit⟩ := star r hr P hp
  have sm : total (ind S) = r := by simpa [total,ind] using hs
  have xyz := Nat.div_add_mod m s
  let Q := m/s
  have size : Fintype.card (V α) = s := by simp [V,s]
  let w := fun x => if m % s ≤ s-m % s then Q + ind S x else Q + (1 - ind S x)
  have massw : total w = m := by
    by_cases low : m % s ≤ s-m % s
    · have sr : r=m % s := min_eq_left low
      unfold total at sm ⊢
      simp only [w,low,ite_true,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size,sm,sr]
      exact xyz
    · have sr : r=s-m % s := min_eq_right (by omega : s-m % s ≤ m % s)
      have sc : (∑ x : V α, (1-ind S x)) + total (ind S) = s := by
        unfold total
        rw [← sum_add_distrib]
        calc
          _ = ∑ _ : V α, 1 := sum_congr rfl fun x _ => by by_cases hx : x ∈ S <;> simp [ind,hx]
          _ = s := by simp [size]
      unfold total
      simp only [w,low,ite_false,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,size]
      change s * Q + _ = _
      change s * Q + _ = _ at xyz
      omega
  refine ⟨w,massw,?_⟩
  intro j
  have eq : axisGap w j = axisGap (ind S) j := by
      apply sum_congr rfl
      intro x hx
      by_cases h : x ∈ S <;> by_cases g : toggle j x ∈ S <;> by_cases l : m % s ≤ s-m % s <;>
        simp [w,ind,h,g,l,Nat.dist]
  have a := gap_overlap w j
  have b := gap_overlap (ind S) j
  rw [eq,massw] at a
  rw [sm] at b
  change (m-r)/2 + _ ≤ _
  by_cases hj : j ∈ P
  · have := benefit j hj
    simp only [hj,ite_true]
    omega
  · simp only [hj,ite_false,Nat.add_zero]
    omega

end PEqualNP.Outside.L_meta_59367_aux.QuotaCube

namespace PEqualNP.Outside.L_meta_59367_aux.SampleFiber
open Finset QuotaCube PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples
open scoped Classical
variable {n c : ℕ} (col : Fin n → Fin c)
abbrev Row := Finset (Fin n)
abbrev Axis (z : Row (n:=n)) := ↥(fr col z)
noncomputable def mask (z : Row) (v : V (Axis col z)) : Finset (Fin c) :=
  univ.filter fun j => ∃ h : j ∈ fr col z, v ⟨j,h⟩ = true
noncomputable def word (z : Row) (v : V (Axis col z)) := z ∪ U col (mask col z v)
noncomputable def readBits (z x : Row) (j : Axis col z) := decide (comp col j ⊆ x)

theorem mask_mem {z : Row} (v : V (Axis col z)) {j : Fin c} (h : j ∈ fr col z) :
    j ∈ mask col z v ↔ v ⟨j,h⟩ = true := by simp [mask,h]
theorem mask_sub {z : Row} (v : V (Axis col z)) : mask col z v ⊆ fr col z :=
  fun j hj => ((mem_filter.mp hj).2.choose)
theorem word_norm {z : Row} (v : V (Axis col z)) : nm col (word col z v) = nm col z :=
  nm_orbit col z _ (mask_sub col v)
theorem idem (x : Row) : nm col (nm col x) = nm col x := by
  have h := nm_orbit col (nm col x) (tt col x) (tt_fr col x)
  rw [← dec col x] at h
  exact h.symm
theorem word_read {x z : Row} (hx : nm col x = z) : word col z (readBits col z x) = x := by
  subst z
  have h : mask col (nm col x) (readBits col (nm col x) x) = tt col x := by
    ext j
    by_cases hj : j ∈ fr col (nm col x)
    · simp [mask_mem col _ hj,readBits,tt]
    · exact ⟨fun h => False.elim (hj (mask_sub col _ h)),fun h => False.elim (hj (tt_fr col x h))⟩
  rw [word,h,← dec col x]

theorem word_disj (onto : Function.Surjective col) {z : Row} (v : V (Axis col z)) (j : Axis col z) :
    Disjoint (word col z v) (comp col j) ↔ v j = false := by
  obtain ⟨a,ha⟩ := comp_ne col onto j
  have hd : Disjoint z (comp col j) := (mem_filter.mp j.2).2
  rw [word,disjoint_union_left]
  constructor
  · intro h
    cases hval : v j with
    | false => rfl
    | true =>
      have mem := (mask_mem col v j.2).2 hval
      have ua : a ∈ U col (mask col z v) := by simp [U,(mem_comp col).1 ha,mem]
      exact False.elim ((disjoint_left.mp h.2) ua ha)
  · intro h
    exact ⟨hd,U_disj col (fun m => by simpa [h] using (mask_mem col v j.2).1 m)⟩

theorem read_word (onto : Function.Surjective col) (z : Row) (v : V (Axis col z)) :
    readBits col z (word col z v) = v := by
  funext j
  cases hb : v j with
  | true =>
    have hj := (mask_mem col v j.2).2 hb
    have sub : comp col j ⊆ word col z v := by
      intro a ha
      apply mem_union_right
      simp [U,(mem_comp col).1 ha,hj]
    simp [readBits,sub]
  | false =>
    have hd := (word_disj col onto v j).2 hb
    obtain ⟨a,ha⟩ := comp_ne col onto j
    simp [readBits,show ¬ comp col j ⊆ word col z v from fun h => (disjoint_left.mp hd) (h ha) ha]

theorem word_toggle {z : Row} (v : V (Axis col z)) (j : Axis col z) (h : v j = false) :
    word col z (toggle j v) = word col z v ∪ comp col j := by
  have eq : mask col z (toggle j v) = insert j.val (mask col z v) := by
    ext a
    by_cases ha : a ∈ fr col z
    · rw [mask_mem col _ ha,mem_insert,mask_mem col _ ha]
      by_cases e : a=j.val
      · subst a; simp [toggle,h]
      · have en : (⟨a,ha⟩ : Axis col z) ≠ j := fun v => e (congrArg Subtype.val v)
        simp [toggle,Function.update_of_ne en,e]
    · have ax : a ≠ j.val := fun e => ha (e ▸ j.2)
      simp only [mem_insert,ax,false_or]
      exact ⟨fun m => False.elim (ha (mask_sub col _ m)),fun m => False.elim (ha (mask_sub col _ m))⟩
  rw [word,eq,U_insert,word,union_assoc]

noncomputable def equiv (onto : Function.Surjective col) (z : Row) (hz : nm col z=z) :
    V (Axis col z) ≃ {x : Row // nm col x=z} where
  toFun v := ⟨word col z v,(word_norm col v).trans hz⟩
  invFun x := readBits col z x
  left_inv := read_word col onto z
  right_inv := fun x => Subtype.ext (word_read col x.property)

theorem fiber_sum (onto : Function.Surjective col) {z : Row} (hz : nm col z=z) (f : Row → ℕ) :
    (univ.filter (fun x => nm col x=z)).sum f = total (fun v => f (word col z v)) := by
  classical
  calc
    _ = ∑ x : {x : Row // nm col x=z}, f x := by
      exact Finset.sum_subtype _ (fun x => by simp) f
    _ = _ := (Fintype.sum_equiv (equiv col onto z hz) _ _ (fun _ => rfl)).symm

end PEqualNP.Outside.L_meta_59367_aux.SampleFiber

namespace PEqualNP.Outside.L_meta_59367_aux.SampleFiber
open Finset QuotaCube QuotaPrices PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples
open scoped Classical
variable {n c : ℕ} (col : Fin n → Fin c)
noncomputable def occupied (M : Row (n:=n) → ℕ) := univ.filter fun z => 0 < M z
noncomputable def resid (M : Row → ℕ) (z : Row) := residue (M z) (fr col z).card
noncomputable def floorSum (M : Row → ℕ) (j : Fin c) :=
  ((occupied M).filter (fun z => j ∈ fr col z)).sum fun z => (M z-resid col M z)/2
noncomputable def cell (w : Row → ℕ) (z : Row) (j : Fin c) :=
  if h : j ∈ fr col z then QuotaCube.overlap (fun v => w (word col z v)) ⟨j,h⟩ else 0

theorem occ_fixed {M : Row → ℕ} (supp : ∀ z, nm col z ≠ z → M z=0) {z} (hz : z ∈ occupied M) :
    nm col z=z := by by_contra hn; have h := (mem_filter.mp hz).2; rw [supp z hn] at h; omega

theorem cell_sum (onto : Function.Surjective col) {z : Row} (hz : nm col z=z) (w : Row → ℕ) (j : Fin c) :
    ms col (fun x => if Disjoint x (comp col j) then min (w x) (w (x ∪ comp col j)) else 0) z = cell col w z j := by
  rw [ms,fiber_sum col onto hz]
  unfold total cell
  split
  next hj =>
    apply sum_congr rfl
    intro v _
    have hd := word_disj col onto v ⟨j,hj⟩
    cases h : v ⟨j,hj⟩ with
    | false =>
      have tt := word_toggle col v ⟨j,hj⟩ h
      simp only [hd.mpr h,ite_true,h,Bool.false_eq_true,ite_false,tt]
    | true =>
      have no := mt hd.mp (by simp [h])
      simp [no,h]
  next hj =>
    apply sum_eq_zero
    intro v _
    have nd : ¬Disjoint (word col z v) (comp col j) := by
      intro hd
      have h := (nm_disj col (word col z v) j).2 (Or.inl hd)
      rw [word_norm,hz] at h
      exact hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [nd]

theorem aggregate (onto : Function.Surjective col) (w M : Row → ℕ) (hw : ms col w=M)
    (supp : ∀ z, nm col z ≠ z → M z=0) (j : Fin c) :
    fl col w j = (occupied M).sum (fun z => cell col w z j) := by
  let f := fun x => if Disjoint x (comp col j) then min (w x) (w (x ∪ comp col j)) else 0
  have le (x) : f x ≤ w x := by unfold f; split <;> simp
  change (univ.filter _).sum _ = _
  rw [Finset.sum_filter]
  change (∑ x, f x) = _
  calc
    _ = ∑ z, ms col f z := (Finset.sum_fiberwise univ (nm col) f).symm
    _ = (occupied M).sum (ms col f) := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      have mz : M z=0 := by simpa [occupied] using hz
      have h : ms col f z ≤ ms col w z := sum_le_sum fun x _ => le x
      rw [hw,mz] at h
      omega
    _ = _ := sum_congr rfl fun z hz => cell_sum col onto (occ_fixed col supp hz) w j

theorem glue (onto : Function.Surjective col) (M : Row → ℕ) (supp : ∀ z, nm col z ≠ z → M z=0)
    (v : (z : Row) → V (Axis col z) → ℕ)
    (hm : ∀ z, nm col z=z → total (v z) = M z) :
    ∃ w, ms col w=M ∧ ∀ z, nm col z=z → ∀ u, w (word col z u)=v z u := by
  let w := fun x => v (nm col x) (readBits col (nm col x) x)
  have onFiber (z) (hz : nm col z=z) (u) : w (word col z u)=v z u := by
    unfold w
    have eq := (word_norm col u).trans hz
    generalize hy : nm col (word col z u) = y
    have yy := hy.symm.trans eq
    subst y
    rw [eq]
    rw [read_word col onto]
  refine ⟨w,?_,onFiber⟩
  funext z
  by_cases hz : nm col z=z
  · rw [ms,fiber_sum col onto hz]
    simpa only [onFiber z hz] using hm z hz
  · have empty : (univ.filter (fun x => nm col x=z))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain h := (mem_filter.mp hx).2
      exact hz (by simpa only [← h] using idem col x)
    simp [ms,empty,supp z hz]

end PEqualNP.Outside.L_meta_59367_aux.SampleFiber

namespace PEqualNP.Outside.L_meta_59367_aux.SampleFiber
open Finset QuotaCube QuotaPrices PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples
open scoped Classical
variable {n c : ℕ} (col : Fin n → Fin c)

theorem price_sum (M : Row → ℕ) (pick : Row → Finset (Fin c)) (j : Fin c) :
    floorSum col M j + awards (occupied M) pick j =
    (occupied M).sum (fun z => (if j ∈ fr col z then (M z-resid col M z)/2 else 0) +
      (if j ∈ pick z then 1 else 0)) := by
  rw [Finset.sum_add_distrib]
  simp [floorSum,awards,sum_filter]

theorem represent (onto : Function.Surjective col) (M : Row → ℕ) (supp : ∀ z, nm col z≠z → M z=0)
    (small : ∀ z ∈ occupied M, resid col M z ≤ 3) :
    Representation (occupied M) (fr col) (fun z => resid col M z-1) (floorSum col M)
      (fun w => ms col w=M) (fl col) := by
  classical
  constructor
  · intro w hw
    let v := fun (z : Row) (x : V (Axis col z)) => w (word col z x)
    let B := fun z => (M z-resid col M z)/2
    let wins := fun z => univ.filter (fun i : Axis col z => B z < QuotaCube.overlap (v z) i)
    let pick := fun z => (wins z).map (Function.Embedding.subtype (· ∈ fr col z))
    have cast (z) (i : Axis col z) : i.val ∈ pick z ↔ i ∈ wins z := by simp [pick]
    have bounds (z) (hz : z ∈ occupied M) :
        (∀ i : Axis col z, QuotaCube.overlap (v z) i ≤ B z + (if i ∈ wins z then 1 else 0)) ∧
        (wins z).card ≤ resid col M z-1 := by
      have mass : total (v z)=M z := (fiber_sum col onto (occ_fixed col supp hz) w).symm.trans (congrFun hw z)
      have sm := small z hz
      have h := bonus_limit (v z) (by simpa only [mass,Fintype.card_coe,resid,B,wins] using sm)
      simp only [mass,Fintype.card_coe,resid,B,wins] at h ⊢
      convert! h using 0 <;> congr!
    have dom (z) : pick z ⊆ fr col z := by
      intro j hj
      obtain ⟨a,_,rfl⟩ := mem_map.mp hj
      exact a.property
    refine ⟨pick,fun z hz => ⟨dom z,by simpa [pick] using (bounds z hz).2⟩,?_⟩
    intro j
    rw [aggregate col onto w M hw supp,price_sum]
    apply sum_le_sum
    intro z hz
    by_cases h : j ∈ fr col z
    · have c := cast z ⟨j,h⟩
      simpa only [cell,h,dif_pos,ite_true,c] using (bounds z hz).1 ⟨j,h⟩
    · simp [cell,h]
  · intro pick ok
    let P := fun z => (pick z).subtype (fun j => j ∈ fr col z)
    have localMass (z) : ∃ v : V (Axis col z) → ℕ, total v=M z ∧
        ∀ _ : z ∈ occupied M, ∀ i : Axis col z, (M z-resid col M z)/2 + (if i.val ∈ pick z then 1 else 0) ≤ QuotaCube.overlap v i := by
      by_cases hz : z ∈ occupied M
      · have pc : (P z).card ≤ resid col M z-1 := by
          dsimp only [P]
          rw [card_subtype]
          exact (card_le_card (filter_subset ..)).trans (ok z hz).2
        have h := QuotaCube.realize (M z) (P z) (by simpa only [Fintype.card_coe,resid] using pc)
        obtain ⟨u,hu,hb⟩ := h
        exact ⟨u,hu,fun _ i => by simpa [P,resid] using hb i⟩
      · have mz : M z=0 := by simpa [occupied] using hz
        exact ⟨fun _ => 0,by simp [total,mz],fun h => False.elim (hz h)⟩
    choose v hm low using localMass
    obtain ⟨w,hw,vals⟩ := glue col onto M supp v (fun z _ => hm z)
    refine ⟨w,hw,?_⟩
    intro j
    rw [price_sum,aggregate col onto w M hw supp]
    apply sum_le_sum
    intro z hz
    by_cases h : j ∈ fr col z
    · have fixed := occ_fixed col supp hz
      simp only [h,ite_true,cell,dif_pos,vals z fixed]
      exact low z hz ⟨j,h⟩
    · have no : j ∉ pick z := fun m => h ((ok z hz).1 m)
      simp [cell,h,no]

end PEqualNP.Outside.L_meta_59367_aux.SampleFiber




open PEqualNP.Outside.L_meta_59367_aux


open PEqualNP.Outside.L_meta_59367_aux.CanonicalSamples
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_59367 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let norm := fun x : W => x.filter (fun i => ¬ comp (color i) ⊆ x)
  let delta := fun (f : W → Bool) (j : Fin c) =>
    ((f (comp j)).toNat : Int) - ((f ∅).toNat : Int)
  let canonMass := fun (w : W → Nat) (z : W) =>
    (Finset.univ.filter (fun x : W => norm x = z)).sum w
  let comparable := fun (f g : W → Bool) =>
    f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g)) ∧ delta f = delta g
  let dist := fun (M : W → Nat) (f g : W → Bool) =>
    (Finset.univ.filter (fun z : W => f z ≠ g z)).sum M
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  let axes := fun z : W => Finset.univ.filter (fun j : Fin c => Disjoint z (comp j))
  ∀ M : W → Nat, (∀ z, norm z ≠ z → M z = 0) →
    let occ := Finset.univ.filter (fun z : W => 0 < M z)
    let cubeSize := fun z : W => 2^(axes z).card
    let remSize := fun z : W => M z % cubeSize z
    let r := fun z : W => min (remSize z) (cubeSize z - remSize z)
    (∀ z ∈ occ, r z ≤ 3) →
    let base := fun j : Fin c => (occ.filter (fun z => j ∈ axes z)).sum (fun z => (M z-r z)/2)
    let capacity := fun T : Finset (Fin c) => occ.sum (fun z => min (r z-1) ((axes z ∩ T).card))
    let deficiency := fun (q : Fin c → Nat) (H : Finset (Fin c)) =>
      H.powerset.sup (fun T => T.sum (fun j => q j-base j) - capacity T)
    (∀ q price : Fin c → Nat,
      let bill := fun w : W → Nat => ∑ j, price j * (q j-overlap w j)
      let cost := (Finset.range (Finset.univ.sup price)).sum (fun h =>
        deficiency q (Finset.univ.filter (fun j => h < price j)))
      (∃ w : W → Nat, canonMass w = M ∧ bill w = cost) ∧
      ∀ w : W → Nat, canonMass w = M → cost ≤ bill w) ∧
    ∀ D : Nat, (∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
      deficiency (fun _ => D) Finset.univ = 0 ∧
        ∀ f g, comparable f g → D ≤ dist M f g := by
  classical
  intro n c E col ordered onto part
  intro W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap
  intro axes M supp occ cubeSize remSize r small base cap deficiency
  have ec : comp=CanonicalSamples.comp col := by funext j; ext i; simp [comp,CanonicalSamples.comp]
  have en : norm=nm col := by funext x; ext i; simp [norm,nm,ec]
  have ea : axes=fr col := by funext z; ext j; simp [axes,fr,ec]
  have em : canonMass=ms col := by
    funext w z
    dsimp only [canonMass,ms,en]
    congr!
  have eo : overlap=fl col := by
    funext w j
    dsimp only [overlap,low,fl,ec]
    congr!
  have ex : occ=SampleFiber.occupied M := by ext z; simp [occ,SampleFiber.occupied]
  have er : r=SampleFiber.resid col M := by
    funext z
    simp only [r,cubeSize,remSize,ea,SampleFiber.resid,QuotaCube.residue]
  have eb : base=SampleFiber.floorSum col M := by
    funext j
    dsimp only [base,SampleFiber.floorSum,ea,ex,er]
    congr!
  have ecap : cap=QuotaPrices.capacity (SampleFiber.occupied M) (fr col) (fun z => SampleFiber.resid col M z-1) := by
    funext T
    simp only [cap,QuotaPrices.capacity,ea,ex,er]
    congr!
  have ed (q : Fin c → ℕ) : deficiency q = QuotaPrices.shortfall (fun j => q j-SampleFiber.floorSum col M j)
      (QuotaPrices.capacity (SampleFiber.occupied M) (fr col) (fun z => SampleFiber.resid col M z-1)) := by
    funext T; simp only [deficiency,QuotaPrices.shortfall,eb,ecap]
  rw [en] at supp
  rw [ex,er] at small
  have rep := SampleFiber.represent col onto M supp small
  constructor
  · intro q price
    dsimp only
    simp only [eo,em,ed]
    convert! QuotaPrices.physical_min rep q price using 0 <;> congr! <;> ext j <;> simp [QuotaPrices.tier]
  · intro D
    rw [em,ed]
    apply QuotaPrices.physical_valid rep D (valid D) (∀ f g, comparable f g → D ≤ dist M f g)
    intro w hw
    have crit := (PEqualNP.Outside.L_meta_59367_aux.canonicalCriterion n c E col ordered onto part) w D
    change valid D w ↔ (∀ j, D ≤ overlap w j) ∧ ∀ f g, comparable f g → D ≤ dist (canonMass w) f g at crit
    rwa [em,hw,eo] at crit
