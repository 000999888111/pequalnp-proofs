import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
noncomputable def sortW (B : Row α) (w : Row α → Nat) (x : Row α) :=
  if Disjoint x B then max (w x) (w (x∪B)) else if B⊆x then min (w (x\B)) (w x) else w x
theorem lowValue (B : Row α) (w : Row α → ℕ) {x} (l : Disjoint x B) :
    sortW B w x=max (w x) (w (x∪B)) := by simp [sortW,l]
theorem highValue (B : Row α) (ne : B.Nonempty) (w : Row α → ℕ) {x} (l : Disjoint x B) :
    sortW B w (x∪B)=min (w x) (w (x∪B)) := by
  have h := high x B
  have n : ¬Disjoint (x∪B) B := fun d => notBoth ne d h
  simp [sortW,n,h,recover l]
theorem outsideValue (B : Row α) (w : Row α → ℕ) {x} (h : ¬Disjoint x B) (n : ¬B⊆x) :
    sortW B w x=w x := by simp [sortW,h,n]
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
open scoped Classical
variable {α : Type} [DecidableEq α] [Fintype α]
def lowSet (C : Row α) := Finset.univ.filter (fun x : Row α => Disjoint x C)
def overlap (C : Row α) (w : Row α → Nat) := (lowSet C).sum (fun x => min (w x) (w (x∪C)))
def sortedAt (C : Row α) (w : Row α → Nat) := ∀x,Disjoint x C → w (x∪C) ≤ w x
theorem switch (x B C : Row α) : x∪B∪C=x∪C∪B := by ext a;simp;tauto
theorem sameLow (x : Row α) {B C : Row α} (bc : Disjoint B C) : Disjoint (x∪C) B ↔ Disjoint x B := by simp [Finset.disjoint_union_left,bc.symm]
theorem sameHigh (x : Row α) {B C : Row α} (bc : Disjoint B C) : B⊆x∪C ↔ B⊆x := by
  constructor
  · intro h a ha;rcases Finset.mem_union.mp (h ha) with hx|hc
    · exact hx
    · exact (Finset.disjoint_left.mp bc ha hc).elim
  · intro h;exact h.trans Finset.subset_union_left
theorem erasedUnion (x : Row α) {B C : Row α} (bc : Disjoint B C) : (x∪C)\B=x\B∪C := by
  rw [Finset.union_sdiff_distrib,Finset.sdiff_eq_self_of_disjoint bc.symm]
theorem sortsSelf (B : Row α) (ne : B.Nonempty) (w : Row α → Nat) : sortedAt B (sortW B w) := by
  intro x l;rw [highValue _ ne _ l,lowValue _ _ l];omega
theorem keepsSorted {B C : Row α} (bc : Disjoint B C) (w : Row α → Nat) (h : sortedAt C w) :
    sortedAt C (sortW B w) := by
  intro x lc
  have up := h x lc
  by_cases lb : Disjoint x B
  · have up' := h (x∪B) (by simp [Finset.disjoint_union_left,lc,bc])
    rw [lowValue _ _ ((sameLow _ bc).mpr lb),lowValue _ _ lb,switch x C B]
    omega
  by_cases hb : B⊆x
  · have l : Disjoint (x\B) C := Finset.disjoint_of_subset_left Finset.sdiff_subset lc
    have up' := h (x\B) l
    simp only [sortW,sameLow x bc,lb,sameHigh x bc,hb,ite_true,ite_false,erasedUnion x bc]
    omega
  · simpa only [sortW,sameLow x bc,lb,sameHigh x bc,hb,ite_false] using up
theorem overlapSelf (B : Row α) (ne : B.Nonempty) (w : Row α → Nat) : overlap B w=overlap B (sortW B w) := by
  unfold overlap;apply Finset.sum_congr rfl
  intro x hx;have d := (Finset.mem_filter.mp hx).2
  rw [lowValue _ _ d,highValue _ ne _ d];omega
theorem overlapGrows {B C : Row α} (ne : B.Nonempty) (bc : Disjoint B C) (w : Row α → Nat) :
    overlap C w ≤ overlap C (sortW B w) := by
  apply pairCompare (lowSet C) B ne
  · intro x _;simp [lowSet,Finset.disjoint_union_left,bc]
  · intro x _ lb
    have lb' := (sameLow x bc).mpr lb
    simp only [lowValue _ _ lb,lowValue _ _ lb',highValue _ ne _ lb,switch x B C,highValue _ ne _ lb']
    omega
  · intro x _ lb hb
    have lb' : ¬Disjoint (x∪C) B := fun z => lb ((sameLow x bc).mp z)
    have hb' : ¬ B⊆x∪C := fun z => hb ((sameHigh x bc).mp z)
    simp only [outsideValue _ _ lb hb,outsideValue _ _ lb' hb',le_refl]
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
theorem sortMass {color : Fin n → Fin c} (onto : Function.Surjective color) (j) (w : Word n → Nat) :
    zMass color (sortW (block color j) w) = zMass color w := by
  funext z
  let B := block color j
  let S := Finset.univ.filter (fun x => norm color x=z)
  have cl (x : Word n) (l : Disjoint x B) : x∈S ↔ x∪B∈S := by simp [S,B,normPair color j l]
  change S.sum (sortW B w)=S.sum w
  rw [pairsSum S B (blockNe onto j) cl (sortW B w),pairsSum S B (blockNe onto j) cl w]
  congr 1
  · apply Finset.sum_congr rfl;intro x hx;have l := (Finset.mem_filter.mp hx).2
    rw [lowValue _ _ l,highValue _ (blockNe onto j) _ l];dsimp only [B];omega
  · apply Finset.sum_congr rfl;intro x hx;have h := (Finset.mem_filter.mp hx).2
    exact outsideValue _ _ h.1 h.2
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
theorem compress {color : Fin n → Fin c} (onto : Function.Surjective color) (w : Word n → Nat) :
    ∃v : Word n → Nat, zMass color v=zMass color w ∧ (∀j,sortedAt (block color j) v) ∧
      ∀j,overlap (block color j) w ≤ overlap (block color j) v := by
  classical
  have sweep (J : Finset (Fin c)) :
      ∃v : Word n → Nat, zMass color v=zMass color w ∧ (∀ j∈J,sortedAt (block color j) v) ∧
        ∀ j,overlap (block color j) w ≤ overlap (block color j) v := by
    induction J using Finset.induction_on with
    | empty => exact ⟨w,rfl,by simp,fun _ => le_rfl⟩
    | @insert j J nj ih =>
      obtain ⟨v,z,s,g⟩ := ih
      refine ⟨sortW (block color j) v,(sortMass onto j v).trans z,?_,?_⟩
      · intro k h; rcases Finset.mem_insert.mp h with rfl|hk
        · exact sortsSelf _ (blockNe onto _) _
        · exact keepsSorted (blocksApart color (show j ≠ k from fun eq => nj (eq.symm ▸ hk))) _ (s k hk)
      · intro k;apply (g k).trans;by_cases h : j=k
        · subst k;exact (overlapSelf _ (blockNe onto j) _).le
        · exact overlapGrows (blockNe onto _) (blocksApart color h) _
  obtain ⟨v,z,s,g⟩ := sweep Finset.univ;exact ⟨v,z,fun j => s j (Finset.mem_univ _),g⟩
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
theorem highSum {B : Word n} {v : Word n → Nat} (s : sortedAt B v) :
    overlap B v = (lowSet B).sum (fun x => v (x∪B)) := by
  apply Finset.sum_congr rfl;intro x hx;exact min_eq_right (s x (Finset.mem_filter.mp hx).2)
theorem realize (E : Finset (Edge n)) (color : Fin n → Fin c)
    (sorted : ∀e∈E,e.1<e.2) (onto : Function.Surjective color) (part : GraphPriceCalibration.classes E color)
    (M : Word n → Nat) (D : Nat) : (∃w,zMass color w=M ∧ valid E color D w) ↔
    (∀ f g, compare E color f g → D≤distance M f g) ∧
    ∃ v,zMass color v=M ∧ (∀j,sortedAt (block color j) v) ∧
      ∀j,D≤(lowSet (block color j)).sum (fun x => v (x∪block color j)) := by
  constructor
  · rintro ⟨w,hm,hv⟩
    obtain ⟨axes,cmp⟩ := (exactCriterion E color sorted onto part w D).mp hv
    obtain ⟨v,eq,sv,up⟩ := compress onto w
    rw [hm] at cmp
    refine ⟨cmp,v,eq.trans hm,sv,?_⟩
    intro j;rw [←highSum (sv j)];exact (axes j).trans (up j)
  · rintro ⟨cmp,v,hm,sv,hv⟩
    refine ⟨v,hm,(exactCriterion E color sorted onto part v D).mpr ⟨?_,?_⟩⟩
    · intro j;rw [highSum (sv j)];exact hv j
    · rwa [hm]
end PEqualNP.Outside.L_meta_59369_aux.B

namespace PEqualNP.Outside.L_meta_59369_aux.B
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
end PEqualNP.Outside.L_meta_59369_aux.B
namespace PEqualNP.Outside.L_meta_59369_aux
open PEqualNP PEqualNP.Outside.L_meta_59369_aux.B in
theorem base : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  let sorted := fun w : W → Nat => ∀ j, ∀ x ∈ low j, w (x ∪ comp j) ≤ w x
  (∀ (w : W → Nat) (D : Nat), valid D w ↔
    (∀ j, D ≤ overlap w j) ∧ ∀ f g, comparable f g → D ≤ dist (canonMass w) f g) ∧
  (∀ w : W → Nat, ∃ v : W → Nat, canonMass v = canonMass w ∧ sorted v ∧
    ∀ j, overlap w j ≤ overlap v j) ∧
  ∀ (M : W → Nat) (D : Nat), (∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
    (∀ f g, comparable f g → D ≤ dist M f g) ∧
    ∃ v : W → Nat, canonMass v = M ∧ sorted v ∧
      ∀ j, D ≤ (low j).sum (fun x => v (x ∪ comp j)) := by
  classical
  intro n c E color edges onto part
  intro W' bit' neg' same' raw' need' keeps' valid' comp' norm' delta' mass' comparable' dist' low' overlap' sorted'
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
  have normEq (x) : norm' x=norm color x := by ext i;simp only [norm',L_meta_59369_aux.B.norm,compEq,Finset.mem_filter]
  have massEq (w) : mass' w=zMass color w := by funext z;simp only [mass',zMass,normEq,normFilter,W',Word,Row,anyUniverse]
  have deltaEq (f) : delta' f=delta color f := by funext j;simp only [delta',delta,val,compEq]
  have cmpEq (f g) : comparable' f g ↔ compare E color f g := by
    simp only [comparable',L_meta_59369_aux.B.compare,reqEq,rawEq,deltaEq]
  have lowEq (j) : low' j=lowSet (block color j) := by
    ext x;simp only [low',lowSet,compEq,Finset.mem_filter]
  have overlapEq (w) (j) : overlap' w j=overlap (block color j) w := by
    simp only [overlap',overlap,lowEq,compEq,W',Word,Row,anyUnion]
  have sortEq (v) : sorted' v ↔ ∀j,sortedAt (block color j) v := by
    simp only [sorted',sortedAt,low',compEq,Finset.mem_filter,Finset.mem_univ,true_and,W',Word,Row,anyUnion]
  have distEq (w f g) : dist' w f g=distance w f g := by simp only [dist',distance,normFilter,W',Word,Row,anyUniverse]
  have validEq (D w) : valid' D w ↔ valid E color D w := by
    simp only [valid',valid,keepEq,normFilter,W',Word,Row,anyUniverse]
  refine ⟨?_,?_,?_⟩
  · intro w D;simpa only [validEq,overlapEq,cmpEq,distEq,massEq] using exactCriterion E color edges onto part w D
  · intro w;simpa only [massEq,sortEq,overlapEq] using compress onto w
  · intro M D;simpa only [validEq,massEq,cmpEq,distEq,sortEq,lowEq,compEq,W',Word,Row,anyUnion] using realize E color edges onto part M D
end PEqualNP.Outside.L_meta_59369_aux

namespace PEqualNP.Outside.L_meta_59369_aux

def ps {ι : Type} [DecidableEq ι] (T : Finset ι) (w : Finset ι → ℕ) (a : ι) : ℕ :=
  ∑ u ∈ (T.erase a).powerset, min (w u) (w (insert a u))
def sub {ι : Type} [DecidableEq ι] (R u0 : Finset ι) (v : ℕ) (u : Finset ι) : ℕ :=
  if u0 ⊆ u ∧ u ⊆ u0 ∪ R then v else 0

def eT {ι : Type} [DecidableEq ι] (T : Finset ι) (w : Finset ι → ℕ) : ℕ := ∑ a ∈ T, ps T w a
def tot {ι : Type} [DecidableEq ι] (T : Finset ι) (w : Finset ι → ℕ) : ℕ := ∑ u ∈ T.powerset, w u

theorem entS (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    a * Real.log a + b * Real.log b + 2 * a * Real.log 2 < (a + b) * Real.log (a + b) := by
  have hb : 0 < b := ha.trans hab
  have hs : 0 < a + b := by linarith
  have hp0 : 0 < a / (a + b) := div_pos ha hs
  have hp1 : 2 * (a / (a + b)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hs]; linarith
  have hc := Real.strictConcave_binEntropy.2 (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (2⁻¹:ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩) (by norm_num : (0:ℝ) ≠ 2⁻¹)
    (show 0 < 1 - 2 * (a / (a + b)) by linarith) (show 0 < 2 * (a / (a + b)) by linarith)
    (by ring : 1 - 2 * (a / (a + b)) + 2 * (a / (a + b)) = 1)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero, zero_add] at hc
  have e0 : 2 * (a / (a + b)) * 2⁻¹ = a / (a + b) := by ring
  rw [e0] at hc
  unfold Real.binEntropy at hc
  have e1 : (a / (a + b))⁻¹ = (a + b) / a := by rw [inv_div]
  have e2 : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [e2, e1, inv_div, Real.log_div hs.ne' ha.ne', Real.log_div hs.ne' hb.ne'] at hc
  have k := mul_lt_mul_of_pos_left hc hs
  have f1 : (a + b) * (2 * (a / (a + b)) * Real.log 2) = 2 * a * Real.log 2 := by
    field_simp
  have f2 : (a + b) * (a / (a + b) * (Real.log (a + b) - Real.log a) +
      b / (a + b) * (Real.log (a + b) - Real.log b)) =
      a * (Real.log (a + b) - Real.log a) + b * (Real.log (a + b) - Real.log b) := by
    field_simp
  rw [f1, f2] at k
  linarith

theorem mixc (a b : ℕ) :
    (a:ℝ) * Real.log a + b * Real.log b + 2 * ((min a b : ℕ) : ℝ) * Real.log 2 ≤
      ((a:ℝ) + b) * Real.log ((a:ℝ) + b) ∧
    (0 < a → 0 < b → a ≠ b →
    (a:ℝ) * Real.log a + b * Real.log b + 2 * ((min a b : ℕ) : ℝ) * Real.log 2 <
      ((a:ℝ) + b) * Real.log ((a:ℝ) + b)) := by
  have strict : 0 < a → 0 < b → a ≠ b →
      (a:ℝ) * Real.log a + b * Real.log b + 2 * ((min a b : ℕ) : ℝ) * Real.log 2 <
      ((a:ℝ) + b) * Real.log ((a:ℝ) + b) := by
    intro ha hb hne
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le]
      exact entS a b (by exact_mod_cast ha) (by exact_mod_cast h)
    · rw [min_eq_right h.le]
      have := entS b a (by exact_mod_cast hb) (by exact_mod_cast h)
      rw [add_comm (b:ℝ) a] at this
      linarith
  refine ⟨?_, strict⟩
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  by_cases hne : a = b
  · subst hne
    rw [min_self]
    have : (a:ℝ) + a = 2 * a := by ring
    rw [this, Real.log_mul (by norm_num) (by exact_mod_cast ha.ne')]
    exact le_of_eq (by ring)
  · exact (strict ha hb hne).le

variable {ι : Type} [DecidableEq ι]

theorem ps_other {T : Finset ι} {b a : ι} (hb : b ∉ T) (ha : a ∈ T) (w : Finset ι → ℕ) :
    ps (insert b T) w a = ps T w a + ps T (fun u => w (insert b u)) a := by
  have hab : b ≠ a := fun e => hb (e ▸ ha)
  unfold ps
  rw [Finset.erase_insert_of_ne hab,
    Finset.sum_powerset_insert (fun h => hb (Finset.mem_of_mem_erase h))]
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  show _ = min (w (insert b u)) (w (insert b (insert a u)))
  rw [Finset.insert_comm a b u]

theorem ps_self {T : Finset ι} {b : ι} (hb : b ∉ T) (w : Finset ι → ℕ) :
    ps (insert b T) w b = ∑ u ∈ T.powerset, min (w u) (w (insert b u)) := by
  unfold ps; rw [Finset.erase_insert hb]

theorem eT_insert {T : Finset ι} {b : ι} (hb : b ∉ T) (w : Finset ι → ℕ) :
    eT (insert b T) w = eT T w + eT T (fun u => w (insert b u)) +
      ∑ u ∈ T.powerset, min (w u) (w (insert b u)) := by
  unfold eT
  rw [Finset.sum_insert hb, ps_self hb, Finset.sum_congr rfl (fun a ha => ps_other hb ha w),
    Finset.sum_add_distrib]
  ring

theorem tot_insert {T : Finset ι} {b : ι} (hb : b ∉ T) (w : Finset ι → ℕ) :
    tot (insert b T) w = tot T w + tot T (fun u => w (insert b u)) := by
  unfold tot; exact Finset.sum_powerset_insert hb w

theorem cross_le (T : Finset ι) (b : ι) (w : Finset ι → ℕ) :
    ∑ u ∈ T.powerset, min (w u) (w (insert b u)) ≤ min (tot T w) (tot T (fun u => w (insert b u))) :=
  le_min (Finset.sum_le_sum fun u _ => min_le_left _ _) (Finset.sum_le_sum fun u _ => min_le_right _ _)

theorem entA (T : Finset ι) : ∀ w : Finset ι → ℕ,
    2 * (eT T w : ℝ) * Real.log 2 ≤ (tot T w : ℝ) * Real.log (tot T w) := by
  induction T using Finset.induction_on with
  | empty =>
    intro w
    simp only [eT, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  | insert b T hb ih =>
    intro w
    rw [eT_insert hb, tot_insert hb]
    have A0 := ih w
    have A1 := ih (fun u => w (insert b u))
    have M := (mixc (tot T w) (tot T (fun u => w (insert b u)))).1
    have hX := cross_le T b w
    have hXR : ((∑ u ∈ T.powerset, min (w u) (w (insert b u)) : ℕ) : ℝ) * Real.log 2 ≤
        ((min (tot T w) (tot T (fun u => w (insert b u))) : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hX) (Real.log_nonneg (by norm_num))
    simp only [Nat.cast_add]
    linarith

theorem chain (E0 E1 X N0 N1 m : ℕ)
    (A0 : 2 * (E0 : ℝ) * Real.log 2 ≤ (N0 : ℝ) * Real.log N0)
    (A1 : 2 * (E1 : ℝ) * Real.log 2 ≤ (N1 : ℝ) * Real.log N1)
    (hX : X ≤ min N0 N1) (ht : N0 + N1 = 2 ^ m) (he : 2 * (E0 + E1 + X) = m * 2 ^ m) :
    (N0 = 2 ^ m ∧ N1 = 0 ∧ 2 * E0 = m * 2 ^ m) ∨ (N0 = 0 ∧ N1 = 2 ^ m ∧ 2 * E1 = m * 2 ^ m) ∨
    (∃ m', m = m' + 1 ∧ N0 = 2 ^ m' ∧ N1 = 2 ^ m' ∧ X = 2 ^ m' ∧ 2 * E0 = m' * 2 ^ m') := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have M := mixc N0 N1
  have hXR : (X : ℝ) * Real.log 2 ≤ ((min N0 N1 : ℕ) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hX) l2.le
  have heR : 2 * ((E0 : ℝ) + E1 + X) * Real.log 2 = m * 2 ^ m * Real.log 2 := by
    have : (2 * ((E0 : ℝ) + E1 + X)) = m * 2 ^ m := by exact_mod_cast he
    rw [this]
  have htR : (N0 : ℝ) + N1 = 2 ^ m := by exact_mod_cast ht
  have hlog : ((N0 : ℝ) + N1) * Real.log ((N0 : ℝ) + N1) = m * 2 ^ m * Real.log 2 := by
    rw [htR, Real.log_pow]; ring
  have eA0 : 2 * (E0 : ℝ) * Real.log 2 = (N0 : ℝ) * Real.log N0 := by linarith [M.1]
  have eA1 : 2 * (E1 : ℝ) * Real.log 2 = (N1 : ℝ) * Real.log N1 := by linarith [M.1]
  have eX : (X : ℝ) * Real.log 2 = ((min N0 N1 : ℕ) : ℝ) * Real.log 2 := by linarith [M.1]
  have hXe : X = min N0 N1 := by exact_mod_cast mul_right_cancel₀ l2.ne' eX
  have cancel : ∀ (e k : ℕ), 2 * (e : ℝ) * Real.log 2 = ((2 ^ k : ℕ) : ℝ) * Real.log ((2 ^ k : ℕ) : ℝ) →
      2 * e = k * 2 ^ k := by
    intro e k h
    push_cast at h
    rw [Real.log_pow] at h
    have : (2 * (e:ℝ)) = k * 2 ^ k := by
      apply mul_right_cancel₀ l2.ne'
      linarith
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos N1 with h1 | h1
  · left
    have h0 : N0 = 2 ^ m := by omega
    refine ⟨h0, h1, cancel E0 m ?_⟩
    rw [← h0]; exact eA0
  rcases Nat.eq_zero_or_pos N0 with h0 | h0
  · right; left
    have h1' : N1 = 2 ^ m := by omega
    exact ⟨h0, h1', cancel E1 m (by rw [← h1']; exact eA1)⟩
  right; right
  have hne : N0 = N1 := by
    by_contra hne
    have := M.2 h0 h1 hne
    linarith
  rcases m with _ | m'
  · rw [pow_zero] at ht; omega
  · rw [pow_succ] at ht
    have hN0 : N0 = 2 ^ m' := by omega
    refine ⟨m', rfl, hN0, by omega, ?_, cancel E0 m' (by rw [← hN0]; exact eA0)⟩
    rw [hXe, ← hne, min_self, hN0]

theorem split_sub {T : Finset ι} {b : ι} (hb : b ∉ T) {u : Finset ι} (hu : u ⊆ insert b T) :
    u ⊆ T ∨ ∃ t ⊆ T, b ∉ t ∧ u = insert b t := by
  by_cases hbu : b ∈ u
  · right
    refine ⟨u.erase b, fun x hx => ?_, Finset.notMem_erase b u, (Finset.insert_erase hbu).symm⟩
    have hx' := Finset.mem_erase.mp hx
    rcases Finset.mem_insert.mp (hu hx'.2) with e | e
    · exact absurd e hx'.1
    · exact e
  · left
    intro x hx
    rcases Finset.mem_insert.mp (hu hx) with e | e
    · exact absurd (e ▸ hx) hbu
    · exact e

theorem s1 {R u0 t : Finset ι} {b : ι} (hR : b ∉ R) (hu : b ∉ u0) (v : ℕ) :
    sub R u0 v (insert b t) = 0 := by
  unfold sub
  rw [if_neg]
  rintro ⟨_, h⟩
  rcases Finset.mem_union.mp (h (Finset.mem_insert_self b t)) with h' | h'
  · exact hu h'
  · exact hR h'

theorem s2 {R u0 t : Finset ι} {b : ι} (ht : b ∉ t) (v : ℕ) :
    sub (insert b R) u0 v t = sub R u0 v t := by
  unfold sub
  refine if_congr ⟨fun h => ⟨h.1, fun x hx => ?_⟩, fun h => ⟨h.1, fun x hx => ?_⟩⟩ rfl rfl
  · have := h.2 hx
    rcases Finset.mem_union.mp this with e | e
    · exact Finset.mem_union_left _ e
    · rcases Finset.mem_insert.mp e with e | e
      · exact absurd (e ▸ hx) ht
      · exact Finset.mem_union_right _ e
  · rcases Finset.mem_union.mp (h.2 hx) with e | e
    · exact Finset.mem_union_left _ e
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem e)

theorem s3 {R u0 t : Finset ι} {b : ι} (hu : b ∉ u0) (ht : b ∉ t) (v : ℕ) :
    sub (insert b R) u0 v (insert b t) = sub R u0 v t := by
  unfold sub
  refine if_congr ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩ rfl rfl
  · rcases Finset.mem_insert.mp (h.1 hx) with e | e
    · exact absurd (e ▸ hx) hu
    · exact e
  · rcases Finset.mem_union.mp (h.2 (Finset.mem_insert_of_mem hx)) with e | e
    · exact Finset.mem_union_left _ e
    · rcases Finset.mem_insert.mp e with e | e
      · exact absurd (e ▸ hx) ht
      · exact Finset.mem_union_right _ e
  · exact Finset.mem_insert_of_mem (h.1 hx)
  · rcases Finset.mem_insert.mp hx with e | e
    · exact Finset.mem_union_right _ (e ▸ Finset.mem_insert_self b R)
    · rcases Finset.mem_union.mp (h.2 e) with e' | e'
      · exact Finset.mem_union_left _ e'
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem e')

theorem s4 {R u0 t : Finset ι} {b : ι} (ht : b ∉ t) (v : ℕ) :
    sub R (insert b u0) v t = 0 := by
  unfold sub
  rw [if_neg]
  rintro ⟨h, _⟩
  exact ht (h (Finset.mem_insert_self b u0))

theorem s5 {R u0 t : Finset ι} {b : ι} (hu : b ∉ u0) (ht : b ∉ t) (v : ℕ) :
    sub R (insert b u0) v (insert b t) = sub R u0 v t := by
  unfold sub
  refine if_congr ⟨fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩, fun h => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩ rfl rfl
  · rcases Finset.mem_insert.mp (h.1 (Finset.mem_insert_of_mem hx)) with e | e
    · exact absurd (e ▸ hx) hu
    · exact e
  · rcases Finset.mem_union.mp (h.2 (Finset.mem_insert_of_mem hx)) with e | e
    · rcases Finset.mem_insert.mp e with e | e
      · exact absurd (e ▸ hx) ht
      · exact Finset.mem_union_left _ e
    · exact Finset.mem_union_right _ e
  · rcases Finset.mem_insert.mp hx with e | e
    · exact e ▸ Finset.mem_insert_self b t
    · exact Finset.mem_insert_of_mem (h.1 e)
  · rcases Finset.mem_insert.mp hx with e | e
    · exact Finset.mem_union_left _ (e ▸ Finset.mem_insert_self b u0)
    · rcases Finset.mem_union.mp (h.2 e) with e' | e'
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem e')
      · exact Finset.mem_union_right _ e'

theorem isoB (T : Finset ι) : ∀ (m : ℕ) (w : Finset ι → ℕ),
    tot T w = 2 ^ m → 2 * eT T w = m * 2 ^ m →
    ∃ R ⊆ T, R.card = m ∧ ∃ u0 ⊆ T \ R, ∀ u ⊆ T, w u = sub R u0 1 u := by
  induction T using Finset.induction_on with
  | empty =>
    intro m w ht he
    simp only [eT, Finset.sum_empty, mul_zero] at he
    have hm : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · exact h
      · exfalso
        have := Nat.mul_pos h (pow_pos (by norm_num : (0:ℕ) < 2) m)
        omega
    subst hm
    refine ⟨∅, Finset.empty_subset _, rfl, ∅, Finset.empty_subset _, fun u hu => ?_⟩
    rw [Finset.subset_empty.mp hu]
    simp only [tot, Finset.powerset_empty, Finset.sum_singleton, pow_zero] at ht
    simp [sub, ht]
  | insert b T hb ih =>
    intro m w ht he
    rw [tot_insert hb] at ht
    rw [eT_insert hb] at he
    rcases chain _ _ _ _ _ m (entA T w) (entA T (fun u => w (insert b u))) (cross_le T b w) ht he with
      ⟨h0, h1, hE⟩ | ⟨h0, h1, hE⟩ | ⟨m', rfl, h0, h1, hX, hE⟩
    · obtain ⟨R, hRT, hRc, u0, hu0, hw⟩ := ih m w h0 hE
      have hbR : b ∉ R := fun h => hb (hRT h)
      have hbu : b ∉ u0 := fun h => hb (Finset.mem_sdiff.mp (hu0 h)).1
      have z1 : ∀ t ∈ T.powerset, w (insert b t) = 0 := by
        unfold tot at h1; exact Finset.sum_eq_zero_iff.mp h1
      refine ⟨R, hRT.trans (Finset.subset_insert _ _), hRc, u0,
        hu0.trans (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl R)), fun u hu => ?_⟩
      rcases split_sub hb hu with hu' | ⟨t, ht', _, rfl⟩
      · exact hw u hu'
      · rw [z1 t (Finset.mem_powerset.mpr ht'), s1 hbR hbu]
    · obtain ⟨R, hRT, hRc, u0, hu0, hw⟩ := ih m (fun u => w (insert b u)) h1 hE
      have hbR : b ∉ R := fun h => hb (hRT h)
      have hbu : b ∉ u0 := fun h => hb (Finset.mem_sdiff.mp (hu0 h)).1
      have z0 : ∀ t ∈ T.powerset, w t = 0 := by
        unfold tot at h0; exact Finset.sum_eq_zero_iff.mp h0
      refine ⟨R, hRT.trans (Finset.subset_insert _ _), hRc, insert b u0, fun x hx => ?_, fun u hu => ?_⟩
      · rcases Finset.mem_insert.mp hx with e | e
        · subst e; exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, hbR⟩
        · exact (Finset.sdiff_subset_sdiff (Finset.subset_insert _ _) (le_refl R)) (hu0 e)
      · rcases split_sub hb hu with hu' | ⟨t, ht', hbt, rfl⟩
        · have hbu' : b ∉ u := fun h => hb (hu' h)
          rw [z0 u (Finset.mem_powerset.mpr hu'), s4 hbu']
        · rw [s5 hbu hbt]; exact hw t ht'
    · obtain ⟨R, hRT, hRc, u0, hu0, hw⟩ := ih m' w h0 hE
      have hbR : b ∉ R := fun h => hb (hRT h)
      have hbu : b ∉ u0 := fun h => hb (Finset.mem_sdiff.mp (hu0 h)).1
      have hmin : ∀ u ∈ T.powerset, min (w u) (w (insert b u)) = w u :=
        (Finset.sum_eq_sum_iff_of_le (fun u _ => min_le_left _ _)).mp (hX.trans h0.symm)
      have hle : ∀ u ∈ T.powerset, w u ≤ w (insert b u) := fun u hu => by
        have := hmin u hu; rw [min_eq_left_iff] at this; exact this
      have heq : ∀ u ∈ T.powerset, w u = w (insert b u) :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (show tot T w = tot T (fun u => w (insert b u)) by
          rw [h0, h1])
      refine ⟨insert b R, Finset.insert_subset_insert b hRT, ?_, u0, fun x hx => ?_, fun u hu => ?_⟩
      · rw [Finset.card_insert_of_notMem hbR, hRc]
      · have hx' := Finset.mem_sdiff.mp (hu0 hx)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hx'.1, fun h => ?_⟩
        rcases Finset.mem_insert.mp h with e | e
        · exact hbu (e ▸ hx)
        · exact hx'.2 e
      · rcases split_sub hb hu with hu' | ⟨t, ht', hbt, rfl⟩
        · have hbu' : b ∉ u := fun h => hb (hu' h)
          rw [s2 hbu']; exact hw u hu'
        · rw [s3 hbu hbt, ← heq t (Finset.mem_powerset.mpr ht')]; exact hw t ht'

theorem two_min (x y : ℕ) : 2 * min x y ≤ x + y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

theorem dir {T : Finset ι} {a : ι} (ha : a ∈ T) (w : Finset ι → ℕ) :
    tot T w = ∑ u ∈ (T.erase a).powerset, (w u + w (insert a u)) := by
  unfold tot
  rw [show T.powerset = (insert a (T.erase a)).powerset by rw [Finset.insert_erase ha],
    Finset.sum_powerset_insert (Finset.notMem_erase a T), ← Finset.sum_add_distrib]

theorem dir_le {T : Finset ι} {a : ι} (ha : a ∈ T) (w : Finset ι → ℕ) : 2 * ps T w a ≤ tot T w := by
  rw [dir ha, ps, Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _ => two_min _ _)

theorem dir_eq {T : Finset ι} {a : ι} (ha : a ∈ T) (w : Finset ι → ℕ) (h : 2 * ps T w a = tot T w) :
    ∀ u ⊆ T.erase a, w u = w (insert a u) := by
  rw [dir ha, ps, Finset.mul_sum] at h
  have := (Finset.sum_eq_sum_iff_of_le (fun u _ => two_min (w u) (w (insert a u)))).mp h
  intro u hu
  have := this u (Finset.mem_powerset.mpr hu)
  rcases le_total (w u) (w (insert a u)) with h' | h'
  · rw [min_eq_left h'] at this; omega
  · rw [min_eq_right h'] at this; omega

theorem iso_m (T : Finset ι) (m : ℕ) (w : Finset ι → ℕ) (h : ∑ u ∈ T.powerset, w u = 2^m) :
    2 * eT T w ≤ m * 2^m := by
  have A := entA T w
  have ht : (tot T w : ℝ) = 2 ^ m := by exact_mod_cast h
  rw [ht, Real.log_pow] at A
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : (2 * (eT T w : ℝ)) ≤ m * 2 ^ m := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_right hc l2
    linarith
  exact_mod_cast this

theorem iso_le {ι : Type} [DecidableEq ι] (T : Finset ι) (m : ℕ) (w : Finset ι → ℕ)
  (h : ∑ u ∈ T.powerset, w u = 2^m) : 2 * ∑ a ∈ T, ps T w a ≤ min m T.card * 2^m := by
  have hC : 2 * ∑ a ∈ T, ps T w a ≤ T.card * 2^m := by
    rw [Finset.mul_sum]
    calc ∑ a ∈ T, 2 * ps T w a ≤ ∑ a ∈ T, 2^m :=
          Finset.sum_le_sum (fun a ha => (dir_le ha w).trans (le_of_eq h))
      _ = T.card * 2^m := by rw [Finset.sum_const, smul_eq_mul]
  have hA : 2 * ∑ a ∈ T, ps T w a ≤ m * 2^m := iso_m T m w h
  rcases le_total m T.card with hm | hm
  · rw [min_eq_left hm]; exact hA
  · rw [min_eq_right hm]; exact hC

theorem iso_eq {ι : Type} [DecidableEq ι] (T : Finset ι) (m : ℕ) (w : Finset ι → ℕ)
  (h : ∑ u ∈ T.powerset, w u = 2^m) (he : 2 * ∑ a ∈ T, ps T w a = min m T.card * 2^m) :
  ∃ R ⊆ T, R.card = min m T.card ∧ ∃ u0 ⊆ T \ R, ∀ u ⊆ T, w u = sub R u0 (2^(m - R.card)) u := by
  rcases le_total m T.card with hm | hm
  · rw [min_eq_left hm] at he ⊢
    obtain ⟨R, hRT, hRc, u0, hu0, hw⟩ := isoB T m w h he
    refine ⟨R, hRT, hRc, u0, hu0, fun u hu => ?_⟩
    rw [hRc, Nat.sub_self, pow_zero]; exact hw u hu
  · rw [min_eq_right hm] at he ⊢
    have each : ∀ a ∈ T, 2 * ps T w a = 2 ^ m :=
      (Finset.sum_eq_sum_iff_of_le (s := T) (f := fun a => 2 * ps T w a) (g := fun _ => 2 ^ m)
        (fun a ha => (dir_le ha w).trans (le_of_eq h))).mp
        (by rw [← Finset.mul_sum, he, Finset.sum_const, smul_eq_mul])
    have flip : ∀ a ∈ T, ∀ u ⊆ T.erase a, w u = w (insert a u) :=
      fun a ha => dir_eq ha w ((each a ha).trans h.symm)
    have const : ∀ u ⊆ T, w u = w ∅ := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; rfl
      | insert a u hau ihu =>
        intro hsub
        have haT : a ∈ T := hsub (Finset.mem_insert_self a u)
        have huT : u ⊆ T := (Finset.subset_insert a u).trans hsub
        have hue : u ⊆ T.erase a := fun x hx => Finset.mem_erase.mpr ⟨fun e => hau (e ▸ hx), huT hx⟩
        rw [← flip a haT u hue, ihu huT]
    have tot_eq : w ∅ * 2 ^ T.card = 2 ^ m := by
      rw [← h, Finset.sum_congr rfl (fun u hu => const u (Finset.mem_powerset.mp hu)),
        Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_comm]
    have hv : w ∅ = 2 ^ (m - T.card) := by
      have : 2 ^ m = 2 ^ (m - T.card) * 2 ^ T.card := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [this] at tot_eq
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) tot_eq
    refine ⟨T, subset_rfl, rfl, ∅, Finset.empty_subset _, fun u hu => ?_⟩
    rw [const u hu, hv]
    unfold sub
    rw [if_pos ⟨Finset.empty_subset _, by simpa using hu⟩]

theorem sub_tot {ι : Type} [DecidableEq ι] (T R u0 : Finset ι) (v : ℕ) (hR : R ⊆ T) (hu : u0 ⊆ T \ R) :
  ∑ u ∈ T.powerset, sub R u0 v u = v * 2^R.card := by
  have hd : Disjoint u0 R := Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
  unfold sub
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  have e : T.powerset.filter (fun u => u0 ⊆ u ∧ u ⊆ u0 ∪ R) = R.powerset.image (fun S => u0 ∪ S) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨-, h1, h2⟩
      refine ⟨u \ u0, fun x hx => ?_, Finset.union_sdiff_of_subset h1⟩
      rw [Finset.mem_sdiff] at hx
      rcases Finset.mem_union.mp (h2 hx.1) with h | h
      · exact absurd h hx.2
      · exact h
    · rintro ⟨S, hS, rfl⟩
      exact ⟨Finset.union_subset (hu.trans Finset.sdiff_subset) (hS.trans hR),
        Finset.subset_union_left, Finset.union_subset_union le_rfl hS⟩
  rw [e, Finset.card_image_of_injOn, Finset.card_powerset]
  intro S hS S' hS' h
  have hS0 : Disjoint u0 S := hd.mono_right (Finset.mem_powerset.mp (Finset.mem_coe.mp hS))
  have hS0' : Disjoint u0 S' := hd.mono_right (Finset.mem_powerset.mp (Finset.mem_coe.mp hS'))
  simp only at h
  calc S = (u0 ∪ S) \ u0 := (Finset.union_sdiff_cancel_left hS0).symm
    _ = (u0 ∪ S') \ u0 := by rw [h]
    _ = S' := Finset.union_sdiff_cancel_left hS0'

theorem min_ite (p q : Prop) [Decidable p] [Decidable q] (v : ℕ) :
    min (if p then v else 0) (if q then v else 0) = if p ∧ q then v else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem sub_ps {ι : Type} [DecidableEq ι] (T R u0 : Finset ι) (v : ℕ) (hR : R ⊆ T) (hu : u0 ⊆ T \ R) (a : ι) (ha : a ∈ T) :
  ps T (sub R u0 v) a = if a ∈ R then v * 2^(R.card - 1) else 0 := by
  have hd : Disjoint u0 R := Finset.disjoint_of_subset_left hu Finset.sdiff_disjoint
  unfold ps
  split_ifs with haR
  · have hau0 : a ∉ u0 := fun h' => Finset.disjoint_left.mp hd h' haR
    have key : ∀ u ∈ (T.erase a).powerset,
        min (sub R u0 v u) (sub R u0 v (insert a u)) = sub (R.erase a) u0 v u := by
      intro u hu'
      have hau : a ∉ u := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hu' h)).1 rfl
      unfold sub
      rw [min_ite]
      refine if_congr ⟨fun h => ⟨h.1.1, fun x hx => ?_⟩, fun h => ⟨⟨h.1, ?_⟩, ?_, ?_⟩⟩ rfl rfl
      · rcases Finset.mem_union.mp (h.1.2 hx) with e | e
        · exact Finset.mem_union_left _ e
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun e' => hau (e' ▸ hx), e⟩)
      · exact h.2.trans (Finset.union_subset_union le_rfl (Finset.erase_subset a R))
      · exact h.1.trans (Finset.subset_insert a u)
      · exact Finset.insert_subset (Finset.mem_union_right _ haR)
          (h.2.trans (Finset.union_subset_union le_rfl (Finset.erase_subset a R)))
    rw [Finset.sum_congr rfl key, sub_tot (T.erase a) (R.erase a) u0 v (Finset.erase_subset_erase a hR) ?_,
      Finset.card_erase_of_mem haR]
    intro x hx
    have := Finset.mem_sdiff.mp (hu hx)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hau0 (e ▸ hx), this.1⟩,
      fun h => this.2 (Finset.mem_of_mem_erase h)⟩
  · apply Finset.sum_eq_zero
    intro u hu'
    have hau : a ∉ u := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hu' h)).1 rfl
    unfold sub
    rw [min_ite, if_neg]
    rintro ⟨⟨h1, _⟩, _, h4⟩
    rcases Finset.mem_union.mp (h4 (Finset.mem_insert_self a u)) with h | h
    · exact hau (h1 h)
    · exact haR h

theorem ps_congr {T : Finset ι} {f g : Finset ι → ℕ} (h : ∀ u ⊆ T, f u = g u) {a : ι} (ha : a ∈ T) :
    ps T f a = ps T g a := by
  unfold ps
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u ⊆ T := (Finset.mem_powerset.mp hu).trans (Finset.erase_subset a T)
  rw [h u hu', h (insert a u) (Finset.insert_subset ha hu')]

theorem sub_inj {ι : Type} [DecidableEq ι] (T R u0 R' u0' : Finset ι) (v : ℕ) (hR : R ⊆ T) (hu : u0 ⊆ T \ R)
  (hR' : R' ⊆ T) (hu' : u0' ⊆ T \ R') (hv : 0 < v) (h : ∀ u ⊆ T, sub R u0 v u = sub R' u0' v u) : R = R' ∧ u0 = u0' := by
  have pos : ∀ k : ℕ, v * 2 ^ k ≠ 0 := fun k => (Nat.mul_pos hv (pow_pos (by norm_num) k)).ne'
  have hRR : R = R' := by
    ext a
    constructor
    · intro haR
      have haT := hR haR
      have e := ps_congr h haT
      rw [sub_ps T R u0 v hR hu a haT, sub_ps T R' u0' v hR' hu' a haT, if_pos haR] at e
      by_contra hn
      rw [if_neg hn] at e
      exact pos _ e
    · intro haR
      have haT := hR' haR
      have e := ps_congr h haT
      rw [sub_ps T R u0 v hR hu a haT, sub_ps T R' u0' v hR' hu' a haT, if_pos haR] at e
      by_contra hn
      rw [if_neg hn] at e
      exact pos _ e.symm
  refine ⟨hRR, ?_⟩
  subst hRR
  have u0T : u0 ⊆ T := hu.trans Finset.sdiff_subset
  have u0T' : u0' ⊆ T := hu'.trans Finset.sdiff_subset
  have s0 : sub R u0 v u0 = v := by unfold sub; rw [if_pos ⟨le_rfl, Finset.subset_union_left⟩]
  have s0' : sub R u0' v u0' = v := by unfold sub; rw [if_pos ⟨le_rfl, Finset.subset_union_left⟩]
  have a1 : sub R u0 v u0' ≠ 0 := by rw [h u0' u0T', s0']; exact hv.ne'
  have a2 : sub R u0' v u0 ≠ 0 := by rw [← h u0 u0T, s0]; exact hv.ne'
  apply Finset.Subset.antisymm
  · by_contra hc
    apply a1
    unfold sub
    rw [if_neg (fun hh => hc hh.1)]
  · by_contra hc
    apply a2
    unfold sub
    rw [if_neg (fun hh => hc hh.1)]

end PEqualNP.Outside.L_meta_59369_aux

namespace PEqualNP.Outside.L_meta_59369_aux

open Classical

noncomputable section

def arc {Z : Type} (c k : ℕ) (ax : Z → Finset (Fin c)) (r : Z → ℕ) :
    (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) →
    ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) → Prop :=
  fun a b => Sum.elim (fun x : Sigma (fun z : Z => Fin (r z)) =>
      Sum.elim (fun _ : Fin c × Fin k => False) (fun e : {e : Z × Fin c // e.2 ∈ ax e.1} => e.val.1 = x.1) b)
    (fun e : {e : Z × Fin c // e.2 ∈ ax e.1} =>
      Sum.elim (fun y : Fin c × Fin k => e.val.2 = y.1) (fun g : {e : Z × Fin c // e.2 ∈ ax e.1} => e = g) b) a

section PM

variable {Z : Type} [Fintype Z] [DecidableEq Z] {c k : ℕ} {ax : Z → Finset (Fin c)} {r : Z → ℕ}

def rowsOf (φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1})) (z : Z) : Finset (Fin c) :=
  Finset.univ.filter (fun j => ∃ h : j ∈ ax z, ∃ y, φ (Sum.inr ⟨(z, j), h⟩) = Sum.inl y)

abbrev Dat (r : Z → ℕ) (k : ℕ) (ρ : Z → Finset (Fin c)) :=
  (∀ z, Fin (r z) ≃ {j // j ∈ ρ z}) × (∀ j : Fin c, {z // j ∈ ρ z} ≃ Fin k)

def bF (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) (d : Dat r k ρ) :
    (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) →
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1})
  | Sum.inl x => Sum.inr ⟨(x.1, (d.1 x.1 x.2).1), hρ x.1 (d.1 x.1 x.2).2⟩
  | Sum.inr e => if h : e.1.2 ∈ ρ e.1.1 then Sum.inl (e.1.2, d.2 e.1.2 ⟨e.1.1, h⟩) else Sum.inr e

def bG (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) (d : Dat r k ρ) :
    ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) →
      (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1})
  | Sum.inl y => Sum.inr ⟨(((d.2 y.1).symm y.2).1, y.1), hρ _ ((d.2 y.1).symm y.2).2⟩
  | Sum.inr e => if h : e.1.2 ∈ ρ e.1.1 then Sum.inl ⟨e.1.1, (d.1 e.1.1).symm ⟨e.1.2, h⟩⟩
      else Sum.inr e

def build (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) (d : Dat r k ρ) :
    (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) where
  toFun := bF ρ hρ d
  invFun := bG ρ hρ d
  left_inv := by
    intro x
    rcases x with ⟨z, i⟩ | ⟨⟨z, j⟩, he⟩
    · simp [bF, bG]
    · by_cases h : j ∈ ρ z
      · simp [bF, bG, h]
      · simp [bF, bG, h]
  right_inv := by
    intro y
    rcases y with ⟨j, t⟩ | ⟨⟨z, j⟩, he⟩
    · have hm := ((d.2 j).symm t).2
      simp [bF, bG, hm]
    · by_cases h : j ∈ ρ z
      · simp [bF, bG, h]
      · simp [bF, bG, h]

theorem build_good (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) (d : Dat r k ρ) :
    ∀ x, arc c k ax r x (build ρ hρ d x) := by
  intro x
  rcases x with ⟨z, i⟩ | ⟨⟨z, j⟩, he⟩
  · simp [arc, build, bF]
  · by_cases h : j ∈ ρ z
    · simp [arc, build, bF, h]
    · simp [arc, build, bF, h]

theorem build_rows (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) (d : Dat r k ρ) :
    rowsOf (build ρ hρ d) = ρ := by
  funext z
  ext j
  simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, y, hy⟩
    by_contra hj
    simp [build, bF, hj] at hy
  · intro hj
    exact ⟨hρ z hj, (j, d.2 j ⟨z, hj⟩), by simp [build, bF, hj]⟩

theorem build_inj (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) :
    Function.Injective (build (k := k) (r := r) ρ hρ) := by
  intro d d' h
  have hx := fun x => congrArg (fun φ => φ x) h
  rcases d with ⟨s, t⟩
  rcases d' with ⟨s', t'⟩
  congr 1
  · funext z
    ext i
    have := hx (Sum.inl ⟨z, i⟩)
    simp [build, bF] at this
    rw [this]
  · funext j
    ext ⟨z, hz⟩
    have := hx (Sum.inr ⟨(z, j), hρ z hz⟩)
    simp [build, bF, hz] at this
    rw [this]

variable (φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}))

theorem slotE (hg : ∀ x, arc c k ax r x (φ x)) (z : Z) (i : Fin (r z)) :
    ∃ j, ∃ h : j ∈ ax z, φ (Sum.inl ⟨z, i⟩) = Sum.inr ⟨(z, j), h⟩ := by
  have := hg (Sum.inl ⟨z, i⟩)
  rcases hx : φ (Sum.inl ⟨z, i⟩) with y | ⟨⟨z', j⟩, h⟩
  · rw [hx] at this
    simp [arc] at this
  · rw [hx] at this
    simp [arc] at this
    subst this
    exact ⟨j, h, rfl⟩

def sf (hg : ∀ x, arc c k ax r x (φ x)) (z : Z) (i : Fin (r z)) : Fin c :=
  Classical.choose (slotE φ hg z i)

theorem sf_spec (hg : ∀ x, arc c k ax r x (φ x)) (z : Z) (i : Fin (r z)) :
    ∃ h : sf φ hg z i ∈ ax z, φ (Sum.inl ⟨z, i⟩) = Sum.inr ⟨(z, sf φ hg z i), h⟩ :=
  Classical.choose_spec (slotE φ hg z i)

theorem sf_mem (hg : ∀ x, arc c k ax r x (φ x)) (z : Z) (i : Fin (r z)) :
    sf φ hg z i ∈ rowsOf φ z := by
  obtain ⟨h, hs⟩ := sf_spec φ hg z i
  simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨h, ?_⟩
  have ha := hg (Sum.inr ⟨(z, sf φ hg z i), h⟩)
  rcases hx : φ (Sum.inr ⟨(z, sf φ hg z i), h⟩) with y | g
  · exact ⟨y, rfl⟩
  · rw [hx] at ha
    simp [arc] at ha
    subst ha
    rw [← hs] at hx
    have := φ.injective hx
    simp at this

theorem sigEq {z : Z} {i i' : Fin (r z)}
    (h : (⟨z, i⟩ : Sigma (fun z : Z => Fin (r z))) = ⟨z, i'⟩) : i = i' := by
  simpa using h

def sig (hg : ∀ x, arc c k ax r x (φ x)) (z : Z) : Fin (r z) ≃ {j // j ∈ rowsOf φ z} :=
  Equiv.ofBijective (fun i => ⟨sf φ hg z i, sf_mem φ hg z i⟩) (by
    constructor
    · intro i i' h
      have h' : sf φ hg z i = sf φ hg z i' := congrArg Subtype.val h
      obtain ⟨a, ha⟩ := sf_spec φ hg z i
      obtain ⟨b, hb⟩ := sf_spec φ hg z i'
      have e : φ (Sum.inl ⟨z, i⟩) = φ (Sum.inl ⟨z, i'⟩) := by
        rw [ha, hb]
        simp [h']
      have := φ.injective e
      simp only [Sum.inl.injEq] at this
      exact sigEq this
    · rintro ⟨j, hj⟩
      have hm := hj
      simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨h, y, hy⟩ := hm
      obtain ⟨x, hx⟩ := φ.surjective (Sum.inr ⟨(z, j), h⟩)
      have ha := hg x
      rw [hx] at ha
      rcases x with ⟨z', i⟩ | g
      · simp [arc] at ha
        subst ha
        refine ⟨i, ?_⟩
        obtain ⟨a, hs⟩ := sf_spec φ hg _ i
        rw [hx] at hs
        simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and] at hs
        exact Subtype.ext hs.symm
      · simp [arc] at ha
        subst ha
        rw [hx] at hy
        simp at hy)

def tf (j : Fin c) (z : {z // j ∈ rowsOf φ z}) : Fin k :=
  (Classical.choose (Finset.mem_filter.mp z.2).2.snd).2

theorem tf_spec (hg : ∀ x, arc c k ax r x (φ x)) (j : Fin c) (z : {z // j ∈ rowsOf φ z})
    (h : j ∈ ax z.1) : φ (Sum.inr ⟨(z.1, j), h⟩) = Sum.inl (j, tf φ j z) := by
  have s := Classical.choose_spec (Finset.mem_filter.mp z.2).2.snd
  have ha := hg (Sum.inr ⟨(z.1, j), h⟩)
  rw [s] at ha
  simp only [arc, Sum.elim_inr, Sum.elim_inl] at ha
  rw [s]
  unfold tf
  congr 1
  exact Prod.ext ha.symm rfl

def tau (hg : ∀ x, arc c k ax r x (φ x)) (j : Fin c) : {z // j ∈ rowsOf φ z} ≃ Fin k :=
  Equiv.ofBijective (tf φ j) (by
    constructor
    · rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
      have m : j ∈ ax z := by
        have hm := hz
        simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.1
      have m' : j ∈ ax z' := by
        have hm := hz'
        simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.1
      have a := tf_spec φ hg j ⟨z, hz⟩ m
      have b := tf_spec φ hg j ⟨z', hz'⟩ m'
      have e : φ (Sum.inr ⟨(z, j), m⟩) = φ (Sum.inr ⟨(z', j), m'⟩) := by
        rw [a, b, h]
      have := φ.injective e
      simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, and_true] at this
      exact Subtype.ext this
    · intro t
      obtain ⟨x, hx⟩ := φ.surjective (Sum.inl (j, t))
      have ha := hg x
      rw [hx] at ha
      rcases x with ⟨z', i⟩ | ⟨⟨z, j'⟩, h⟩
      · simp [arc] at ha
      · simp [arc] at ha
        subst ha
        have hz : j' ∈ rowsOf φ z := by
          simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h, _, hx⟩
        refine ⟨⟨z, hz⟩, ?_⟩
        have := tf_spec φ hg j' ⟨z, hz⟩ h
        rw [hx] at this
        simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
        exact this.symm)

theorem rows_sub (z : Z) : rowsOf φ z ⊆ ax z := by
  intro j hj
  simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact hj.1

theorem decode (hg : ∀ x, arc c k ax r x (φ x)) :
    build (rowsOf φ) (rows_sub φ) (sig φ hg, tau φ hg) = φ := by
  ext x
  rcases x with ⟨z, i⟩ | ⟨⟨z, j⟩, he⟩
  · obtain ⟨a, hs⟩ := sf_spec φ hg z i
    rw [hs]
    simp [build, bF, sig]
    rfl
  · by_cases h : j ∈ rowsOf φ z
    · have := tf_spec φ hg j ⟨z, h⟩ he
      simp only at this
      rw [this]
      simp [build, bF, h, tau]
      rfl
    · have hb : build (rowsOf φ) (rows_sub φ) (sig φ hg, tau φ hg) (Sum.inr ⟨(z, j), he⟩) =
          Sum.inr ⟨(z, j), he⟩ := by
        simp [build, bF, h]
      rw [hb]
      have ha := hg (Sum.inr ⟨(z, j), he⟩)
      rcases hx : φ (Sum.inr ⟨(z, j), he⟩) with y | g
      · exfalso
        apply h
        simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨he, y, hx⟩
      · rw [hx] at ha
        simp [arc] at ha
        rw [ha]

theorem card_eqv (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] :
    Fintype.card (α ≃ β) =
      if Fintype.card α = Fintype.card β then (Fintype.card α).factorial else 0 := by
  split_ifs with h
  · exact Fintype.card_equiv (Fintype.equivOfCardEq h)
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e => h (Fintype.card_congr e)⟩

omit [Fintype Z] [DecidableEq Z] in
theorem fiber_card [Fintype Z] [DecidableEq Z] (ρ : Z → Finset (Fin c)) (hρ : ∀ z, ρ z ⊆ ax z) :
    Fintype.card {φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) //
        (∀ x, arc c k ax r x (φ x)) ∧ rowsOf φ = ρ} = Fintype.card (Dat r k ρ) := by
  symm
  apply Fintype.card_of_bijective
    (f := fun d => ⟨build ρ hρ d, build_good ρ hρ d, build_rows ρ hρ d⟩)
  constructor
  · intro d d' h
    exact build_inj ρ hρ (congrArg Subtype.val h)
  · rintro ⟨φ, hg, hr⟩
    subst hr
    exact ⟨(sig φ hg, tau φ hg), Subtype.ext (decode φ hg)⟩

theorem dat_card (ρ : Z → Finset (Fin c)) : Fintype.card (Dat r k ρ) =
    (∏ z, if r z = (ρ z).card then (r z).factorial else 0) *
      ∏ j : Fin c, if (Finset.univ.filter (fun z => j ∈ ρ z)).card = k then k.factorial else 0 := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  congr 1
  · apply Finset.prod_congr rfl
    intro z _
    rw [card_eqv]
    simp [Fintype.card_coe]
  · apply Finset.prod_congr rfl
    intro j _
    rw [card_eqv]
    simp only [Fintype.card_subtype, Fintype.card_fin]
    split_ifs <;> simp_all

end PM

theorem pmCount {Z : Type} [Fintype Z] [DecidableEq Z] (c k : ℕ) (ax : Z → Finset (Fin c)) (r : Z → ℕ) :
  Fintype.card {φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) // ∀ x, arc c k ax r x (φ x)} =
    (∏ z, (r z).factorial) * (k.factorial)^c *
      Fintype.card {ρ : Z → Finset (Fin c) // (∀ z, ρ z ⊆ ax z ∧ (ρ z).card = r z) ∧
        ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k} := by
  calc Fintype.card {φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
      ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) // ∀ x, arc c k ax r x (φ x)}
      = ∑ ρ : Z → Finset (Fin c), Fintype.card
          {φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
            ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) //
              (∀ x, arc c k ax r x (φ x)) ∧ rowsOf φ = ρ} := by
        rw [Fintype.card_subtype]
        rw [Finset.card_eq_sum_card_fiberwise (f := rowsOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [Fintype.card_subtype, Finset.filter_filter]
    _ = ∑ ρ : Z → Finset (Fin c), if (∀ z, ρ z ⊆ ax z ∧ (ρ z).card = r z) ∧
          ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k then
          (∏ z, (r z).factorial) * (k.factorial)^c else 0 := by
        apply Finset.sum_congr rfl
        intro ρ _
        by_cases hρ : ∀ z, ρ z ⊆ ax z
        · rw [fiber_card ρ hρ, dat_card]
          split_ifs with hv
          · congr 1
            · apply Finset.prod_congr rfl
              intro z _
              rw [if_pos (hv.1 z).2.symm]
            · rw [Finset.prod_congr rfl (fun j _ => if_pos (hv.2 j)), Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
          · rcases Classical.em (∀ z, (ρ z).card = r z) with h1 | h1
            · have h3 : ¬ ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k :=
                fun h2 => hv ⟨fun z => ⟨hρ z, h1 z⟩, h2⟩
              push Not at h3
              obtain ⟨j, hj⟩ := h3
              rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
            · push Not at h1
              obtain ⟨z, hz⟩ := h1
              rw [Finset.prod_eq_zero (Finset.mem_univ z) (if_neg (Ne.symm hz)), zero_mul]
        · have he : IsEmpty {φ : (Sigma (fun z : Z => Fin (r z)) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) ≃
              ((Fin c × Fin k) ⊕ {e : Z × Fin c // e.2 ∈ ax e.1}) //
                (∀ x, arc c k ax r x (φ x)) ∧ rowsOf φ = ρ} :=
            ⟨fun ⟨φ, _, hr⟩ => hρ (hr ▸ rows_sub φ)⟩
          rw [Fintype.card_eq_zero_iff.mpr he, if_neg]
          intro hv
          exact hρ (fun z => (hv.1 z).1)
    _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          Fintype.card_subtype]
        ring

end

end PEqualNP.Outside.L_meta_59369_aux

namespace PEqualNP.Outside.L_meta_59369_aux.G
variable {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q]
def cp (color : Fin n → Fin c) (j : Fin c) : Finset (Fin n) := Finset.univ.filter (fun i => color i = j)
def nm (color : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter (fun i => ¬ cp color (color i) ⊆ x)
def ax (color : Fin n → Fin c) (z : Finset (Fin n)) : Finset (Fin c) :=
  Finset.univ.filter (fun j => Disjoint z (cp color j))
def emb (color : Fin n → Fin c) (z : Finset (Fin n)) (S : Finset (Fin c)) : Finset (Fin n) :=
  z ∪ S.biUnion (cp color)
def cs (color : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin c) :=
  Finset.univ.filter (fun j => cp color j ⊆ x)
omit inst in
theorem cardEq {α : Type} {p q : α → Prop} (h : ∀ a, p a ↔ q a) {i1 : Fintype {a // p a}}
    {i2 : Fintype {a // q a}} : @Fintype.card {a // p a} i1 = @Fintype.card {a // q a} i2 :=
  @Fintype.card_congr _ _ i1 i2 (Equiv.subtypeEquivRight h)

section A
variable (color : Fin n → Fin c)

theorem mem_cp (i : Fin n) (j : Fin c) : i ∈ cp color j ↔ color i = j := by
  simp [cp]
theorem cp_ne (onto : Function.Surjective color) (j : Fin c) : (cp color j).Nonempty := by
  obtain ⟨i, hi⟩ := onto j
  exact ⟨i, (mem_cp color i j).2 hi⟩
theorem mem_emb (z : Finset (Fin n)) (S : Finset (Fin c)) (i : Fin n) :
    i ∈ emb color z S ↔ i ∈ z ∨ color i ∈ S := by
  simp [emb, mem_cp]
theorem mem_ax (z : Finset (Fin n)) (j : Fin c) : j ∈ ax color z ↔ ∀ i ∈ z, color i ≠ j := by
  simp only [ax, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left, mem_cp]
theorem mem_cs (x : Finset (Fin n)) (j : Fin c) : j ∈ cs color x ↔ ∀ i, color i = j → i ∈ x := by
  simp only [cs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi; exact h ((mem_cp color i j).2 hi)
  · intro h i hi; exact h i ((mem_cp color i j).1 hi)
theorem mem_nm (x : Finset (Fin n)) (i : Fin n) :
    i ∈ nm color x ↔ i ∈ x ∧ ∃ i', color i' = color i ∧ i' ∉ x := by
  simp only [nm, Finset.mem_filter, Finset.not_subset, mem_cp]

theorem emb_norm {z : Finset (Fin n)} (hz : nm color z = z) {S : Finset (Fin c)}
    (hS : S ⊆ ax color z) : nm color (emb color z S) = z := by
  have a : ∀ i ∈ z, color i ∉ S := by
    intro i hi hc
    exact (mem_ax color z (color i)).1 (hS hc) i hi rfl
  have b : ∀ i ∈ z, ∃ i', color i' = color i ∧ i' ∉ z := by
    intro i hi
    rw [← hz] at hi
    exact ((mem_nm color z i).1 hi).2
  ext i
  rw [mem_nm, mem_emb]
  constructor
  · rintro ⟨h1 | h1, i', h2, h3⟩
    · exact h1
    · exact absurd ((mem_emb color z S i').2 (Or.inr (h2 ▸ h1))) h3
  · intro hi
    obtain ⟨i', h2, h3⟩ := b i hi
    refine ⟨Or.inl hi, i', h2, ?_⟩
    rw [mem_emb]
    rintro (h4 | h4)
    · exact h3 h4
    · exact a i hi (h2 ▸ h4)

theorem cs_emb (onto : Function.Surjective color) {z : Finset (Fin n)} (hz : nm color z = z)
    {S : Finset (Fin c)} (hS : S ⊆ ax color z) : cs color (emb color z S) = S := by
  have a : ∀ i ∈ z, color i ∉ S := by
    intro i hi hc
    exact (mem_ax color z (color i)).1 (hS hc) i hi rfl
  have b : ∀ i ∈ z, ∃ i', color i' = color i ∧ i' ∉ z := by
    intro i hi
    rw [← hz] at hi
    exact ((mem_nm color z i).1 hi).2
  ext j
  rw [mem_cs]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := onto j
    rcases (mem_emb color z S i).1 (h i hi) with h1 | h1
    · obtain ⟨i', h2, h3⟩ := b i h1
      rcases (mem_emb color z S i').1 (h i' (h2.trans hi)) with h4 | h4
      · exact absurd h4 h3
      · exact absurd (h2 ▸ h4) (a i h1)
    · exact hi ▸ h1
  · intro hj i hi
    exact (mem_emb color z S i).2 (Or.inr (hi ▸ hj))

theorem fiber (onto : Function.Surjective color) {z : Finset (Fin n)} (hz : nm color z = z) :
    Finset.univ.filter (fun x => nm color x = z) = (ax color z).powerset.image (emb color z) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powerset]
  constructor
  · intro hx
    refine ⟨cs color x, ?_, ?_⟩
    · intro j hj
      rw [mem_ax]
      intro i hi hc
      rw [← hx, mem_nm] at hi
      obtain ⟨_, i', h2, h3⟩ := hi
      exact h3 ((mem_cs color x j).1 hj i' (h2.trans hc))
    · ext i
      rw [mem_emb]
      constructor
      · rintro (h | h)
        · rw [← hx] at h
          exact ((mem_nm color x i).1 h).1
        · exact (mem_cs color x _).1 h i rfl
      · intro hi
        by_cases h : color i ∈ cs color x
        · exact Or.inr h
        · left
          rw [← hx, mem_nm]
          refine ⟨hi, ?_⟩
          rw [mem_cs] at h
          push_neg at h
          exact h
  · rintro ⟨S, hS, rfl⟩
    exact emb_norm color hz hS

theorem emb_inj (onto : Function.Surjective color) {z : Finset (Fin n)} (hz : nm color z = z) :
    Set.InjOn (emb color z) (ax color z).powerset := by
  intro S hS S' hS' e
  have h1 := cs_emb color onto hz (Finset.mem_powerset.1 hS)
  have h2 := cs_emb color onto hz (Finset.mem_powerset.1 hS')
  rw [← h1, ← h2, e]

theorem emb_insert (z : Finset (Fin n)) (S : Finset (Fin c)) (j : Fin c) :
    emb color z (insert j S) = emb color z S ∪ cp color j := by
  ext i
  simp only [Finset.mem_union, mem_emb, Finset.mem_insert, mem_cp]
  tauto

theorem disj_emb (onto : Function.Surjective color) {z : Finset (Fin n)} {S : Finset (Fin c)}
    (hS : S ⊆ ax color z) (j : Fin c) :
    Disjoint (emb color z S) (cp color j) ↔ j ∈ ax color z ∧ j ∉ S := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨(mem_ax color z j).2 (fun i hi hc => h ((mem_emb color z S i).2 (Or.inl hi))
      ((mem_cp color i j).2 hc)), fun hj => ?_⟩
    obtain ⟨i, hi⟩ := cp_ne color onto j
    exact h ((mem_emb color z S i).2 (Or.inr (((mem_cp color i j).1 hi) ▸ hj))) hi
  · rintro ⟨h1, h2⟩ i hi hc
    rw [mem_cp] at hc
    rcases (mem_emb color z S i).1 hi with h3 | h3
    · exact (mem_ax color z j).1 h1 i h3 hc
    · exact h2 (hc ▸ h3)

theorem mass (onto : Function.Surjective color) {z : Finset (Fin n)} (hz : nm color z = z)
    (f : Finset (Fin n) → ℕ) :
    (Finset.univ.filter (fun x => nm color x = z)).sum f =
      ∑ S ∈ (ax color z).powerset, f (emb color z S) := by
  rw [fiber color onto hz, Finset.sum_image (emb_inj color onto hz)]

theorem perZ (onto : Function.Surjective color) {z : Finset (Fin n)} (hz : nm color z = z)
    (j : Fin c) (F : Finset (Fin n) → ℕ) :
    (Finset.univ.filter (fun x => nm color x = z ∧ Disjoint x (cp color j))).sum F =
      if j ∈ ax color z then ∑ S ∈ ((ax color z).erase j).powerset, F (emb color z S) else 0 := by
  have e1 : Finset.univ.filter (fun x => nm color x = z ∧ Disjoint x (cp color j)) =
      (Finset.univ.filter (fun x => nm color x = z)).filter (fun x => Disjoint x (cp color j)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [e1, fiber color onto hz, Finset.filter_image]
  split_ifs with hj
  · have e2 : (ax color z).powerset.filter (fun S => Disjoint (emb color z S) (cp color j)) =
        ((ax color z).erase j).powerset := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨h1, h2⟩
        rw [disj_emb color onto h1] at h2
        intro a ha
        exact Finset.mem_erase.2 ⟨fun e => h2.2 (e ▸ ha), h1 ha⟩
      · intro h
        have h1 : S ⊆ ax color z := h.trans (Finset.erase_subset _ _)
        refine ⟨h1, (disj_emb color onto h1 j).2 ⟨hj, fun hs => ?_⟩⟩
        exact (Finset.mem_erase.1 (h hs)).1 rfl
    rw [e2, Finset.sum_image]
    intro S hS S' hS' e
    exact emb_inj color onto hz
      (Finset.mem_powerset.2 ((Finset.mem_powerset.1 hS).trans (Finset.erase_subset _ _)))
      (Finset.mem_powerset.2 ((Finset.mem_powerset.1 hS').trans (Finset.erase_subset _ _))) e
  · have e2 : (ax color z).powerset.filter (fun S => Disjoint (emb color z S) (cp color j)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro S hS h
      exact hj ((disj_emb color onto (Finset.mem_powerset.1 hS) j).1 h).1
    rw [e2, Finset.image_empty, Finset.sum_empty]

theorem overlapEq (onto : Function.Surjective color) (P : Finset (Finset (Fin n)))
    (hP : ∀ z ∈ P, nm color z = z) (w : Finset (Fin n) → ℕ)
    (h0 : ∀ x, nm color x ∉ P → w x = 0) (j : Fin c) :
    (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
      (fun x => min (w x) (w (x ∪ cp color j))) =
    ∑ z ∈ P, if j ∈ ax color z then ps (ax color z) (fun S => w (emb color z S)) j else 0 := by
  have e1 : (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
      (fun x => min (w x) (w (x ∪ cp color j))) =
      (Finset.univ.filter (fun x => Disjoint x (cp color j) ∧ nm color x ∈ P)).sum
      (fun x => min (w x) (w (x ∪ cp color j))) := by
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.1
    · intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx hx'
      rw [h0 x (hx' hx), Nat.zero_min]
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (g := nm color) (t := P)]
  · apply Finset.sum_congr rfl
    intro z hz
    have e2 : (Finset.univ.filter (fun x => Disjoint x (cp color j) ∧ nm color x ∈ P)).filter
        (fun x => nm color x = z) =
        Finset.univ.filter (fun x => nm color x = z ∧ Disjoint x (cp color j)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1 ▸ hz⟩, h1⟩
    rw [e2, perZ color onto (hP z hz)]
    split_ifs with hj
    · unfold ps
      apply Finset.sum_congr rfl
      intro S _
      show _ = min (w (emb color z S)) (w (emb color z (insert j S)))
      rw [emb_insert]
    · rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.2

end A
end PEqualNP.Outside.L_meta_59369_aux.G

namespace PEqualNP.Outside.L_meta_59369_aux.G
variable {n c : ℕ} [inst : ∀ Q : Prop, Decidable Q]

def Ψ (color : Fin n → Fin c) (s : ℕ) (P : Finset (Finset (Fin n)))
    (ρ u : {z // z ∈ P} → Finset (Fin c)) (x : Finset (Fin n)) : ℕ :=
  if h : nm color x ∈ P then
    sub (ρ ⟨nm color x, h⟩) (u ⟨nm color x, h⟩)
      (2^(s+1 - min (s+1) (ax color (nm color x)).card)) (cs color x)
  else 0

omit inst in
theorem arith1 (m s : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ s+1) : s+1-m+(m-1) = s := by omega
omit inst in
theorem arith2 (m s : ℕ) (h2 : m ≤ s+1) : s+1-m+m = s+1 := by omega

section B
variable (color : Fin n → Fin c) (s : ℕ) (P : Finset (Finset (Fin n)))

theorem Ψ_le (ρ u : {z // z ∈ P} → Finset (Fin c)) (x : Finset (Fin n)) :
    Ψ color s P ρ u x < 2 * 2^s + 1 := by
  have h1 : ∀ m, 2^(s+1 - m) ≤ 2 * 2^s := by
    intro m
    calc 2^(s+1 - m) ≤ 2^(s+1) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      _ = 2 * 2^s := by rw [pow_succ]; ring
  unfold Ψ
  split_ifs
  · unfold sub
    split_ifs
    · exact Nat.lt_succ_of_le (h1 _)
    · exact Nat.succ_pos _
  · exact Nat.succ_pos _

theorem Ψ_off (ρ u : {z // z ∈ P} → Finset (Fin c)) (x : Finset (Fin n)) (h : nm color x ∉ P) :
    Ψ color s P ρ u x = 0 := by
  unfold Ψ
  rw [dif_neg h]

theorem Ψ_emb (onto : Function.Surjective color) (hP : ∀ z ∈ P, nm color z = z)
    (ρ u : {z // z ∈ P} → Finset (Fin c)) (z : {z // z ∈ P}) {S : Finset (Fin c)}
    (hS : S ⊆ ax color z.1) :
    Ψ color s P ρ u (emb color z.1 S) =
      sub (ρ z) (u z) (2^(s+1 - min (s+1) (ax color z.1).card)) S := by
  have e := emb_norm color (hP z.1 z.2) hS
  have hz' : nm color (emb color z.1 S) ∈ P := by rw [e]; exact z.2
  unfold Ψ
  rw [dif_pos hz']
  have e2 : (⟨nm color (emb color z.1 S), hz'⟩ : {z // z ∈ P}) = z := Subtype.ext e
  rw [e2, cs_emb color onto (hP z.1 z.2) hS, e]

theorem colsum (onto : Function.Surjective color) (hP : ∀ z ∈ P, nm color z = z)
    (ρ u : {z // z ∈ P} → Finset (Fin c))
    (hρ : ∀ z, ρ z ⊆ ax color z.1 ∧ (ρ z).card = min (s+1) (ax color z.1).card)
    (hu : ∀ z, u z ⊆ ax color z.1 \ ρ z) (w : Finset (Fin n) → ℕ)
    (h0 : ∀ x, nm color x ∉ P → w x = 0)
    (hw : ∀ z : {z // z ∈ P}, ∀ S ⊆ ax color z.1,
      w (emb color z.1 S) = sub (ρ z) (u z) (2^(s+1 - min (s+1) (ax color z.1).card)) S)
    (j : Fin c) :
    (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
      (fun x => min (w x) (w (x ∪ cp color j))) =
    (Finset.univ.filter (fun z => j ∈ ρ z)).card * 2^s := by
  rw [overlapEq color onto P hP w h0 j, ← Finset.sum_coe_sort P]
  have term : ∀ z : {z // z ∈ P}, (if j ∈ ax color z.1 then
      ps (ax color z.1) (fun S => w (emb color z.1 S)) j else 0) = if j ∈ ρ z then 2^s else 0 := by
    intro z
    by_cases hj : j ∈ ax color z.1
    · rw [if_pos hj, ps_congr (hw z) hj, sub_ps _ _ _ _ (hρ z).1 (hu z) j hj]
      by_cases hr : j ∈ ρ z
      · rw [if_pos hr, if_pos hr, ← pow_add, (hρ z).2]
        have h1 : 1 ≤ min (s+1) (ax color z.1).card := by
          rw [← (hρ z).2]
          exact Finset.card_pos.2 ⟨j, hr⟩
        have h2 : min (s+1) (ax color z.1).card ≤ s+1 := min_le_left _ _
        congr 1
        exact arith1 _ _ h1 h2
      · rw [if_neg hr, if_neg hr]
    · rw [if_neg hj, if_neg (fun hr => hj ((hρ z).1 hr))]
  rw [Finset.sum_congr rfl (fun z _ => term z), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

theorem masssum (onto : Function.Surjective color) (hP : ∀ z ∈ P, nm color z = z)
    (ρ u : {z // z ∈ P} → Finset (Fin c))
    (hρ : ∀ z, ρ z ⊆ ax color z.1 ∧ (ρ z).card = min (s+1) (ax color z.1).card)
    (hu : ∀ z, u z ⊆ ax color z.1 \ ρ z) (w : Finset (Fin n) → ℕ)
    (hw : ∀ z : {z // z ∈ P}, ∀ S ⊆ ax color z.1,
      w (emb color z.1 S) = sub (ρ z) (u z) (2^(s+1 - min (s+1) (ax color z.1).card)) S)
    (z : {z // z ∈ P}) :
    (Finset.univ.filter (fun x => nm color x = z.1)).sum w = 2 * 2^s := by
  rw [mass color onto (hP z.1 z.2),
    Finset.sum_congr rfl (fun S hS => hw z S (Finset.mem_powerset.1 hS)),
    sub_tot _ _ _ _ (hρ z).1 (hu z), ← pow_add, (hρ z).2]
  have h2 : min (s+1) (ax color z.1).card ≤ s+1 := min_le_left _ _
  rw [arith2 _ _ h2, pow_succ]
  ring

end B

theorem coreA (color : Fin n → Fin c) (onto : Function.Surjective color) (s k : ℕ)
    (P : Finset (Finset (Fin n))) (hP : ∀ z ∈ P, nm color z = z)
    (tight : k * c = P.sum (fun z => min (s+1) (ax color z).card)) :
    ((Finset.univ : Finset (Finset (Fin n) → Fin (2*2^s+1))).filter (fun w =>
      (∀ z, (Finset.univ.filter (fun x => nm color x = z)).sum (fun x => (w x).val) =
        (if z ∈ P then 2*2^s else 0)) ∧
      ∀ j, k * 2^s ≤ (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
        (fun x => min (w x).val (w (x ∪ cp color j)).val))).card =
    P.prod (fun z => 2^((ax color z).card - min (s+1) (ax color z).card)) *
    Fintype.card {ρ : {z // z ∈ P} → Finset (Fin c) //
      (∀ z, ρ z ⊆ ax color z.val ∧ (ρ z).card = min (s+1) (ax color z.val).card) ∧
        ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k} := by
  have hpos : 0 < 2^s := by positivity
  rw [Fintype.card_subtype]
  set G := (Finset.univ : Finset ({z // z ∈ P} → Finset (Fin c))).filter (fun ρ =>
      (∀ z, ρ z ⊆ ax color z.val ∧ (ρ z).card = min (s+1) (ax color z.val).card) ∧
        ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k) with hG
  set Dom := G.sigma (fun ρ => Fintype.piFinset
    (fun z : {z // z ∈ P} => (ax color z.val \ ρ z).powerset)) with hDom
  have cardDom : Dom.card = P.prod (fun z => 2^((ax color z).card - min (s+1) (ax color z).card)) *
      G.card := by
    rw [hDom, Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => P.prod
      (fun z => 2^((ax color z).card - min (s+1) (ax color z).card)))]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro ρ hρ
      rw [Fintype.card_piFinset]
      simp only [Finset.card_powerset]
      rw [← Finset.prod_coe_sort P]
      apply Finset.prod_congr rfl
      intro z _
      have hg := (Finset.mem_filter.1 hρ).2.1 z
      rw [Finset.card_sdiff_of_subset hg.1, hg.2]
  rw [← cardDom]
  symm
  apply Finset.card_bij (fun d _ => fun x =>
    (⟨Ψ color s P d.1 d.2 x, Ψ_le color s P d.1 d.2 x⟩ : Fin (2*2^s+1)))
  · intro d hd
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hd
    obtain ⟨hd1, hd2⟩ := hd
    have hg := (Finset.mem_filter.1 hd1).2
    have hu : ∀ z, d.2 z ⊆ ax color z.1 \ d.1 z := fun z => Finset.mem_powerset.1 (hd2 z)
    have hw : ∀ z : {z // z ∈ P}, ∀ S ⊆ ax color z.1, Ψ color s P d.1 d.2 (emb color z.1 S) =
        sub (d.1 z) (d.2 z) (2^(s+1 - min (s+1) (ax color z.1).card)) S :=
      fun z S hS => Ψ_emb color s P onto hP d.1 d.2 z hS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro z
      split_ifs with hz
      · exact masssum color s P onto hP d.1 d.2 hg.1 hu _ hw ⟨z, hz⟩
      · apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_filter] at hx
        exact Ψ_off color s P d.1 d.2 x (hx.2 ▸ hz)
    · intro j
      rw [colsum color s P onto hP d.1 d.2 hg.1 hu _ (Ψ_off color s P d.1 d.2) hw j, hg.2 j]
  · intro d hd d' hd' e
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hd hd'
    have hg := (Finset.mem_filter.1 hd.1).2
    have hg' := (Finset.mem_filter.1 hd'.1).2
    have hu : ∀ z, d.2 z ⊆ ax color z.1 \ d.1 z := fun z => Finset.mem_powerset.1 (hd.2 z)
    have hu' : ∀ z, d'.2 z ⊆ ax color z.1 \ d'.1 z := fun z => Finset.mem_powerset.1 (hd'.2 z)
    have key : ∀ z : {z // z ∈ P}, d.1 z = d'.1 z ∧ d.2 z = d'.2 z := by
      intro z
      apply sub_inj (ax color z.1) _ _ _ _ (2^(s+1 - min (s+1) (ax color z.1).card)) (hg.1 z).1 (hu z)
        (hg'.1 z).1 (hu' z) (pow_pos (by norm_num) _)
      intro S hS
      have := congrArg (fun f => (f (emb color z.1 S)).val) e
      simp only at this
      rw [Ψ_emb color s P onto hP _ _ z hS, Ψ_emb color s P onto hP _ _ z hS] at this
      exact this
    exact Sigma.ext (funext (fun z => (key z).1)) (heq_of_eq (funext (fun z => (key z).2)))
  · intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨_, hm, hov⟩ := hw
    let f : {z // z ∈ P} → Finset (Fin c) → ℕ := fun z S => (w (emb color z.1 S)).val
    have h0 : ∀ x, nm color x ∉ P → (w x).val = 0 := by
      intro x hx
      have := hm (nm color x)
      rw [if_neg hx] at this
      exact (Finset.sum_eq_zero_iff.1 this) x (by simp)
    have htot : ∀ z : {z // z ∈ P}, ∑ S ∈ (ax color z.1).powerset, f z S = 2^(s+1) := by
      intro z
      have := hm z.1
      rw [if_pos z.2, mass color onto (hP z.1 z.2)] at this
      rw [pow_succ]
      simp only [f]
      rw [this]
      ring
    have hle : ∀ z : {z // z ∈ P}, 2 * ∑ a ∈ ax color z.1, ps (ax color z.1) (f z) a ≤
        min (s+1) (ax color z.1).card * 2^(s+1) := fun z => iso_le _ _ _ (htot z)
    have ovEq : ∀ j, (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
        (fun x => min (w x).val (w (x ∪ cp color j)).val) =
        ∑ z : {z // z ∈ P}, if j ∈ ax color z.1 then ps (ax color z.1) (f z) j else 0 := by
      intro j
      rw [overlapEq color onto P hP (fun x => (w x).val) h0 j, ← Finset.sum_coe_sort P]
    have sumOv : ∑ j, (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
        (fun x => min (w x).val (w (x ∪ cp color j)).val) =
        ∑ z : {z // z ∈ P}, ∑ a ∈ ax color z.1, ps (ax color z.1) (f z) a := by
      rw [Finset.sum_congr rfl (fun j _ => ovEq j), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp
    have lower : ∑ _j : Fin c, k * 2^s ≤ ∑ j, (Finset.univ.filter
        (fun x => Disjoint x (cp color j))).sum (fun x => min (w x).val (w (x ∪ cp color j)).val) :=
      Finset.sum_le_sum (fun j _ => hov j)
    have upper : ∑ z : {z // z ∈ P}, 2 * ∑ a ∈ ax color z.1, ps (ax color z.1) (f z) a ≤
        ∑ z : {z // z ∈ P}, min (s+1) (ax color z.1).card * 2^(s+1) :=
      Finset.sum_le_sum (fun z _ => hle z)
    have rkSum : ∑ z : {z // z ∈ P}, min (s+1) (ax color z.1).card * 2^(s+1) =
        k * c * (2 * 2^s) := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort P (fun z => min (s+1) (ax color z).card),
        ← tight, pow_succ]
      ring
    have lowC : ∑ _j : Fin c, k * 2^s = k * c * 2^s := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [rkSum] at upper
    rw [lowC, sumOv] at lower
    rw [← Finset.mul_sum] at upper
    have eqAll : ∑ z : {z // z ∈ P}, 2 * ∑ a ∈ ax color z.1, ps (ax color z.1) (f z) a =
        ∑ z : {z // z ∈ P}, min (s+1) (ax color z.1).card * 2^(s+1) := by
      rw [rkSum, ← Finset.mul_sum]
      apply le_antisymm upper
      nlinarith
    have eqZ := (Finset.sum_eq_sum_iff_of_le (fun z _ => hle z)).1 eqAll
    have hc : ∀ z : {z // z ∈ P}, ∃ p : Finset (Fin c) × Finset (Fin c),
        (p.1 ⊆ ax color z.1 ∧ p.1.card = min (s+1) (ax color z.1).card) ∧ p.2 ⊆ ax color z.1 \ p.1 ∧
        ∀ S ⊆ ax color z.1, f z S = sub p.1 p.2 (2^(s+1 - min (s+1) (ax color z.1).card)) S := by
      intro z
      obtain ⟨R, hR, hRc, u0, hu0, hf⟩ := iso_eq _ _ _ (htot z) (eqZ z (Finset.mem_univ _))
      refine ⟨(R, u0), ⟨hR, hRc⟩, hu0, ?_⟩
      intro S hS
      rw [hf S hS, hRc]
    choose pick hpick using hc
    let ρ : {z // z ∈ P} → Finset (Fin c) := fun z => (pick z).1
    let u : {z // z ∈ P} → Finset (Fin c) := fun z => (pick z).2
    have hρ : ∀ z, ρ z ⊆ ax color z.1 ∧ (ρ z).card = min (s+1) (ax color z.1).card :=
      fun z => (hpick z).1
    have hu : ∀ z, u z ⊆ ax color z.1 \ ρ z := fun z => (hpick z).2.1
    have hw' : ∀ z : {z // z ∈ P}, ∀ S ⊆ ax color z.1, (w (emb color z.1 S)).val =
        sub (ρ z) (u z) (2^(s+1 - min (s+1) (ax color z.1).card)) S :=
      fun z S hS => (hpick z).2.2 S hS
    have ovK : ∀ j, (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
        (fun x => min (w x).val (w (x ∪ cp color j)).val) = k * 2^s := by
      have e3 : ∑ j : Fin c, (Finset.univ.filter (fun x => Disjoint x (cp color j))).sum
          (fun x => min (w x).val (w (x ∪ cp color j)).val) = ∑ _j : Fin c, k * 2^s := by
        rw [lowC, sumOv, ← Finset.mul_sum] at *
        apply le_antisymm _ lower
        nlinarith
      intro j
      exact ((Finset.sum_eq_sum_iff_of_le (fun j _ => hov j)).1 e3.symm j (Finset.mem_univ _)).symm
    have cols : ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k := by
      intro j
      have := ovK j
      rw [colsum color s P onto hP ρ u hρ hu (fun x => (w x).val) h0 hw' j] at this
      exact Nat.eq_of_mul_eq_mul_right hpos this
    refine ⟨⟨ρ, u⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Fintype.mem_piFinset]
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hρ, cols⟩, fun z => ?_⟩
      exact Finset.mem_powerset.2 (hu z)
    · funext x
      apply Fin.ext
      show Ψ color s P ρ u x = (w x).val
      by_cases hx : nm color x ∈ P
      · have hmem : x ∈ (ax color (nm color x)).powerset.image (emb color (nm color x)) := by
          rw [← fiber color onto (hP _ hx)]
          simp
        obtain ⟨S, hS, hSx⟩ := Finset.mem_image.1 hmem
        have := Ψ_emb color s P onto hP ρ u ⟨nm color x, hx⟩ (Finset.mem_powerset.1 hS)
        have h2 := hw' ⟨nm color x, hx⟩ S (Finset.mem_powerset.1 hS)
        simp only at this h2
        rw [hSx] at this h2
        rw [this, h2]
      · rw [Ψ_off color s P ρ u x hx, h0 x hx]

end PEqualNP.Outside.L_meta_59369_aux.G

open PEqualNP in
theorem PEqualNP.Outside.L_meta_59369 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  ∀ (s k : Nat) (P : Finset W) (_hP : ∀ z ∈ P, norm z = z),
    let H : Nat := 2^s
    let M := fun z : W => if z ∈ P then 2*H else 0
    let axes := fun z : W => (Finset.univ : Finset (Fin c)).filter (fun j => Disjoint z (comp j))
    let rank := fun z : W => min (s+1) (axes z).card
    let Z := {z : W // z ∈ P}
    let Inc := {e : Z × Fin c // e.2 ∈ axes e.1.val}
    let Slots := Sigma (fun z : Z => Fin (rank z.val))
    let Targets := Fin c × Fin k
    let L := Slots ⊕ Inc
    let R := Targets ⊕ Inc
    let arc := fun (a : L) (b : R) =>
      Sum.elim (fun x : Slots =>
        Sum.elim (fun _ : Targets => False) (fun e : Inc => e.val.1 = x.1) b)
        (fun e : Inc => Sum.elim (fun y : Targets => e.val.2 = y.1) (fun g : Inc => e = g) b) a
    let pm := ((Finset.univ : Finset (L ≃ R)).filter (fun φ => ∀ x, arc x (φ x))).card
    let banks := (Finset.univ : Finset (W → Fin (2*H+1))).filter (fun w =>
      canonMass (fun x => (w x).val) = M ∧ valid (k*H) (fun x => (w x).val))
    let labels := P.prod (fun z => (rank z).factorial) * (k.factorial)^c
    let signs := P.prod (fun z => 2^((axes z).card - rank z))
    k*c = P.sum rank →
      banks.card * labels = if (∀ f g, comparable f g → k*H ≤ dist M f g) then signs * pm else 0 := by
  intro n c E color sorted onto part
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have B := (PEqualNP.Outside.L_meta_59369_aux.base n c E color sorted onto part).1
  intro W bit neg same raw need keeps valid comp norm delta canonMass comparable dist s k P hP H M
    axes rank Z Inc Slots Targets L R arc pm banks labels signs tight
  have B' : ∀ (w : W → ℕ) (D : ℕ), valid D w ↔
      (∀ j, D ≤ (Finset.univ.filter (fun x : W => Disjoint x (comp j))).sum
        (fun x => min (w x) (w (x ∪ comp j)))) ∧
      ∀ f g, comparable f g → D ≤ dist (canonMass w) f g := B
  have core := PEqualNP.Outside.L_meta_59369_aux.G.coreA color onto s k P hP tight
  have pmc := PEqualNP.Outside.L_meta_59369_aux.pmCount (Z := Z) c k (fun z => axes z.val)
    (fun z => rank z.val)
  have pmEq : pm = Fintype.card {φ : L ≃ R // ∀ x, arc x (φ x)} := by
    rw [Fintype.card_subtype]
  have labEq : labels = (∏ z : Z, (rank z.val).factorial) * (k.factorial)^c := by
    show P.prod (fun z => (rank z).factorial) * (k.factorial)^c = _
    rw [Finset.prod_coe_sort P (fun z => (rank z).factorial)]
  have pm2 : pm = (∏ z : Z, (rank z.val).factorial) * (k.factorial)^c *
      Fintype.card {ρ : Z → Finset (Fin c) // (∀ z, ρ z ⊆ axes z.val ∧ (ρ z).card = rank z.val) ∧
        ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k} := by
    rw [pmEq]
    refine (PEqualNP.Outside.L_meta_59369_aux.G.cardEq (fun _ => Iff.rfl)).trans (pmc.trans ?_)
    congr 1
    (refine PEqualNP.Outside.L_meta_59369_aux.G.cardEq (fun ρ => ?_); first | exact Iff.rfl | (constructor <;> intro h <;> convert h))
  split_ifs with hC
  · have bEq : banks = (Finset.univ : Finset (W → Fin (2*2^s+1))).filter (fun w =>
        (∀ z, (Finset.univ.filter (fun x => norm x = z)).sum (fun x => (w x).val) =
          (if z ∈ P then 2*2^s else 0)) ∧
        ∀ j, k * 2^s ≤ (Finset.univ.filter (fun x => Disjoint x (comp j))).sum
          (fun x => min (w x).val (w (x ∪ comp j)).val)) := by
      apply Finset.filter_congr
      intro w _
      rw [B']
      constructor
      · rintro ⟨hm, hj, _⟩
        exact ⟨fun z => congrFun hm z, hj⟩
      · rintro ⟨hm, hj⟩
        have hm' : canonMass (fun x => (w x).val) = M := funext hm
        refine ⟨hm', hj, ?_⟩
        rw [hm']
        exact hC
    have bc : banks.card = signs * Fintype.card {ρ : Z → Finset (Fin c) //
        (∀ z, ρ z ⊆ axes z.val ∧ (ρ z).card = rank z.val) ∧
        ∀ j, (Finset.univ.filter (fun z => j ∈ ρ z)).card = k} := by
      rw [bEq]
      convert core using 2 <;> first | rfl | (refine PEqualNP.Outside.L_meta_59369_aux.G.cardEq (fun ρ => ?_); first | exact Iff.rfl | (constructor <;> intro h <;> convert h))
    rw [bc, pm2, labEq]
    ring
  · have : banks = ∅ := by
      apply Finset.filter_false_of_mem
      intro w _ hw
      apply hC
      obtain ⟨hm, hv⟩ := hw
      have := ((B' _ _).1 hv).2
      rw [hm] at this
      exact this
    rw [this, Finset.card_empty, zero_mul]
