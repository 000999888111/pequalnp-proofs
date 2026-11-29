import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_704_aux

open Finset

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Rows (n : ℕ) := Fin n → Fin n → Bool
abbrev Vert (n : ℕ) := Finset (Fin n)

noncomputable def predicted {n : ℕ} (f : Word n) (v j : Fin n) : Bool :=
  @decide (f v≠f j) (Classical.propDecidable _)

theorem predictedTrue {n : ℕ} (f : Word n) (v j : Fin n) :
    predicted f v j=true ↔ f v≠f j := by simp [predicted]

noncomputable def errors {n : ℕ} (E : Rows n) (f : Word n) (v : Fin n) (H : Vert n) : Vert n :=
  @Finset.filter _ (fun j => E v j≠predicted f v j)
    (Classical.decPred _) H

noncomputable def err {n : ℕ} (E : Rows n) (H : Vert n) (f : Word n) (v : Fin n) :=
  (errors E f v H).card

noncomputable def apart {n : ℕ} (f g : Word n) : Vert n :=
  @Finset.filter _ (fun j => f j≠g j) (Classical.decPred _) univ

noncomputable def bad {n : ℕ} (E : Rows n) (r : ℕ) (f : Word n) : Vert n :=
  @Finset.filter _ (fun v => n+3*r < 4*err E univ f v) (Classical.decPred _) univ

noncomputable def delta {n : ℕ} (f g : Word n) := (apart f g).card
noncomputable def pd {n : ℕ} (f g : Word n) := min (delta f g) (n-delta f g)
def loose {n : ℕ} (E : Rows n) (r : ℕ) (f : Word n) := (bad E r f).card≤r
def feasible {n : ℕ} (E : Rows n) (r : ℕ) (f : Word n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ X : Vert n, X.card≤r ∧ ∀ v∈(univ : Vert n)\X,4*err E (univ\X) f v≤((univ : Vert n)\X).card

noncomputable def allWords (n : ℕ) : Finset (Word n) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ

theorem wordMem {n : ℕ} (f : Word n) : f∈allWords n := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact mem_univ f

theorem errorMem {n : ℕ} (E : Rows n) (f : Word n) (v j : Fin n) (H : Vert n) :
    j∈errors E f v H ↔ j∈H ∧ E v j≠predicted f v j := by simp [errors]

theorem apartMem {n : ℕ} (f g : Word n) (v : Fin n) : v∈apart f g ↔ f v≠g v := by
  simp [apart]

theorem badMem {n r : ℕ} (E : Rows n) (f : Word n) (v : Fin n) :
    v∈bad E r f ↔ n+3*r < 4*err E univ f v := by simp [bad]

theorem goodRow {n r : ℕ} {E : Rows n} {f : Word n} {v : Fin n} (h : v∉bad E r f) :
    4*err E univ f v≤n+3*r := Nat.le_of_not_gt (fun z => h ((badMem _ _ _).mpr z))

theorem agreeCard {n : ℕ} (f g : Word n) :
    ((univ : Vert n)\apart f g).card=n-delta f g := by
  classical
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  rfl

theorem deltaBound {n : ℕ} (f g : Word n) : delta f g≤n := by
  have h := card_le_card (subset_univ (apart f g))
  simpa [delta] using h

theorem apartSymm {n : ℕ} (f g : Word n) : apart f g=apart g f := by
  ext j
  simp only [apartMem,ne_comm]

theorem pickedRow {n : ℕ} (f g : Word n) (v j : Fin n) :
    predicted f v j≠predicted g v j ↔ ((f v≠g v) ↔ f j=g j) := by
  rcases a : f v with _|_ <;> rcases b : f j with _|_ <;>
    rcases c : g v with _|_ <;> rcases d : g j with _|_ <;> simp [predicted,a,b,c,d]

theorem compareAt {n : ℕ} (E : Rows n) (f g : Word n) (v : Fin n) :
    delta (predicted f v) (predicted g v)≤err E univ f v+err E univ g v := by
  classical
  have incl : apart (predicted f v) (predicted g v)⊆errors E f v univ ∪ errors E g v univ := by
    intro j h
    have ne := (apartMem _ _ _).mp h
    by_cases q : E v j=predicted f v j
    · exact mem_union_right _ ((errorMem _ _ _ _ _).mpr ⟨mem_univ _,q ▸ ne⟩)
    · exact mem_union_left _ ((errorMem _ _ _ _ _).mpr ⟨mem_univ _,q⟩)
  exact (card_le_card incl).trans (card_union_le _ _)

theorem matchRow {n : ℕ} (f g : Word n) (v : Fin n) (h : f v=g v) :
    apart (predicted f v) (predicted g v)=apart f g := by
  ext j
  simp [apartMem,pickedRow,h]

theorem mismatchRow {n : ℕ} (f g : Word n) (v : Fin n) (h : f v≠g v) :
    apart (predicted f v) (predicted g v)=univ\apart f g := by
  classical
  ext j
  simp [apartMem,pickedRow,h]

theorem farPair {n r : ℕ} (E : Rows n) (f g : Word n) (hf : loose E r f) (hg : loose E r g)
    (far : 2*r < pd f g) : n≤2*delta f g+3*r ∧ 2*delta f g≤n+3*r := by
  classical
  let U := bad E r f ∪ bad E r g
  have small : U.card≤2*r := (card_union_le _ _).trans (by have a := hf; have b := hg; dsimp [loose] at a b; omega)
  have dis : 2*r < (apart f g).card := lt_of_lt_of_le far (min_le_left _ _)
  have agr : 2*r < ((univ : Vert n)\apart f g).card := by
    rw [agreeCard]
    exact lt_of_lt_of_le far (min_le_right _ _)
  obtain ⟨x,xd,xg⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt dis)
  obtain ⟨y,yd,yg⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt agr)
  have xf := goodRow (fun h => xg (mem_union_left _ h))
  have xg' := goodRow (fun h => xg (mem_union_right _ h))
  have yf := goodRow (fun h => yg (mem_union_left _ h))
  have yg' := goodRow (fun h => yg (mem_union_right _ h))
  have d := compareAt E f g x
  change (apart (predicted f x) (predicted g x)).card≤_ at d
  rw [mismatchRow _ _ _ ((apartMem _ _ _).mp xd),agreeCard] at d
  have dy : f y=g y := Classical.not_not.mp (fun h => (mem_sdiff.mp yd).2 ((apartMem _ _ _).mpr h))
  have a := compareAt E f g y
  change (apart (predicted f y) (predicted g y)).card≤_ at a
  rw [matchRow _ _ _ dy] at a
  change delta f g≤_ at a
  have dmax := deltaBound f g
  omega

theorem removalBound {n r x s e t : ℕ} (a : x ≤ r) (b : s+x=n) (c : e ≤ t+x) (d : 4*t ≤ s) :
    4*e ≤ n+3*r := by omega

theorem feasibleLoose {n r : ℕ} (E : Rows n) (f : Word n) (fit : feasible E r f) : loose E r f := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  obtain ⟨X,hX,h⟩ := fit
  have union (v : Fin n) : err E univ f v≤err E (univ\X) f v+X.card := by
    have incl : errors E f v univ⊆errors E f v (univ\X)∪X := by
      intro j hj
      by_cases x : j∈X
      · exact mem_union_right _ x
      · exact mem_union_left _ ((errorMem _ _ _ _ _).mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _,x⟩,((errorMem _ _ _ _ _).mp hj).2⟩)
    exact (card_le_card incl).trans (card_union_le _ _)
  have sz : ((univ : Vert n)\X).card+X.card=n := by
    have d := card_sdiff_add_card_eq_card (subset_univ X)
    simpa using d
  apply (card_le_card (t:=X) ?_).trans hX
  intro v vb
  by_contra hv
  have d := (badMem E f v).mp vb
  have f' := h v (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
  have q := union v
  exact (not_lt_of_ge (removalBound hX sz q f')) d

theorem triangleDelta {n : ℕ} (a b c : Word n) : delta a c≤delta a b+delta b c := by
  classical
  apply (card_le_card (t:=apart a b∪apart b c) ?_).trans (card_union_le _ _)
  intro i hi
  have ac := (apartMem _ _ _).mp hi
  by_cases q : a i=b i
  · exact mem_union_right _ ((apartMem _ _ _).mpr (q ▸ ac))
  · exact mem_union_left _ ((apartMem _ _ _).mpr q)

def tilt {n : ℕ} (b : Bool) (f : Word n) : Word n := fun i => xor (f i) b

theorem tiltNeutral {n : ℕ} (f : Word n) : tilt false f=f := by
  funext i
  simp [tilt]

theorem tiltTwice {n : ℕ} (a b : Bool) (f : Word n) :
    tilt a (tilt b f)=tilt (xor a b) f := by
  funext i
  simp only [tilt]
  cases a <;> cases b <;> cases f i <;> rfl

theorem tiltPreserve {n : ℕ} (a : Bool) (f g : Word n) :
    delta (tilt a f) (tilt a g)=delta f g := by
  unfold delta
  congr 1
  ext i
  simp only [apartMem,tilt]
  cases a <;> cases f i <;> cases g i <;> decide

theorem tiltComplement {n : ℕ} (f g : Word n) : delta f (tilt true g)=n-delta f g := by
  rw [← agreeCard]
  unfold delta
  congr 1
  ext i
  simp only [apartMem,mem_sdiff,mem_univ,true_and,tilt]
  cases f i <;> cases g i <;> decide

theorem chooseTilt {n : ℕ} (f g : Word n) : ∃ t : Bool, delta f (tilt t g)=pd f g := by
  unfold pd
  by_cases h : delta f g≤n-delta f g
  · exact ⟨false,by rw [tiltNeutral,min_eq_left h]⟩
  · exact ⟨true,by rw [tiltComplement,min_eq_right (by omega)]⟩

theorem pdLeTilt {n : ℕ} (f g : Word n) (t : Bool) : pd f g≤delta f (tilt t g) := by
  cases t
  · rw [tiltNeutral]; exact min_le_left _ _
  · rw [tiltComplement]; exact min_le_right _ _

theorem trianglePD {n : ℕ} (f g u : Word n) : pd f u≤pd f g+pd g u := by
  obtain ⟨a,ha⟩ := chooseTilt f g
  obtain ⟨b,hb⟩ := chooseTilt g u
  calc
    _ ≤ delta f (tilt (xor a b) u) := pdLeTilt _ _ _
    _ ≤ delta f (tilt a g)+delta (tilt a g) (tilt a (tilt b u)) := by
      rw [← tiltTwice]
      exact triangleDelta _ _ _
    _ = _ := by rw [tiltPreserve,ha,hb]

theorem gapPD {n r : ℕ} (hn : 124*r < n) (E : Rows n) (f g : Word n)
    (hf : loose E r f) (hg : loose E r g) (near : pd f g≤3*r) : pd f g≤2*r := by
  by_contra absent
  obtain ⟨a,b⟩ := farPair E f g hf hg (by omega)
  have d := deltaBound f g
  unfold pd at near
  omega

def spin (a : Bool) : ℤ := if a then -1 else 1

theorem spinSquare (a : Bool) : (spin a)^2 = 1 := by cases a <;> decide

theorem spinPair (a b : Bool) :
    spin a*spin b=1-2*(if a≠b then (1:ℤ) else 0) := by cases a <;> cases b <;> decide

def corr {n : ℕ} (a b : Word n) : ℤ := ∑ j : Fin n,spin (a j)*spin (b j)

theorem corrDistance {n : ℕ} (a b : Word n) : corr a b=(n:ℤ)-2*(delta a b:ℤ) := by
  have ind : (∑ j : Fin n,if a j≠b j then (1:ℤ) else 0)=(delta a b:ℤ) := by
    rw [← sum_filter]
    have eq : (univ.filter fun j => a j≠b j)=apart a b := by ext j; simp [apartMem]
    rw [eq]
    simp [delta]
  simp only [corr,spinPair,sum_sub_distrib,← mul_sum,ind,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem rowScore {n r : ℕ} (E : Rows n) (f : Word n) (v : Fin n) (good : v∉bad E r f) :
    (n:ℤ)-3*(r:ℤ) ≤ 2*corr (E v) (predicted f v) := by
  have h := goodRow good
  have eq : delta (E v) (predicted f v)=err E univ f v := rfl
  rw [corrDistance,eq]
  omega

theorem crossScore {n r : ℕ} (E : Rows n) (f g : Word n) (hf : loose E r f) (hg : loose E r g)
    (far : 2*r < pd f g) (v : Fin n) :
    corr (predicted f v) (predicted g v) ≤ 3*(r:ℤ) := by
  obtain ⟨l,u⟩ := farPair E f g hf hg far
  have hi := deltaBound f g
  rw [corrDistance]
  by_cases h : f v=g v
  · rw [show delta (predicted f v) (predicted g v)=delta f g from congrArg Finset.card (matchRow _ _ _ h)]
    omega
  · rw [show delta (predicted f v) (predicted g v)=n-delta f g from
      (congrArg Finset.card (mismatchRow _ _ _ h)).trans (agreeCard _ _)]
    omega

def energyAt {n : ℕ} (w : Word n) (p : Fin 4→Word n) (j : Fin n) : ℤ :=
  (2*spin (w j) - (spin (p 0 j)+spin (p 1 j)+spin (p 2 j)+spin (p 3 j)))^2

theorem energyIdentity {n : ℕ} (w : Word n) (p : Fin 4→Word n) :
    (∑ j : Fin n,energyAt w p j) =
      8*(n:ℤ)-4*(corr w (p 0)+corr w (p 1)+corr w (p 2)+corr w (p 3)) +
        2*(corr (p 0) (p 1)+corr (p 0) (p 2)+corr (p 0) (p 3)+
          corr (p 1) (p 2)+corr (p 1) (p 3)+corr (p 2) (p 3)) := by
  have h (j : Fin n) :
      energyAt w p j=8-4*(spin (w j)*spin (p 0 j)+spin (w j)*spin (p 1 j)+
        spin (w j)*spin (p 2 j)+spin (w j)*spin (p 3 j)) +
        2*(spin (p 0 j)*spin (p 1 j)+spin (p 0 j)*spin (p 2 j)+spin (p 0 j)*spin (p 3 j)+
          spin (p 1 j)*spin (p 2 j)+spin (p 1 j)*spin (p 3 j)+spin (p 2 j)*spin (p 3 j)) := by
    unfold energyAt
    have s0 := spinSquare (w j)
    have s1 := spinSquare (p 0 j)
    have s2 := spinSquare (p 1 j)
    have s3 := spinSquare (p 2 j)
    have s4 := spinSquare (p 3 j)
    linear_combination 4*s0+s1+s2+s3+s4
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,corr]
  ring

theorem energyCap {n r : ℕ} (E : Rows n) (F : Fin 4→Word n)
    (hf : ∀ i,loose E r (F i)) (hp : ∀ i j,i≠j → 2*r < pd (F i) (F j))
    (v : Fin n) (hv : ∀ i,v∉bad E r (F i)) :
    (∑ j : Fin n,energyAt (E v) (fun i => predicted (F i) v) j)≤60*(r:ℤ) := by
  rw [energyIdentity]
  have a (i : Fin 4) := rowScore E (F i) v (hv i)
  have b (i j : Fin 4) (ne : i≠j) :=
    crossScore E (F i) (F j) (hf i) (hf j) (hp i j ne) v
  have a0 := a 0
  have a1 := a 1
  have a2 := a 2
  have a3 := a 3
  have b01 := b 0 1 (by decide)
  have b02 := b 0 2 (by decide)
  have b03 := b 0 3 (by decide)
  have b12 := b 1 2 (by decide)
  have b13 := b 1 3 (by decide)
  have b23 := b 2 3 (by decide)
  omega

noncomputable def shape {n : ℕ} (F : Fin 4→Word n) (v : Fin n) : Fin 3→Bool :=
  fun i => @decide (F 0 v≠F i.succ v) (Classical.propDecidable _)

theorem boolEquality (a b : Bool) (h : a=true↔b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem localParity : ∀ a b c d : Bool, (a≠b ↔ c≠d) → (a≠c ↔ b≠d) := by decide

theorem sameShape {n : ℕ} (F : Fin 4→Word n) (v j : Fin n) (h : shape F v=shape F j) :
    ∀ i : Fin 4,predicted (F i) v j=predicted (F 0) v j := by
  intro i
  refine Fin.cases rfl (fun k => ?_) i
  apply boolEquality
  rw [predictedTrue,predictedTrue]
  have h' : (F 0 v≠F k.succ v) ↔ (F 0 j≠F k.succ j) := by
    have v' : shape F v k=true ↔ F 0 v≠F k.succ v := by simp [shape]
    have j' : shape F j k=true ↔ F 0 j≠F k.succ j := by simp [shape]
    rw [← v',← j',h]
  exact (localParity _ _ _ _ h').symm

theorem alignedEnergy : ∀ a b : Bool, 4≤(2*spin a-(spin b+spin b+spin b+spin b))^2 := by decide

theorem bucketCap {n r : ℕ} (E : Rows n) (F : Fin 4→Word n)
    (hf : ∀ i,loose E r (F i)) (hp : ∀ i j,i≠j → 2*r < pd (F i) (F j))
    (G : Vert n) (good : ∀ v∈G,∀ i,v∉bad E r (F i)) (b : Fin 3→Bool) :
    (G.filter (fun v => shape F v=b)).card≤15*r := by
  classical
  let T := G.filter (fun v => shape F v=b)
  change T.card≤_
  by_cases h : T.Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨vg,vb⟩ := mem_filter.mp hv
    have score := energyCap E F hf hp v (good v vg)
    have each (j : Fin n) (hj : j∈T) : 4 ≤ energyAt (E v) (fun i => predicted (F i) v) j := by
      have eq := sameShape F v j (vb.trans (mem_filter.mp hj).2.symm)
      unfold energyAt
      simpa only [eq 1,eq 2,eq 3] using alignedEnergy (E v j) (predicted (F 0) v j)
    have aa : 4*(T.card:ℤ)≤∑ j : Fin n,energyAt (E v) (fun i => predicted (F i) v) j := by
      calc
        _ = ∑ _ ∈ T,(4:ℤ) := by simp [mul_comm]
        _ ≤ ∑ j ∈ T,energyAt (E v) (fun i => predicted (F i) v) j :=
          sum_le_sum (fun j hj => each j hj)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem fourImpossible {n r : ℕ} (hn : 124*r < n) (E : Rows n) (F : Fin 4→Word n)
    (hf : ∀ i,loose E r (F i)) (hp : ∀ i j,i≠j → 2*r < pd (F i) (F j)) : False := by
  classical
  let U := (univ : Finset (Fin 4)).biUnion (fun i => bad E r (F i))
  let G := (univ : Vert n)\U
  have capU : U.card≤4*r := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ : Fin 4 => r) (fun i _ => hf i)).trans_eq ?_)
    simp
  have good (j : Fin n) (hj : j∈G) (i : Fin 4) : j∉bad E r (F i) := by
    intro hit
    exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i,mem_univ _,hit⟩)
  have count : G.card=∑ b : Fin 3→Bool,(G.filter (fun j => shape F j=b)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have capG : G.card≤120*r := by
    rw [count]
    refine (sum_le_sum (g:=fun _ : Fin 3→Bool => 15*r) (fun b _ => bucketCap E F hf hp G good b)).trans_eq ?_
    simp
    omega
  have sum : G.card+U.card=n := by
    have h := card_sdiff_add_card_eq_card (subset_univ U)
    simpa [G] using h
  omega

theorem packing {n r : ℕ} (hn : 124*r < n) (E : Rows n) (P : Finset (Word n))
    (good : ∀ f∈P,loose E r f) (far : ∀ f∈P,∀ g∈P,f≠g → 2*r < pd f g) : P.card≤3 := by
  by_contra hb
  have enough : 4≤P.card := by omega
  let e : ↥P ≃ Fin P.card := Fintype.equivOfCardEq (by simp)
  let F (i : Fin 4) := (e.symm (i.castLE enough)).val
  have mem (i : Fin 4) : F i∈P := (e.symm _).property
  have inj : Function.Injective F := by
    intro i j h
    have cast : i.castLE enough=j.castLE enough := e.symm.injective (Subtype.ext h)
    exact Fin.ext (congrArg (fun x : Fin P.card => x.val) cast)
  exact fourImpossible hn E F (fun i => good _ (mem i))
    (fun i j ne => far _ (mem i) _ (mem j) (fun h => ne (inj h)))

theorem covering {n r : ℕ} (hn : 124*r < n) (E : Rows n) (B P : Finset (Word n))
    (good : ∀ g∈B,loose E r g) (near : ∀ f,feasible E r f → ∃ g∈B,pd f g≤r)
    (sub : P⊆B) (apartP : ∀ f∈P,∀ g∈P,f≠g → 2*r < pd f g)
    (cover : ∀ g∈B,∃ u∈P,pd g u≤2*r) :
    P.card≤3 ∧ ∀ f,feasible E r f → ∃ u∈P,pd f u≤2*r := by
  refine ⟨packing hn E P (fun f h => good f (sub h)) apartP,?_⟩
  intro f h
  obtain ⟨g,gm,fg⟩ := near f h
  obtain ⟨u,um,gu⟩ := cover g gm
  refine ⟨u,um,gapPD hn E f u (feasibleLoose E f h) (good u (sub um)) ?_⟩
  have t := trianglePD f g u
  omega

end PEqualNP.Outside.L_pcx_704_aux

open PEqualNP.Outside.L_pcx_704_aux in
theorem PEqualNP.Outside.L_pcx_704 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n r : ℕ, 124*r < n → ∀ E : Fin n → Fin n → Bool,
    let V : Finset (Fin n) := Finset.univ
    let C : Finset (Fin n → Bool) := Finset.univ
    let err := fun (H : Finset (Fin n)) (f : Fin n → Bool) (v : Fin n) =>
      (H.filter (fun j => E v j ≠ decide (f v ≠ f j))).card
    let delta := fun (f g : Fin n → Bool) => (V.filter (fun v => f v ≠ g v)).card
    let pd := fun (f g : Fin n → Bool) => min (delta f g) (n-delta f g)
    let loose := fun (f : Fin n → Bool) =>
      (V.filter (fun v => n+3*r < 4*err V f v)).card ≤ r
    let feasible := fun (f : Fin n → Bool) => ∃ X : Finset (Fin n), X.card ≤ r ∧
      ∀ v ∈ V \ X, 4*err (V \ X) f v ≤ (V \ X).card
    (∀ f ∈ C, ∀ g ∈ C, loose f → loose g → 2*r < pd f g →
      n ≤ 2*delta f g+3*r ∧ 2*delta f g ≤ n+3*r) ∧
    (∀ P : Finset (Fin n → Bool), (∀ f ∈ P, loose f) →
      (∀ f ∈ P, ∀ g ∈ P, f ≠ g → 2*r < pd f g) → P.card ≤ 3) ∧
    ∀ B : Finset (Fin n → Bool), (∀ g ∈ B, loose g) →
      (∀ f ∈ C, feasible f → ∃ g ∈ B, pd f g ≤ r) →
      ∀ P : Finset (Fin n → Bool), P ⊆ B →
        (∀ f ∈ P, ∀ g ∈ P, f ≠ g → 2*r < pd f g) →
        (∀ g ∈ B, ∃ u ∈ P, pd g u ≤ 2*r) →
        P.card ≤ 3 ∧ ∀ f ∈ C, feasible f → ∃ u ∈ P, pd f u ≤ 2*r := by
  intro n r hn E
  refine ⟨fun f _ g _ => farPair E f g,packing hn E,?_⟩
  intro B good near P sub sep wide
  obtain ⟨a,b⟩ := covering hn E B P good (fun f h => near f (wordMem f) h) sub sep wide
  exact ⟨a,fun f _ h => b f h⟩
