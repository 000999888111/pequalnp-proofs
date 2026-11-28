import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57948

section ReductionSection
-- The robustness reduction is adapted from lean/PEqualNP/Outside/L_lib_1461.lean
-- at 8bdab62095bc6de2795c72c67856e04947df1386.
open scoped BigOperators Classical
abbrev W (n : ℕ) := Finset (Fin n)
def lows (i : Fin n) := Finset.univ.filter (fun x : W n => i∉x)
theorem lowMem (i : Fin n) (x : W n) : x∈lows i ↔ i∉x := by simp [lows]
theorem lowCount (i : Fin n) : (lows i).card=2^(n-1) := by
  have eq : lows i=(Finset.univ.erase i).powerset := by
    ext x
    simp only [lowMem,Finset.mem_powerset]
    constructor
    · intro no j h; exact Finset.mem_erase.mpr ⟨fun eq => no (eq ▸ h),Finset.mem_univ _⟩
    · intro sub hi; exact (Finset.mem_erase.mp (sub hi)).1 rfl
  simp [eq,Finset.card_erase_of_mem]
theorem splitSum (i : Fin n) (f : W n → ℕ) : ∑x,f x=(lows i).sum (fun x => f x+f (insert i x)) := by
  classical
  let U := (lows i).image (insert i)
  have split : (Finset.univ : Finset (W n))=lows i ∪ U := by
    ext x; simp only [Finset.mem_univ,true_iff,Finset.mem_union,lowMem]
    by_cases h : i∈x
    · exact Or.inr (Finset.mem_image.mpr ⟨x.erase i,(lowMem ..).mpr (by simp),Finset.insert_erase h⟩)
    · exact Or.inl h
  have dis : Disjoint (lows i) U := by
    apply Finset.disjoint_left.mpr; intro x hx h
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp h
    exact (lowMem ..).mp hx (Finset.mem_insert_self ..)
  have inj {x y : W n} (a : x∈lows i) (b : y∈lows i) (eq : insert i x=insert i y) : x=y := by
    simpa [Finset.erase_insert ((lowMem ..).mp a),Finset.erase_insert ((lowMem ..).mp b)] using congrArg (fun z : W n => z.erase i) eq
  rw [split,Finset.sum_union dis,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_image (fun _ => fun a _ b eq => inj a b eq)
def pairs (w : W n → ℕ) (i : Fin n) := (lows i).sum (fun x => min (w x) (w (insert i x)))
def gap (w : W n → ℕ) (i : Fin n) (x : W n) := (w x-w (insert i x))+(w (insert i x)-w x)
theorem massId (w : W n → ℕ) (i : Fin n) : ∑x,w x=2*pairs w i+(lows i).sum (gap w i) := by
  rw [splitSum i,pairs,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  unfold gap; omega
def freq (row : Fin m → W n) (x : W n) := (Finset.univ.filter (fun j => row j=x)).card
def kept (row : Fin m → W n) (lost : Finset (Fin m)) := (Finset.univ\lost).image row
def flipPair (A : Finset (W n)) (i : Fin n) := ∃x∈lows i,x∈A ∧ insert i x∈A
theorem allRows (row : Fin m → W n) : ∑x,freq row x=m := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ row
  simpa [freq] using h
theorem realize (w : W n → ℕ) (total : ∑x,w x=m) : ∃ row : Fin m → W n, ∀x,freq row x=w x := by
  classical
  let K := (x : W n) × Fin (w x)
  let e : K ≃ Fin m := Fintype.equivFinOfCardEq (by simpa [K,Fintype.card_sigma] using total)
  let row (j : Fin m) := (e.symm j).1
  refine ⟨row,?_⟩
  intro x
  let slot : Fin (w x) ↪ Fin m := ⟨fun b => e ⟨x,b⟩,fun a b h => by exact Fin.ext (congrArg (fun z : K => z.2.val) (e.injective h))⟩
  have eq : Finset.univ.filter (fun j => row j=x)=Finset.univ.map slot := by
    ext j; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      obtain ⟨⟨z,b⟩,rfl⟩ := e.surjective j
      change (e.symm (e ⟨z,b⟩)).1=x at h; simp only [Equiv.symm_apply_apply] at h; subst z
      exact ⟨b,rfl⟩
    · rintro ⟨b,rfl⟩; change (e.symm (e ⟨x,b⟩)).1=x; simp
  unfold freq; rw [eq]; simp
theorem eraseIff (row : Fin m → W n) (d : ℕ) (i : Fin n) :
    (∀ lost : Finset (Fin m),lost.card≤d → flipPair (kept row lost) i) ↔ d+1≤pairs (freq row) i := by
  classical
  let fibre (x : W n) := Finset.univ.filter (fun j => row j=x)
  let pick (s : W n → Prop) (x : W n) := if s x then x else insert i x
  let cut (s : W n → Prop) := Finset.univ.filter (fun j => row j ∈ (lows i).image (pick s))
  have inj (s) {x y : W n} (hx : x∈lows i) (hy : y∈lows i) (e : pick s x=pick s y) : x=y := by
    have h (z) (hz : z∈lows i) : (pick s z).erase i=z := by
      have no := (lowMem ..).mp hz
      by_cases p : s z <;> simp [pick,p,Finset.erase_eq_of_notMem no,Finset.erase_insert no]
    exact (h x hx).symm.trans ((congrArg (fun z : W n => z.erase i) e).trans (h y hy))
  have cost s : (cut s).card=(lows i).sum (fun x => freq row (pick s x)) := by
    unfold cut
    rw [←Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_image (fun a ha b hb e => inj s ha hb e)]
    rfl
  have survives (lost) (x : W n) : x∈kept row lost ↔ ¬ fibre x ⊆ lost := by
    simp only [kept,Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,live,rfl⟩ sub; exact live (sub (by simp [fibre]))
    · intro fail
      obtain ⟨j,inF,no⟩ := Finset.not_subset.mp fail
      exact ⟨j,no,(Finset.mem_filter.mp inF).2⟩
  constructor
  · intro robust; by_contra! low
    let s (x : W n) := freq row x≤freq row (insert i x)
    have budget : (cut s).card≤d := by
      rw [cost]; have h x : freq row (pick s x)=min (freq row x) (freq row (insert i x)) := by
        by_cases p : s x <;> simp only [pick,p,ite_true,ite_false]
        · exact (min_eq_left p).symm
        · exact (min_eq_right (Nat.le_of_not_ge p)).symm
      simpa only [h,pairs] using Nat.le_of_lt_succ low
    obtain ⟨x,hx,l,r⟩ := robust _ budget
    have dead : fibre (pick s x) ⊆ cut s := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2 ▸ Finset.mem_image_of_mem _ hx⟩
    by_cases p : s x
    · exact (survives _ _).mp l (by simpa [pick,p] using dead)
    · exact (survives _ _).mp r (by simpa [pick,p] using dead)
  · intro large lost budget; by_contra fail
    let s (x : W n) := fibre x ⊆ lost
    have dead (x) (hx : x∈lows i) : fibre (pick s x)⊆lost := by
      by_cases p : s x
      · simp only [pick,if_pos p]; exact p
      · simp only [pick,p,ite_false]; by_contra ok
        exact fail ⟨_,hx,(survives _ _).mpr p,(survives _ _).mpr ok⟩
    have sub : cut s ⊆ lost := by
      intro j hj
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
      exact dead x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩)
    have lb : pairs (freq row) i ≤ (cut s).card := by
      rw [cost]; apply Finset.sum_le_sum; intro x _
      by_cases p : s x <;> simp [pick,p]
    exact (Nat.not_lt_of_ge (((Finset.card_le_card sub).trans budget))) (large.trans lb)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphSeedSamples
open scoped Classical
noncomputable def L (S : W n) := (bank ∅ S).toList
def Has (A : Finset (W n)) (S : W n) (p : ℕ) := ∃ C : Circuit, Monotone2 C ∧
    NestedCover.ReadsBack (L S).length C ∧ C.output<(L S).length+C.size ∧ C.size≤p ∧
    ∀ i : Fin n, ∃ j<(L S).length+C.size,∀x∈A,(C.wires ((L S).map (fun f => f x))).getD j false=inv i x
theorem budgetless (A : Finset (W n)) (S : W n) :
    (∃p,Has A S p) ↔ fits A (L S) (Finset.univ.image inv) := by
  constructor
  · rintro ⟨p,C,mo,rb,out,_,reads⟩
    refine ⟨C,mo,rb,out,?_⟩
    intro f hf; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf; exact reads i
  · rintro ⟨C,mo,rb,out,reads⟩
    exact ⟨C.size,C,mo,rb,out,le_rfl,fun i => reads _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
theorem emptyCircuit (A : Finset (W n)) (p : ℕ) : Has A Finset.univ p := by
  classical
  let S : W n := Finset.univ
  have zero : (fun _ : W n => false)∈L S := by simp [L,bank]
  refine ⟨⟨[],0⟩,by simp [Monotone2],by simp [NestedCover.ReadsBack],?_,Nat.zero_le _,?_⟩
  · change 0<(L S).length+0
    have := List.length_pos_of_mem zero; omega
  · intro i
    have hi : inv i∈L S := Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hi
    refine ⟨j,by simpa [Circuit.size,L,S] using hj,?_⟩
    intro x _
    change ((L S).map (fun f => f x)).getD j false=inv i x
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,hj,eq]

theorem detects (A : Finset (W n)) :
    (∀S p,Has A S p ↔ S=Finset.univ) ↔ ∀i,flipPair A i := by
  classical
  let E : Finset (Fin n × Fin n) := ∅
  have cls (V : W n) : (∀ e∈E,e.1∈V ↔ e.2∈V) ↔ ∀i j : Fin n,id i=id j → (i∈V ↔ j∈V) := by simp [E]
  have th := (PEqualNP.GraphSeedSamples.criterion n n E id Function.surjective_id cls (Finset.univ.image inv)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 A
  change preserves A E id (Finset.univ.image inv) ↔ tested A id at th
  have blockEq (i : Fin n) : block id i={i} := by ext j; simp [block]
  have cv (S : W n) : cover id S ↔ S=Finset.univ := by simp [cover,Finset.eq_univ_iff_forall]
  have test : tested A id ↔ ∀i,flipPair A i := by
    simp only [tested,blockEq,Finset.disjoint_singleton_right,Finset.union_singleton,flipPair,lowMem]
    constructor <;> intro H i <;> obtain ⟨x,h1,h2,h3⟩ := H i <;> exact ⟨x,h2,h1,h3⟩
  rw [←test,←th]
  constructor
  · intro h S
    rw [cv]; change fits A (L S) _ ↔ _
    rw [←budgetless]; exact ⟨fun ⟨p,hp⟩ => (h _ _).mp hp,fun eq => ⟨0,(h _ _).mpr eq⟩⟩
  · intro h S p
    constructor
    · intro hh; exact (cv _).mp ((h S).mp ((budgetless ..).mp ⟨p,hh⟩))
    · rintro rfl; exact emptyCircuit .. 
def Robust (d : ℕ) (row : Fin m → W n) := ∀lost : Finset (Fin m), lost.card≤d → ∀S p, Has (kept row lost) S p ↔ S=Finset.univ
theorem robust (row : Fin m → W n) (d : ℕ) : Robust d row ↔ ∀i,d+1≤pairs (freq row) i := by
  constructor
  · intro h i; apply (eraseIff row d i).mp; intro z small; exact (detects _).mp (h z small) i
  · intro h z small; apply (detects _).mpr; intro i; exact (eraseIff row d i).mpr (h i) z small
open PEqualNP.GraphSeedSamples PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def truth (P : Prop) := @decide P (Classical.propDecidable P)
theorem sameTruth (P : Prop) (d : Decidable P) : @decide P d=truth P := by unfold truth; congr 1
noncomputable def chooseF {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem normFilter {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) : @Finset.filter α P d A=chooseF P A := by
  ext j; simp only [chooseF,Finset.mem_filter]
def inserted (i : Fin n) (A : W n) := insert i A
theorem sameInsert (d : DecidableEq (Fin n)) (i : Fin n) (A : W n) :
    @Insert.insert _ _ (@Finset.instInsert _ d) i A=inserted i A := by ext j; simp only [inserted,Finset.mem_insert]
theorem onRows (row : Fin m → W n) (lost : Finset (Fin m)) (S : W n) (p : ℕ) :
    Has (kept row lost) S p ↔ ∃ C : Circuit,Monotone2 C ∧ NestedCover.ReadsBack (L S).length C ∧
      C.output<(L S).length+C.size ∧ C.size≤p ∧ ∀i,∃j<(L S).length+C.size,∀z∉lost,
        (C.wires ((L S).map (fun g => g (row z)))).getD j false=inv i (row z) := by
  simp only [Has,kept,Finset.forall_mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and]
theorem postedReduction : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  ∀ (m : Nat) (row : Fin m → W), keeps m row ↔ ∀ i : Fin n, 3 ≤ pairs (freq row) i := by
  classical
  intro n W' keeps' m row
  rw [←robust row 2]
  unfold keeps' Robust
  apply forall_congr'; intro z
  refine imp_congr (by omega) ?_
  apply forall_congr'; intro S
  apply forall_congr'; intro p
  refine iff_congr ?_ Iff.rfl
  rw [onRows]
  dsimp only [W']
  generalize hl : Finset.toList _ = actual
  have eneg (i : Fin n) (x : W n) (h : Decidable (i∈x)) : (!(@decide (i∈x) h))=inv i x := by
      by_cases hit : i∈x <;> simp [hit,inv]
  have eb (i : Fin n) (h : ∀ x : W n,Decidable (i∈x)) : (fun x => @decide (i∈x) (h x))=bit i := by
      funext x; apply Bool.eq_iff_iff.mpr; simp [bit]
  have bt (i : Fin n) : bit i=(fun x : W n => truth (i∈x)) := by
      funext x; simp only [bit,sameTruth]
  have eq : actual=L S := by
      rw [←hl]
      unfold L
      congr 1
      ext f
      simp only [bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.image_empty,
        Finset.notMem_empty,or_false,Finset.mem_univ,true_and,eneg,eb]
      simp only [bt,sameTruth]
  rw [eq]
  simp only [eneg]
end ReductionSection

section CoordinateSortSection
open scoped BigOperators Classical

abbrev Cube (n : Nat) := Finset (Fin n)

def sortCoord (j : Fin n) (w : Cube n → Nat) (x : Cube n) : Nat :=
  if j ∈ x then min (w (x.erase j)) (w x) else max (w x) (w (insert j x))

def SortedCoord (j : Fin n) (w : Cube n → Nat) : Prop :=
  ∀ x, j ∉ x → w (insert j x) ≤ w x

lemma sortCoord_low (j : Fin n) (w : Cube n → Nat) (x : Cube n) (h : j ∉ x) :
    sortCoord j w x = max (w x) (w (insert j x)) := by simp [sortCoord, h]

lemma sortCoord_high (j : Fin n) (w : Cube n → Nat) (x : Cube n) (h : j ∉ x) :
    sortCoord j w (insert j x) = min (w x) (w (insert j x)) := by
  simp [sortCoord, Finset.erase_insert h]

lemma sorted_self (j : Fin n) (w : Cube n → Nat) : SortedCoord j (sortCoord j w) := by
  intro x hx
  rw [sortCoord_low _ _ _ hx, sortCoord_high _ _ _ hx]
  exact (min_le_left ..).trans (le_max_left ..)

lemma sorted_other {i j : Fin n} (hij : i ≠ j) {w : Cube n → Nat}
    (hw : SortedCoord i w) : SortedCoord i (sortCoord j w) := by
  intro x hx
  by_cases hj : j ∈ x
  · have hix : i ∉ x.erase j := fun h => hx (Finset.mem_of_mem_erase h)
    have hji : j ∈ insert i x := Finset.mem_insert_of_mem hj
    simp only [sortCoord, if_pos hj, if_pos hji, Finset.erase_insert_of_ne hij]
    exact min_le_min (hw _ hix) (hw _ hx)
  · have hji : j ∉ insert i x := by simp [hij.symm, hj]
    have hxi : i ∉ insert j x := by simp [hij, hx]
    rw [sortCoord_low _ _ _ hji, sortCoord_low _ _ _ hj, Finset.insert_comm j i]
    exact max_le_max (hw _ hx) (hw _ hxi)

lemma sortCoord_uncross (a b c d : Nat) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by
  simp only [min_def, max_def]
  split_ifs <;> omega

lemma sortCoord_mass (j : Fin n) (w : Cube n → Nat) :
    ∑ x, sortCoord j w x = ∑ x, w x := by
  rw [splitSum j (sortCoord j w), splitSum j w]
  apply Finset.sum_congr rfl
  intro x hx
  have no := (lowMem j x).mp hx
  rw [sortCoord_low _ _ _ no, sortCoord_high _ _ _ no]
  omega

lemma pairs_sum (i : Fin n) (w : Cube n → Nat) :
    pairs w i = ∑ x, if i ∉ x then min (w x) (w (insert i x)) else 0 := by
  unfold pairs lows
  rw [Finset.sum_filter]

def fiberEdge (i j : Fin n) (w : Cube n → Nat) (x : Cube n) : Nat :=
  (if i ∉ x then min (w x) (w (insert i x)) else 0) +
  (if i ∉ insert j x then min (w (insert j x)) (w (insert i (insert j x))) else 0)

lemma pairs_fiber (i j : Fin n) (w : Cube n → Nat) :
    pairs w i = (lows j).sum (fiberEdge i j w) := by
  rw [pairs_sum, splitSum j]
  rfl

lemma sort_fiber_le {i j : Fin n} (h : i ≠ j) (w : Cube n → Nat)
    {x : Cube n} (hj : j ∉ x) :
    fiberEdge i j w x ≤ fiberEdge i j (sortCoord j w) x := by
  unfold fiberEdge
  by_cases hi : i ∈ x
  · simp [hi, Finset.mem_insert_of_mem hi]
  · have hi' : i ∉ insert j x := by simp [h, hi]
    have hj' : j ∉ insert i x := by simp [Ne.symm h, hj]
    simp only [if_pos hi, if_pos hi', sortCoord_low _ _ _ hj, sortCoord_low _ _ _ hj']
    rw [Finset.insert_comm i j x, sortCoord_high _ _ _ hj, sortCoord_high _ _ _ hj']
    exact sortCoord_uncross ..

lemma sort_fiber_exact {i j : Fin n} (h : i ≠ j) (w : Cube n → Nat)
    (e : pairs w i = pairs (sortCoord j w) i) {x : Cube n} (hj : j ∉ x) :
    fiberEdge i j w x = fiberEdge i j (sortCoord j w) x := by
  rw [pairs_fiber i j, pairs_fiber i j] at e
  exact (Finset.sum_eq_sum_iff_of_le (fun _ hx => sort_fiber_le h w ((lowMem ..).mp hx))).mp
    e x ((lowMem ..).mpr hj)

lemma sortCoord_pairs (i j : Fin n) (w : Cube n → Nat) :
    pairs w i ≤ pairs (sortCoord j w) i := by
  classical
  by_cases h : i = j
  · subst j
    apply Finset.sum_le_sum
    intro x hx
    have no := (lowMem i x).mp hx
    rw [sortCoord_low _ _ _ no, sortCoord_high _ _ _ no,
      min_eq_right ((min_le_left ..).trans (le_max_left ..))]
  · rw [pairs_fiber i j, pairs_fiber i j]
    exact Finset.sum_le_sum (fun _ hx => sort_fiber_le h w ((lowMem ..).mp hx))

lemma sorted_antitone {w : Cube n → Nat} (h : ∀ i, SortedCoord i w) : Antitone w := by
  intro a b hab
  have add (t : Cube n) : w (a ∪ t) ≤ w a := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t fresh ih =>
        rw [Finset.union_insert]
        by_cases hit : i ∈ a ∪ t
        · simpa [Finset.insert_eq_of_mem hit] using ih
        · exact (h i _ hit).trans ih
  simpa [Finset.union_eq_right.mpr hab] using add b

lemma sortCoord_reflect_one (j : Fin n) (w : Cube n → Nat)
    (h : ∀ x, sortCoord j w x ≤ 1) : ∀ x, w x ≤ 1 := by
  intro x
  by_cases hit : j ∈ x
  · have hs := h (x.erase j)
    rw [sortCoord_low _ _ _ (Finset.notMem_erase j x), Finset.insert_erase hit] at hs
    exact (le_max_right ..).trans hs
  · have hs := h x
    rw [sortCoord_low _ _ _ hit] at hs
    exact (le_max_left ..).trans hs

lemma sorts_exists (w : Cube n → Nat) (l : List (Fin n)) :
    ∃ v : Cube n → Nat, (∀ j ∈ l, SortedCoord j v) ∧
      (∑ x, v x) = ∑ x, w x ∧ (∀ j, pairs w j ≤ pairs v j) ∧
      ((∀ x, v x ≤ 1) → ∀ x, w x ≤ 1) := by
  induction l with
  | nil => exact ⟨w, by simp, rfl, fun _ => le_rfl, id⟩
  | cons j l ih =>
      obtain ⟨v,hv,m,p,r⟩ := ih
      refine ⟨sortCoord j v, ?_, (sortCoord_mass j v).trans m,
        fun i => (p i).trans (sortCoord_pairs i j v), fun h => r (sortCoord_reflect_one j v h)⟩
      intro i hi
      by_cases e : i = j
      · subst i
        exact sorted_self _ _
      · exact sorted_other e (hv i ((List.mem_cons.mp hi).resolve_left e))

lemma compressed (w : Cube n → Nat) :
    ∃ v : Cube n → Nat, Antitone v ∧ (∑ x, v x) = ∑ x, w x ∧
      (∀ j, pairs w j ≤ pairs v j) ∧ ((∀ x, v x ≤ 1) → ∀ x, w x ≤ 1) := by
  obtain ⟨v,s,m,p,r⟩ := sorts_exists w (List.finRange n)
  exact ⟨v, sorted_antitone (fun i => s i (List.mem_finRange i)), m,p,r⟩
end CoordinateSortSection

section DownsetLinkSection
open scoped BigOperators Classical

noncomputable def link (w : W n → Nat) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j ≠ i ∧ 0 < w {i,j})

lemma link_mem {w : W n → Nat} {i j : Fin n} :
    j ∈ link w i ↔ j ≠ i ∧ 0 < w {i,j} := by simp [link]

lemma edge_endpoint_subset_link {w : W n → Nat} (hw : Antitone w) {i : Fin n}
    {x : W n} (hi : i ∉ x) (hp : 0 < w (insert i x)) : x ⊆ link w i := by
  intro j hj
  refine link_mem.mpr ⟨fun e => hi (e ▸ hj), hp.trans_le (hw ?_)⟩
  simp [Finset.insert_subset_iff, hj]

lemma sorted_pairs {w : W n → Nat} (hw : Antitone w) (i : Fin n) :
    pairs w i = (lows i).sum (fun x => w (insert i x)) := by
  unfold pairs
  apply Finset.sum_congr rfl
  intro x _
  exact min_eq_right (hw (Finset.subset_insert i x))

lemma singleton_pos {w : W n → Nat} (hw : Antitone w) (i : Fin n)
    (h : 3 ≤ pairs w i) : 0 < w {i} := by
  by_contra! hz
  have z : pairs w i = 0 := by
    rw [sorted_pairs hw i]
    apply Finset.sum_eq_zero
    intro x _
    have le := hw (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i x))
    omega
  omega

lemma link_bound {w : W n → Nat} (hw : Antitone w) (i : Fin n)
    (h : 3 ≤ pairs w i) : 3 ≤ w {i} + (link w i).card := by
  have pos := singleton_pos hw i h
  by_contra! lt
  classical
  have lc : (link w i).card ≤ 1 := by omega
  have sums : pairs w i ≤ ((link w i).powerset).card * w {i} := by
    rw [sorted_pairs hw i]
    have subset : (lows i).filter (fun x => 0 < w (insert i x)) ⊆ (link w i).powerset := by
      intro x hx
      obtain ⟨low,hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_powerset.mpr (edge_endpoint_subset_link hw ((lowMem i x).mp low) hp)
    calc
      _ = ((lows i).filter (fun x => 0 < w (insert i x))).sum (fun x => w (insert i x)) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> omega
      _ ≤ ((link w i).powerset).sum (fun _ => w {i}) := by
          refine le_trans (Finset.sum_le_sum (fun x _ => hw ?_))
            (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => Nat.zero_le _))
          exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i _)
      _ = _ := by simp
  rw [Finset.card_powerset] at sums
  have alt : (link w i).card = 0 ∨ (link w i).card = 1 := by omega
  rcases alt with e | e <;> simp [e] at sums <;> omega

noncomputable def positivePairs (w : W n → Nat) : Finset (W n) :=
  Finset.univ.filter (fun x => x.card = 2 ∧ 0 < w x)

lemma link_to_pairs {w : W n → Nat} (i : Fin n) :
    (link w i).image (fun j => ({i,j} : W n)) =
      (positivePairs w).filter (fun x => i ∈ x) := by
  ext x
  simp only [Finset.mem_image, link_mem, Finset.mem_filter, positivePairs,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨ne, pos⟩, rfl⟩
    exact ⟨⟨Finset.card_eq_two.mpr ⟨i,j,Ne.symm ne,rfl⟩,pos⟩,by simp⟩
  · rintro ⟨⟨card,pos⟩,mem⟩
    obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp card
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact ⟨b,⟨Ne.symm ne,pos⟩,rfl⟩
    · rw [Finset.pair_comm] at pos ⊢
      exact ⟨a,⟨ne,pos⟩,rfl⟩

lemma link_count {w : W n → Nat} (i : Fin n) :
    (link w i).card = ((positivePairs w).filter (fun x => i ∈ x)).card := by
  rw [←link_to_pairs]
  symm
  apply Finset.card_image_of_injOn
  intro a ha b hb e
  have na := (link_mem.mp ha).1
  have nb := (link_mem.mp hb).1
  have := congrArg (fun x : W n => x.erase i) e
  simpa [Finset.erase_insert, Ne.symm na, Ne.symm nb] using this

lemma link_total (w : W n → Nat) : ∑ i, (link w i).card = 2 * (positivePairs w).card := by
  simp only [link_count, Finset.card_filter]
  rw [Finset.sum_comm]
  have c (x : W n) (hx : x ∈ positivePairs w) :
      (∑ i : Fin n, if i ∈ x then 1 else 0) = 2 := by
    rw [←Finset.card_filter]
    simpa using (Finset.mem_filter.mp hx).2.1
  rw [Finset.sum_const_nat c, Nat.mul_comm]

lemma mass_at_least_parts (w : W n → Nat) :
    w ∅ + (∑ i : Fin n, w {i}) + (positivePairs w).card ≤ ∑ x, w x := by
  classical
  let singles : Finset (W n) := Finset.univ.image (fun i : Fin n => {i})
  have singleCard {x : W n} (hx : x ∈ singles) : x.card = 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp
  have twoCard {x : W n} (hx : x ∈ positivePairs w) : x.card = 2 :=
    (Finset.mem_filter.mp hx).2.1
  have e : Disjoint ({∅} : Finset (W n)) singles := by
    rw [Finset.disjoint_singleton_left]
    intro hx
    simpa using singleCard hx
  have ds : Disjoint (({∅} : Finset (W n)) ∪ singles) (positivePairs w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    have c := twoCard hp
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [Finset.mem_singleton] at hx
      subst x
      simp at c
    · have := singleCard hx
      omega
  have singleSum : singles.sum w = ∑ i : Fin n, w {i} := by
    unfold singles
    exact Finset.sum_image (fun i _ j _ e => Finset.singleton_inj.mp e)
  calc
    _ ≤ w ∅ + (∑ i : Fin n, w {i}) + (positivePairs w).sum w := by
      apply Nat.add_le_add_left
      simpa using (Finset.sum_le_sum (s := positivePairs w)
        (f := fun _ => 1) (g := w) (fun _ hx => (Finset.mem_filter.mp hx).2.2))
    _ = ((({∅} : Finset (W n)) ∪ singles) ∪ positivePairs w).sum w := by
      rw [Finset.sum_union ds, Finset.sum_union e, Finset.sum_singleton, singleSum]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma sorted_mass {w : W n → Nat} (hn : 0 < n) (hw : Antitone w)
    (good : ∀ i, 3 ≤ pairs w i) :
    (2*n+1 ≤ ∑ x, w x) ∧
      ((∑ x, w x) = 2*n+1 → w ∅ = 1 ∧ (∀ x, w x ≤ 1) ∧ (positivePairs w).card = n) := by
  have head : 0 < w ∅ := (singleton_pos hw ⟨0,hn⟩ (good _)).trans_le (hw (Finset.empty_subset _))
  have ss : n ≤ ∑ i : Fin n, w {i} := by
    simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 1) (g := fun i => w {i}) (fun i _ => singleton_pos hw i (good i)))
  have ls : 3*n ≤ (∑ i : Fin n, w {i}) + 2*(positivePairs w).card := by
    rw [←link_total w, ←Finset.sum_add_distrib]
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun _ => 3) (g := fun i => w {i} + (link w i).card)
      (fun i _ => link_bound hw i (good i)))
  have ms := mass_at_least_parts w
  refine ⟨by omega, fun h => ⟨by omega, ?_, by omega⟩⟩
  intro x
  have := hw (Finset.empty_subset x)
  omega

lemma sorted_exact {w : W n → Nat} (hn : 0 < n) (hw : Antitone w)
    (good : ∀ i, 3 ≤ pairs w i) (hm : (∑ x, w x) = 2*n+1) :
    (∀ i, (link w i).card = 2) ∧
    (∀ x, 0 < w x ↔ x = ∅ ∨ x.card = 1 ∨ x ∈ positivePairs w) := by
  classical
  obtain ⟨head,ones,pc⟩ := (sorted_mass hn hw good).2 hm
  have sp (i : Fin n) : w {i} = 1 := by
    have := singleton_pos hw i (good i)
    have := ones {i}
    omega
  have dl (i : Fin n) : 2 ≤ (link w i).card := by
    have := link_bound hw i (good i)
    have := sp i
    omega
  have de (i : Fin n) : (link w i).card = 2 := by
    have e : ∑ j : Fin n, 2 = ∑ j : Fin n, (link w j).card := by
      simp [link_total, pc, Nat.mul_comm]
    exact Finset.sum_eq_sum_iff_of_le (fun j _ => dl j) |>.mp e i (Finset.mem_univ i) |>.symm
  refine ⟨de,?_⟩
  let a : Finset (W n) := Finset.univ.filter (fun x => 0 < w x)
  let s : Finset (W n) := Finset.univ.filter (fun x => x = ∅ ∨ x.card = 1 ∨ x ∈ positivePairs w)
  have sub : s ⊆ a := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp hx).2 with rfl | hc | hp
    · omega
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
      simp [sp]
    · exact (Finset.mem_filter.mp hp).2.2
  have ac : a.card = 2*n+1 := by
    rw [Finset.card_filter, ←hm]
    apply Finset.sum_congr rfl
    intro x _
    have := ones x
    split_ifs <;> omega
  have sc : s.card = 2*n+1 := by
    let singles : Finset (W n) := Finset.univ.image (fun i : Fin n => {i})
    have hs (x : W n) : x ∈ singles ↔ x.card = 1 := by
      simp only [singles, Finset.mem_image, Finset.mem_univ, true_and, Finset.card_eq_one, eq_comm]
    have eq : s = (({∅} : Finset (W n)) ∪ singles) ∪ positivePairs w := by
      ext x
      simp [s, hs, or_assoc]
    have e : Disjoint ({∅} : Finset (W n)) singles := by
      simp [Finset.disjoint_singleton_left, hs]
    have ds : Disjoint (({∅} : Finset (W n)) ∪ singles) (positivePairs w) := by
      apply Finset.disjoint_left.mpr
      intro x hx hp
      have hc := (Finset.mem_filter.mp hp).2.1
      rcases Finset.mem_union.mp hx with hx | hx
      · simp only [Finset.mem_singleton] at hx
        subst x
        simp at hc
      · have := (hs x).mp hx
        omega
    have c : singles.card = n := by
      unfold singles
      rw [Finset.card_image_of_injective _ (fun i j e => Finset.singleton_inj.mp e)]
      simp
    rw [eq, Finset.card_union_of_disjoint ds, Finset.card_union_of_disjoint e,
      c, pc, Finset.card_singleton]
    omega
  have e : s = a := Finset.eq_of_subset_of_card_le sub (by omega)
  intro x
  simpa [s,a] using Iff.symm (Finset.ext_iff.mp e x)

lemma sorted_exact_pairs {w : W n → Nat} (hn : 0 < n) (hw : Antitone w)
    (good : ∀ i, 3 ≤ pairs w i) (hm : (∑ x, w x) = 2*n+1) (i : Fin n) :
    pairs w i = 3 := by
  obtain ⟨_,ones,_⟩ := (sorted_mass hn hw good).2 hm
  obtain ⟨degree,support⟩ := sorted_exact hn hw good hm
  let t : Finset (W n) := insert ∅ ((link w i).image (fun j => {j}))
  have sub : (lows i).filter (fun x => 0 < w (insert i x)) ⊆ t := by
    intro x hx
    obtain ⟨low,hx⟩ := Finset.mem_filter.mp hx
    have no := (lowMem i x).mp low
    have hc : (insert i x).card = x.card+1 := Finset.card_insert_of_notMem no
    apply Finset.mem_insert.mpr
    rcases (support (insert i x)).mp hx with h | h | h
    · have := congrArg Finset.card h
      simp at this
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    · have h2 := (Finset.mem_filter.mp h).2.1
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (by omega : x.card = 1)
      exact Or.inr (Finset.mem_image.mpr
        ⟨j,(edge_endpoint_subset_link hw no hx) (Finset.mem_singleton_self j),rfl⟩)
  have tc : t.card ≤ 3 := by
    have hc := Finset.card_insert_le ∅ ((link w i).image (fun j => ({j} : W n)))
    have hl : ((link w i).image (fun j => ({j} : W n))).card ≤ (link w i).card :=
      Finset.card_image_le
    change t.card ≤ _ at hc
    have := degree i
    omega
  have le : pairs w i ≤ t.card := by
    rw [sorted_pairs hw i]
    have e : (lows i).sum (fun x => w (insert i x)) =
        ((lows i).filter (fun x => 0 < w (insert i x))).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      have := ones (insert i x)
      split_ifs <;> omega
    rw [e]
    exact Finset.card_le_card sub
  exact le_antisymm (le.trans tc) (good i)
end DownsetLinkSection

section LowArithmeticSection
open scoped BigOperators

lemma oneArithmetic (a b : Nat) (h : 3 ≤ min a b) :
    (6 ≤ a + b) ∧ (a + b ≤ 6 → a = 3 ∧ b = 3) := by
  have h₁ := le_trans h (min_le_left a b)
  have h₂ := le_trans h (min_le_right a b)
  omega

lemma twoArithmetic (a b c d : Nat)
    (h : 3 ≤ min a b + min c d) (h' : 3 ≤ min a c + min b d) :
    (7 ≤ a + b + c + d) ∧ (a + b + c + d ≤ 7 →
      (a = 1 ∧ b = 2 ∧ c = 2 ∧ d = 2) ∨
      (a = 2 ∧ b = 1 ∧ c = 2 ∧ d = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 1 ∧ d = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 2 ∧ d = 1)) := by
  simp only [min_def] at h h'
  split_ifs at h h' <;> omega

lemma univ_one : (Finset.univ : Finset (W 1)) = {∅,{0}} := by decide
lemma lows_one : lows (0 : Fin 1) = {∅} := by decide
lemma univ_two : (Finset.univ : Finset (W 2)) = {∅,{0},{1},{0,1}} := by decide
lemma lows_two_zero : lows (0 : Fin 2) = {∅,{1}} := by decide
lemma lows_two_one : lows (1 : Fin 2) = {∅,{0}} := by decide

lemma mass_one (w : W 1 → Nat) : ∑ x, w x = w ∅ + w {0} := by
  rw [univ_one]
  rw [Finset.sum_insert (by decide)]
  simp

lemma mass_two (w : W 2 → Nat) :
    ∑ x, w x = w ∅ + w {0} + w {1} + w {0,1} := by
  rw [univ_two]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]
  omega

lemma pairs_one (w : W 1 → Nat) : pairs w 0 = min (w ∅) (w {0}) := by
  simp [pairs, lows_one]

lemma pairs_two_zero (w : W 2 → Nat) :
    pairs w 0 = min (w ∅) (w {0}) + min (w {1}) (w {0,1}) := by
  unfold pairs
  rw [lows_two_zero, Finset.sum_insert (by decide)]
  simp

lemma pairs_two_one (w : W 2 → Nat) :
    pairs w 1 = min (w ∅) (w {1}) + min (w {0}) (w {0,1}) := by
  unfold pairs
  rw [lows_two_one, Finset.sum_insert (by decide)]
  simp [Finset.pair_comm (1 : Fin 2) 0]

lemma low_zero (row : Fin m → W 0) :
    (Robust 2 row ∧ (∀ (b : Nat) (other : Fin b → W 0), Robust 2 other → m ≤ b)) ↔ m = 0 := by
  constructor
  · rintro ⟨_,minimal⟩
    have := minimal 0 (fun j => j.elim0) ((robust _ _).mpr (fun i => i.elim0))
    omega
  · intro hm
    exact ⟨(robust _ _).mpr (fun i => i.elim0), fun b _ _ => by omega⟩

lemma one_class (w : W 1 → Nat) :
    ((∑ x, w x) = 6 ∧ ∀ i, 3 ≤ pairs w i) ↔ ∀ x, w x = 3 := by
  rw [mass_one]
  have forms (x : W 1) : x = ∅ ∨ x = {0} := by
    have h : x ∈ (Finset.univ : Finset (W 1)) := Finset.mem_univ _
    simpa only [univ_one, Finset.mem_insert, Finset.mem_singleton] using h
  constructor
  · rintro ⟨mass, p⟩
    have h := p 0
    rw [pairs_one] at h
    have ⟨a,b⟩ := (oneArithmetic _ _ h).2 mass.le
    intro x
    rcases forms x with rfl | rfl <;> assumption
  · intro h
    refine ⟨by simp [h],?_⟩
    intro i
    fin_cases i
    simp [pairs_one, h]

lemma low_one (row : Fin m → W 1) :
    (Robust 2 row ∧ (∀ (b : Nat) (other : Fin b → W 1), Robust 2 other → m ≤ b)) ↔
      ∀ x, freq row x = 3 := by
  have bound {b : Nat} (other : Fin b → W 1) (hr : Robust 2 other) : 6 ≤ b := by
    have h := (robust other 2).mp hr 0
    rw [pairs_one] at h
    rw [←allRows other, mass_one]
    exact (oneArithmetic _ _ h).1
  constructor
  · rintro ⟨hr,hm⟩
    let w : W 1 → Nat := fun _ => 3
    obtain ⟨s,p⟩ := (one_class w).mpr (fun _ => rfl)
    obtain ⟨other,hother⟩ := realize w s
    have upper := hm 6 other ((robust _ _).mpr (by simpa only [funext hother]))
    exact (one_class _).mp ⟨by rw [allRows]; exact le_antisymm upper (bound row hr), (robust _ _).mp hr⟩
  · intro h
    obtain ⟨mass,p⟩ := (one_class _).mpr h
    rw [allRows] at mass
    exact ⟨(robust _ _).mpr p, fun b other hother => mass ▸ bound other hother⟩

lemma forms_two (x : W 2) : x = ∅ ∨ x = {0} ∨ x = {1} ∨ x = {0,1} := by
  have h : x ∈ (Finset.univ : Finset (W 2)) := Finset.mem_univ _
  simpa only [univ_two, Finset.mem_insert, Finset.mem_singleton] using h

def twoProfile (u x : W 2) : Nat := if x = u then 1 else 2

lemma two_profile_check (u : W 2) :
    ((∑ x, twoProfile u x) = 7) ∧ ∀ i, 3 ≤ pairs (twoProfile u) i := by
  have eab : (∅ : W 2) ≠ {0} := by decide
  have eac : (∅ : W 2) ≠ {1} := by decide
  have ead : (∅ : W 2) ≠ {0,1} := by decide
  have ebc : ({0} : W 2) ≠ {1} := by decide
  have ebd : ({0} : W 2) ≠ {0,1} := by decide
  have ecd : ({1} : W 2) ≠ {0,1} := by decide
  refine ⟨?_,?_⟩
  · rw [mass_two]
    rcases forms_two u with rfl | rfl | rfl | rfl <;>
      simp [twoProfile, eab, eac, ead, ebc, ebd, ecd,
        eab.symm, eac.symm, ead.symm, ebc.symm, ebd.symm, ecd.symm]
  · intro i
    fin_cases i
    · change 3 ≤ pairs _ (0 : Fin 2)
      rw [pairs_two_zero]
      rcases forms_two u with rfl | rfl | rfl | rfl <;>
        simp [twoProfile, eab, eac, ead, ebc, ebd, ecd,
          eab.symm, eac.symm, ead.symm, ebc.symm, ebd.symm, ecd.symm]
    · change 3 ≤ pairs _ (1 : Fin 2)
      rw [pairs_two_one]
      rcases forms_two u with rfl | rfl | rfl | rfl <;>
        simp [twoProfile, eab, eac, ead, ebc, ebd, ecd,
          eab.symm, eac.symm, ead.symm, ebc.symm, ebd.symm, ecd.symm]

lemma low_two (row : Fin m → W 2) :
    (Robust 2 row ∧ (∀ (b : Nat) (other : Fin b → W 2), Robust 2 other → m ≤ b)) ↔
      ∃ u, ∀ x, freq row x = twoProfile u x := by
  have bound {b : Nat} (other : Fin b → W 2) (hr : Robust 2 other) : 7 ≤ b := by
    have p := (robust other 2).mp hr
    have h := p 0
    have h' := p 1
    rw [pairs_two_zero] at h
    rw [pairs_two_one] at h'
    rw [←allRows other, mass_two]
    exact (twoArithmetic _ _ _ _ h h').1
  constructor
  · rintro ⟨hr,hm⟩
    obtain ⟨s,p⟩ := two_profile_check ∅
    obtain ⟨other,hother⟩ := realize (twoProfile ∅) s
    have upper := hm 7 other ((robust _ _).mpr (by simpa only [funext hother]))
    have p := (robust row 2).mp hr
    have h := p 0
    have h' := p 1
    rw [pairs_two_zero] at h
    rw [pairs_two_one] at h'
    have mass := allRows row
    rw [mass_two] at mass
    have cases := (twoArithmetic _ _ _ _ h h').2 (mass.trans_le upper)
    have eab : (∅ : W 2) ≠ {0} := by decide
    have eac : (∅ : W 2) ≠ {1} := by decide
    have ead : (∅ : W 2) ≠ {0,1} := by decide
    have ebc : ({0} : W 2) ≠ {1} := by decide
    have ebd : ({0} : W 2) ≠ {0,1} := by decide
    have ecd : ({1} : W 2) ≠ {0,1} := by decide
    rcases cases with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
    · refine ⟨∅, fun x => ?_⟩
      rcases forms_two x with rfl | rfl | rfl | rfl <;> simp [twoProfile, a,b,c,d,eab.symm,eac.symm,ead.symm]
    · refine ⟨{0}, fun x => ?_⟩
      rcases forms_two x with rfl | rfl | rfl | rfl <;> simp [twoProfile, a,b,c,d,eab,ebc.symm,ebd.symm]
    · refine ⟨{1}, fun x => ?_⟩
      rcases forms_two x with rfl | rfl | rfl | rfl <;> simp [twoProfile, a,b,c,d,eac,ebc,ecd.symm]
    · refine ⟨{0,1}, fun x => ?_⟩
      rcases forms_two x with rfl | rfl | rfl | rfl <;> simp [twoProfile, a,b,c,d,ead,ebd,ecd]
  · rintro ⟨u,hu⟩
    obtain ⟨s,p⟩ := two_profile_check u
    have mass := allRows row
    rw [funext hu, s] at mass
    refine ⟨(robust _ _).mpr (by simpa only [funext hu]), fun b other hother => ?_⟩
    rw [←mass]
    exact bound other hother
end LowArithmeticSection

section UpperSection
open scoped BigOperators Classical

def cycNext (i : Fin n) : Fin n := ⟨(i.val+1)%n, Nat.mod_lt _ i.pos⟩

lemma cycNext_eq (i : Fin (n+3)) : cycNext i = i+1 := by
  apply Fin.ext
  simp [cycNext, Fin.val_add, Fin.val_one]

noncomputable def cycleBank (n : Nat) : Finset (W n) :=
  ({∅} ∪ Finset.univ.image (fun i : Fin n => {i})) ∪
    Finset.univ.image (fun i : Fin n => {i, cycNext i})

lemma cycleBank_card (n : Nat) : (cycleBank n).card ≤ 2*n+1 := by
  unfold cycleBank
  have a := Finset.card_union_le ({∅} : Finset (W n)) (Finset.univ.image (fun i : Fin n => {i}))
  have b := Finset.card_union_le
    (({∅} : Finset (W n)) ∪ Finset.univ.image (fun i : Fin n => {i}))
    (Finset.univ.image (fun i : Fin n => ({i, cycNext i} : W n)))
  have c : (Finset.univ.image (fun i : Fin n => ({i} : W n))).card ≤ n := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => ({i} : W n)))
  have d : (Finset.univ.image (fun i : Fin n => ({i,cycNext i} : W n))).card ≤ n := by
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => ({i,cycNext i} : W n)))
  simp only [Finset.card_singleton] at a
  omega

lemma cube_weight_pairs {A : Finset (W n)} (i : Fin n) {T : Finset (W n)}
    (hl : T ⊆ lows i) (ha : ∀ x ∈ T, x ∈ A ∧ insert i x ∈ A) :
    T.card ≤ pairs (fun x => if x ∈ A then 1 else 0) i := by
  unfold pairs
  have eq : T.sum (fun x => min (if x ∈ A then 1 else 0) (if insert i x ∈ A then 1 else 0)) = T.card := by
    simpa using Finset.sum_const_nat (s := T) (m := 1) (fun x hx => by simp [(ha x hx).1,(ha x hx).2])
  rw [←eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hl (fun _ _ _ => Nat.zero_le _)

lemma cycleBank_pairs (m : Nat) (i : Fin (m+3)) :
    3 ≤ pairs (fun x => if x ∈ cycleBank (m+3) then 1 else 0) i := by
  let G := SimpleGraph.cycleGraph (m+3)
  have ne : i - 1 ≠ i + 1 := by
    have h := SimpleGraph.cycleGraph_degree_three_le (v := i)
    rw [SimpleGraph.cycleGraph_degree_two_le] at h
    intro eq
    rw [eq, Finset.pair_eq_singleton, Finset.card_singleton] at h
    omega
  have lo : i - 1 ≠ i := by
    have h : G.Adj i (i-1) := by
      change (SimpleGraph.cycleGraph ((m+1)+2)).Adj i (i-1)
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inl (by abel)
    exact fun e => G.irrefl (e ▸ h)
  have hi : i + 1 ≠ i := by
    have h : G.Adj i (i+1) := by
      change (SimpleGraph.cycleGraph ((m+1)+2)).Adj i (i+1)
      rw [SimpleGraph.cycleGraph_adj]
      exact Or.inr (by abel)
    exact fun e => G.irrefl (e ▸ h)
  let T : Finset (W (m+3)) := {∅,{i-1},{i+1}}
  have hc : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simpa using ne)]
  apply hc.ge.trans
  apply cube_weight_pairs i
  · intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [lowMem, Ne.symm lo, Ne.symm hi]
  · have single (j : Fin (m+3)) : ({j} : W (m+3)) ∈ cycleBank (m+3) :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    have pair (j : Fin (m+3)) : ({j,j+1} : W (m+3)) ∈ cycleBank (m+3) :=
      (cycNext_eq j) ▸ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by simp [cycleBank], by simpa using single i⟩
    · have e : i - 1 + 1 = i := by abel
      exact ⟨single _, by simpa [e, Finset.pair_comm] using pair (i-1)⟩
    · exact ⟨single _, pair i⟩

lemma upper_bank (hn : 3 ≤ n) :
    ∃ b ≤ 2*n+1, ∃ row : Fin b → W n, Robust 2 row := by
  classical
  let w : W n → Nat := fun x => if x ∈ cycleBank n then 1 else 0
  have mw : (∑ x, w x) = (cycleBank n).card := by
    rw [show (cycleBank n) = Finset.univ.filter (fun x => x ∈ cycleBank n) by ext x; simp,
      Finset.card_filter]
  obtain ⟨row,hrow⟩ := realize w mw
  refine ⟨_, cycleBank_card n, row, (robust _ _).mpr ?_⟩
  rw [funext hrow]
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  exact cycleBank_pairs m

lemma lower_bank (hn : 0 < n) (row : Fin m → W n) (hr : Robust 2 row) :
    (2*n+1 ≤ m) ∧ (m = 2*n+1 → Function.Injective row) := by
  obtain ⟨v,ha,hm,hp,hf⟩ := compressed (freq row)
  have good (i : Fin n) : 3 ≤ pairs v i := ((robust row 2).mp hr i).trans (hp i)
  rw [allRows] at hm
  have bounds := sorted_mass hn ha good
  refine ⟨hm ▸ bounds.1, fun e => ?_⟩
  have hrow := hf ((bounds.2 (hm.trans e)).2.1)
  intro a b hab
  have ha : a ∈ Finset.univ.filter (fun j => row j = row a) := by simp
  have hb : b ∈ Finset.univ.filter (fun j => row j = row a) := by simp [hab]
  exact Finset.card_le_one.mp (hrow (row a)) a ha b hb

lemma large_minimal (hn : 3 ≤ n) (row : Fin m → W n) :
    (Robust 2 row ∧ (∀ b (other : Fin b → W n), Robust 2 other → m ≤ b)) ↔
    (Robust 2 row ∧ m = 2*n+1) := by
  constructor
  · rintro ⟨hr,hm⟩
    obtain ⟨b,hb,other,ho⟩ := upper_bank hn
    exact ⟨hr, le_antisymm ((hm b other ho).trans hb) (lower_bank (by omega) row hr).1⟩
  · rintro ⟨hr,rfl⟩
    exact ⟨hr, fun b other ho => (lower_bank (by omega) other ho).1⟩
end UpperSection

section SquareLiftSection
open scoped BigOperators Classical symmDiff

def flipBit (i : Fin n) (x : W n) : W n := x ∆ {i}

lemma flip_self (i : Fin n) (x : W n) : flipBit i (flipBit i x) = x := by
  exact symmDiff_symmDiff_cancel_right {i} x

lemma flip_comm (i j : Fin n) (x : W n) : flipBit i (flipBit j x) = flipBit j (flipBit i x) := by
  simp only [flipBit, symmDiff_assoc, symmDiff_comm ({j} : W n) {i}]

lemma flip_mem (i j : Fin n) (x : W n) : j ∈ flipBit i x ↔ if j = i then j ∉ x else j ∈ x := by
  by_cases e : j = i <;> simp [flipBit, Finset.mem_symmDiff, e]

lemma flip_of_low {i : Fin n} {x : W n} (h : i ∉ x) : flipBit i x = insert i x := by
  ext j
  by_cases e : j = i
  · subst j; simp [flip_mem, h]
  · simp [flip_mem, e]

lemma flip_nontrivial (i : Fin n) (x : W n) : flipBit i x ≠ x := by
  intro e
  have h := flip_mem i i x
  rw [e, if_pos rfl] at h
  tauto

lemma flip_inj_axis (x : W n) : Function.Injective (fun i => flipBit i x) := by
  intro i j h
  change flipBit i x = flipBit j x at h
  by_contra! e
  have hi := flip_mem i i x
  have hj := flip_mem j i x
  rw [if_pos rfl,h] at hi
  rw [if_neg e] at hj
  tauto

lemma flip_pair_axis {i j a b : Fin n} (x : W n) (ij : i ≠ j) (ab : a ≠ b)
    (h : flipBit i (flipBit j x) = flipBit a (flipBit b x)) :
    (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  have p : ({j,i} : W n) = {b,a} := by
    have h' : x ∆ ({j} ∆ {i}) = x ∆ ({b} ∆ {a}) := by
      simpa only [flipBit, symmDiff_assoc] using h
    have h'' := congrArg (fun z : W n => x ∆ z) h'
    have u : ({j} : W n) ∆ {i} = {j,i} := by
      rw [Finset.symmDiff_eq_union (by simpa using Ne.symm ij)]
      simp
    have v : ({b} : W n) ∆ {a} = {b,a} := by
      rw [Finset.symmDiff_eq_union (by simpa using Ne.symm ab)]
      simp
    simpa only [symmDiff_symmDiff_cancel_left,u,v] using h''
  have im : i = a ∨ i = b := by
    have m : i ∈ ({b,a} : W n) := p ▸ (by simp)
    simpa [or_comm] using m
  have jm : j = a ∨ j = b := by
    have m : j ∈ ({b,a} : W n) := p ▸ (by simp)
    simpa [or_comm] using m
  rcases im with rfl | rfl <;> rcases jm with rfl | rfl <;> tauto

lemma square_masks
    (a A b B c C d D : Nat)
    (ha : a ≤ 1) (hA : A ≤ 1) (hb : b ≤ 1) (hB : B ≤ 1)
    (hc : c ≤ 1) (hC : C ≤ 1) (hd : d ≤ 1) (hD : D ≤ 1)
    (pa : 0 < max a A) (pb : 0 < max b B) (pc : 0 < max c C) (pd : 0 < max d D)
    (eab : 0 < min a b + min A B) (eac : 0 < min a c + min A C)
    (ebd : 0 < min b d + min B D) (ecd : 0 < min c d + min C D)
    (nad : 0 < min a A → 0 < min d D → 0 < min b B ∨ 0 < min c C)
    (nbc : 0 < min b B → 0 < min c C → 0 < min a A ∨ 0 < min d D) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∨ (0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D) := by
  omega

lemma flip_two_ne {i j : Fin n} (h : i ≠ j) (x : W n) (a : Fin n) :
    flipBit i (flipBit j x) ≠ flipBit a x := by
  intro e
  by_cases ia : i = a
  · subst a
    exact flip_nontrivial j x (by simpa only [flip_self] using congrArg (flipBit i) e)
  · have hh := congrArg (fun z : W n => i ∈ z) e
    simp only [flip_mem, if_pos rfl, if_neg h, if_neg ia] at hh
    tauto

lemma flip_two_ne_self {i j : Fin n} (h : i ≠ j) (x : W n) :
    flipBit i (flipBit j x) ≠ x := by
  intro e
  exact h (flip_inj_axis x (by
    simpa only [flip_self] using (congrArg (flipBit i) e).symm))

def FullSq (w : W n → Nat) (i j : Fin n) (x : W n) : Prop :=
  0 < w x ∧ 0 < w (flipBit i x) ∧ 0 < w (flipBit j x) ∧ 0 < w (flipBit i (flipBit j x))

def HasSq (w : W n → Nat) (i j : Fin n) : Prop := ∃ x, FullSq w i j x

lemma fullSq_rotate {w : W n → Nat} {i j : Fin n} {x : W n} (h : FullSq w i j x) :
    FullSq w i j (flipBit j x) := by
  rcases h with ⟨a,b,c,d⟩
  exact ⟨c,d,by simpa only [flip_self] using a,by simpa only [flip_self] using b⟩

lemma fullSq_swap {w : W n → Nat} {i j : Fin n} {x : W n} (h : FullSq w i j x) :
    FullSq w j i x := by
  rcases h with ⟨a,b,c,d⟩
  exact ⟨a,c,b,by simpa only [flip_comm j i x] using d⟩

noncomputable def doubled (w : W n → Nat) (j : Fin n) : Finset (W n) :=
  (lows j).filter (fun x => 0 < min (w x) (w (insert j x)))

lemma doubled_mem {w : W n → Nat} {j : Fin n} {x : W n} :
    x ∈ doubled w j ↔ j ∉ x ∧ 0 < w x ∧ 0 < w (flipBit j x) := by
  rw [doubled, Finset.mem_filter, lowMem]
  constructor
  · rintro ⟨h,p⟩
    rw [←flip_of_low h] at p
    exact ⟨h,(Nat.lt_min.mp p).1,(Nat.lt_min.mp p).2⟩
  · rintro ⟨h,p,q⟩
    exact ⟨h,Nat.lt_min.mpr ⟨p,by simpa only [flip_of_low h] using q⟩⟩

lemma doubled_card {w : W n → Nat} (h : ∀ x, w x ≤ 1) (j : Fin n) :
    (doubled w j).card = pairs w j := by
  unfold doubled pairs
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  have := h x
  have := h (insert j x)
  split_ifs <;> omega

lemma doubled_sort (w : W n → Nat) (j : Fin n) :
    doubled (sortCoord j w) j = doubled w j := by
  ext x
  simp only [doubled, Finset.mem_filter, lowMem]
  by_cases h : j ∉ x
  · rw [sortCoord_low _ _ _ h, sortCoord_high _ _ _ h,
      min_eq_right ((min_le_left ..).trans (le_max_left ..))]
  · simp [h]

lemma hasSq_doubles {w : W n → Nat} {i j : Fin n} (hne : i ≠ j) (h : HasSq w i j) :
    ∃ x, x ∈ doubled w j ∧ flipBit i x ∈ doubled w j := by
  obtain ⟨x,h⟩ := h
  have aux {x : W n} (no : j ∉ x) (hs : FullSq w i j x) :
      x ∈ doubled w j ∧ flipBit i x ∈ doubled w j := by
    rcases hs with ⟨a,b,c,d⟩
    refine ⟨doubled_mem.mpr ⟨no,a,c⟩,doubled_mem.mpr ⟨?_,b,?_⟩⟩
    · simpa [flip_mem, hne.symm] using no
    · simpa only [flip_comm j i x] using d
  by_cases hit : j ∈ x
  · exact ⟨flipBit j x, aux (by simp [flip_mem,hit]) (fullSq_rotate h)⟩
  · exact ⟨x,aux hit h⟩

lemma hasSq_of_doubles {w : W n → Nat} {i j : Fin n} {x : W n}
    (h : x ∈ doubled w j) (hf : flipBit i x ∈ doubled w j) : HasSq w i j := by
  obtain ⟨_,a,c⟩ := doubled_mem.mp h
  obtain ⟨_,b,d⟩ := doubled_mem.mp hf
  exact ⟨x,a,b,c,by simpa only [flip_comm j i x] using d⟩

lemma three_path {S : Finset (W n)} (card : S.card = 3) {a b : Fin n} (ne : a ≠ b)
    {x y : W n} (hx : x ∈ S) (ha : flipBit a x ∈ S) (hy : y ∈ S) (hb : flipBit b y ∈ S) :
    ∃ r, S = {r, flipBit a r, flipBit b r} := by
  have meet : ∃ r, (r=x ∨ r=flipBit a x) ∧ (r=y ∨ r=flipBit b y) := by
    by_contra hn
    let U : Finset (W n) := {x,flipBit a x}
    let V : Finset (W n) := {y,flipBit b y}
    have dis : Disjoint U V := by
      apply Finset.disjoint_left.mpr
      intro r hr hv
      exact hn ⟨r, by simpa [U] using hr, by simpa [V] using hv⟩
    have sub : U ∪ V ⊆ S := by
      intro r hr
      simp only [U,V,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with (rfl | rfl) | (rfl | rfl) <;> assumption
    have c := Finset.card_le_card sub
    have cu : U.card = 2 := Finset.card_pair (Ne.symm (flip_nontrivial a x))
    have cv : V.card = 2 := Finset.card_pair (Ne.symm (flip_nontrivial b y))
    rw [Finset.card_union_of_disjoint dis, card, cu, cv] at c
    omega
  obtain ⟨r,ea,eb⟩ := meet
  have ra : r ∈ S ∧ flipBit a r ∈ S := by
    rcases ea with rfl | rfl
    · exact ⟨hx,ha⟩
    · exact ⟨ha,by simpa only [flip_self] using hx⟩
  have rb : flipBit b r ∈ S := by
    rcases eb with rfl | rfl
    · exact hb
    · simpa only [flip_self] using hy
  have sb : ({r,flipBit a r,flipBit b r} : Finset (W n)) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ra.1
    · exact ra.2
    · exact rb
  have cb : ({r,flipBit a r,flipBit b r} : Finset (W n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [(flip_nontrivial a r).symm,
      (flip_nontrivial b r).symm]), Finset.card_pair (fun e => ne (flip_inj_axis r e))]
  exact ⟨r,(Finset.eq_of_subset_of_card_le sb (by omega)).symm⟩

lemma path_diagonal {S : Finset (W n)} {r : W n} {a b i j : Fin n}
    (ab : a ≠ b) (ij : i ≠ j) (hS : S = {r,flipBit a r,flipBit b r})
    {x : W n} (hx : x ∈ S) (hy : flipBit i (flipBit j x) ∈ S) :
    flipBit i x ∈ S ∨ flipBit j x ∈ S := by
  have leaves {a b : Fin n} (ab : a ≠ b) (hx : x = flipBit a r)
      (hy : flipBit i (flipBit j x) = flipBit b r) :
      flipBit i x = r ∨ flipBit j x = r := by
    have rr : flipBit a x = r := by rw [hx,flip_self]
    have ee : flipBit i (flipBit j x) = flipBit b (flipBit a x) := by rw [rr,hy]
    rcases flip_pair_axis x ij ab.symm ee with ⟨_,rfl⟩ | ⟨rfl,_⟩
    · exact Or.inr rr
    · exact Or.inl rr
  have root : r ∈ S := by rw [hS]; simp
  rw [hS] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | xa | xb
  · rcases hy with e | e | e
    · exact (flip_two_ne_self ij _ e).elim
    · exact (flip_two_ne ij _ _ e).elim
    · exact (flip_two_ne ij _ _ e).elim
  · rcases hy with e | e | e
    · have rr : flipBit a x = r := by rw [xa,flip_self]
      exact (flip_two_ne ij _ _ (e.trans rr.symm)).elim
    · exact (flip_two_ne_self ij _ (e.trans xa.symm)).elim
    · rcases leaves ab xa e with h | h
      · exact Or.inl (by rw [h]; exact root)
      · exact Or.inr (by rw [h]; exact root)
  · rcases hy with e | e | e
    · have rr : flipBit b x = r := by rw [xb,flip_self]
      exact (flip_two_ne ij _ _ (e.trans rr.symm)).elim
    · rcases leaves ab.symm xb e with h | h
      · exact Or.inl (by rw [h]; exact root)
      · exact Or.inr (by rw [h]; exact root)
    · exact (flip_two_ne_self ij _ (e.trans xb.symm)).elim

lemma flip_preserve_low {i j : Fin n} (h : i ≠ j) {x : W n} (hx : j ∉ x) :
    j ∉ flipBit i x := by simpa [flip_mem, h.symm] using hx

lemma edge_unsort_positive {w : W n → Nat} {i j : Fin n} (ne : i ≠ j)
    (he : pairs w i = pairs (sortCoord j w) i) {x : W n} (lo : j ∉ x)
    (a : 0 < sortCoord j w x) (b : 0 < sortCoord j w (flipBit i x)) :
    0 < min (w x) (w (flipBit i x)) +
      min (w (flipBit j x)) (w (flipBit j (flipBit i x))) := by
  have aux {x : W n} (lo : j ∉ x) (li : i ∉ x)
      (a : 0 < sortCoord j w x) (b : 0 < sortCoord j w (flipBit i x)) :
      0 < min (w x) (w (flipBit i x)) +
        min (w (flipBit j x)) (w (flipBit j (flipBit i x))) := by
    have eq := sort_fiber_exact ne w he lo
    have li' : i ∉ insert j x := by simp [ne,li]
    rw [flip_of_low li] at b ⊢
    rw [flip_of_low lo, flip_of_low (by simp [ne.symm,lo] : j ∉ insert i x)]
    unfold fiberEdge at eq
    simp only [if_pos li, if_pos li', Finset.insert_comm i j x] at eq
    omega
  by_cases hit : i ∈ x
  · have e := aux (flip_preserve_low ne lo) (by simp [flip_mem,hit]) b
      (by simpa only [flip_self] using a)
    simpa only [flip_self, min_comm (w (flipBit i x)) (w x),
      min_comm (w (flipBit j (flipBit i x))) (w (flipBit j x))] using e
  · exact aux lo hit a b

lemma sort_low_pos {w : W n → Nat} {j : Fin n} {x : W n} (hit : j ∈ x)
    (h : 0 < sortCoord j w x) : 0 < sortCoord j w (flipBit j x) := by
  have lo : j ∉ flipBit j x := by simp [flip_mem, hit]
  have he : insert j (flipBit j x) = x := by rw [←flip_of_low lo, flip_self]
  have h' := sorted_self j w _ lo
  rw [he] at h'
  exact h.trans_le h'

lemma normalize_square {w : W n → Nat} {i k j : Fin n}
    (ij : i ≠ j) (kj : k ≠ j) (s : HasSq (sortCoord j w) i k) :
    ∃ x, j ∉ x ∧ FullSq (sortCoord j w) i k x := by
  obtain ⟨x,a,b,c,d⟩ := s
  by_cases h : j ∈ x
  · have hi : j ∈ flipBit i x := by simp [flip_mem,ij.symm,h]
    have hk : j ∈ flipBit k x := by simp [flip_mem,kj.symm,h]
    have hik : j ∈ flipBit i (flipBit k x) := by simp [flip_mem,ij.symm,kj.symm,h]
    refine ⟨flipBit j x, by simp [flip_mem,h], sort_low_pos h a, ?_, ?_, ?_⟩
    · simpa only [flip_comm i j x] using sort_low_pos hi b
    · simpa only [flip_comm k j x] using sort_low_pos hk c
    · simpa only [flip_comm k j x, flip_comm i j (flipBit k x)] using sort_low_pos hik d
  · exact ⟨x,h,a,b,c,d⟩

lemma square_unsort_off_axis {w : W n → Nat} {j i k a b : Fin n} {r : W n}
    (one : ∀ x, w x ≤ 1) (exactEdge : ∀ i, pairs w i = pairs (sortCoord j w) i)
    (ab : a ≠ b) (path : doubled w j = {r,flipBit a r,flipBit b r})
    (ij : i ≠ j) (kj : k ≠ j) (ik : i ≠ k) (s : HasSq (sortCoord j w) i k) :
    HasSq w i k := by
  obtain ⟨x,hx,p,q,u,v⟩ := normalize_square ij kj s
  let y := flipBit i x
  let z := flipBit k x
  let t := flipBit i z
  have hy : j ∉ y := flip_preserve_low ij hx
  have hz : j ∉ z := flip_preserve_low kj hx
  have ht : j ∉ t := flip_preserve_low ij hz
  have zy : flipBit k y = t := flip_comm k i x
  have pq := edge_unsort_positive ij (exactEdge i) hx p q
  have pu := edge_unsort_positive kj (exactEdge k) hx p u
  have qv := edge_unsort_positive kj (exactEdge k) hy q (by rw [zy]; exact v)
  have uv := edge_unsort_positive ij (exactEdge i) hz u v
  rw [zy] at qv
  have dmem {x : W n} (hx : j ∉ x) :
      x ∈ doubled w j ↔ 0 < min (w x) (w (flipBit j x)) := by
    simp [doubled_mem, hx, Nat.lt_min]
  have nad (pa : 0 < min (w x) (w (flipBit j x))) (pd : 0 < min (w t) (w (flipBit j t))) :
      0 < min (w y) (w (flipBit j y)) ∨ 0 < min (w z) (w (flipBit j z)) :=
    (path_diagonal ab ik path ((dmem hx).mpr pa) ((dmem ht).mpr pd)).imp
      (dmem hy).mp (dmem hz).mp
  have nbc (pb : 0 < min (w y) (w (flipBit j y))) (pc : 0 < min (w z) (w (flipBit j z))) :
      0 < min (w x) (w (flipBit j x)) ∨ 0 < min (w t) (w (flipBit j t)) := by
    have ey : flipBit i y = x := flip_self i x
    have r := path_diagonal ab ik path ((dmem hy).mpr pb)
      (show flipBit i (flipBit k y) ∈ doubled w j by rw [zy]; simpa only [t,flip_self] using (dmem hz).mpr pc)
    rw [ey,zy] at r
    exact r.imp (dmem hx).mp (dmem ht).mp
  have maxPos {x : W n} (hx : j ∉ x) (p : 0 < sortCoord j w x) :
      0 < max (w x) (w (flipBit j x)) := by
    simpa only [sortCoord_low _ _ _ hx, flip_of_low hx] using p
  rcases square_masks (w x) (w (flipBit j x)) (w y) (w (flipBit j y))
      (w z) (w (flipBit j z)) (w t) (w (flipBit j t))
      (one _) (one _) (one _) (one _) (one _) (one _) (one _) (one _)
      (maxPos hx p) (maxPos hy q) (maxPos hz u) (maxPos ht v) pq pu qv uv nad nbc with h | h
  · exact ⟨x,h⟩
  · refine ⟨flipBit j x, h.1, ?_, ?_, ?_⟩
    · simpa only [flip_comm i j x] using h.2.1
    · simpa only [flip_comm k j x] using h.2.2.1
    · simpa only [flip_comm k j x, flip_comm i j (flipBit k x)] using h.2.2.2
end SquareLiftSection

section ExtremalSquaresSection
open scoped BigOperators Classical

lemma hasSq_symm {w : W n → Nat} {i j : Fin n} (h : HasSq w i j) : HasSq w j i :=
  ⟨h.choose,fullSq_swap h.choose_spec⟩

lemma square_unsort_axis {w : W n → Nat} {a j : Fin n} (ne : a ≠ j)
    (h : HasSq (sortCoord j w) a j) : HasSq w a j := by
  obtain ⟨x,hx,hf⟩ := hasSq_doubles ne h
  rw [doubled_sort] at hx hf
  exact hasSq_of_doubles hx hf

def TwoNeighbors (R : Fin n → Fin n → Prop) : Prop :=
  ∀ j, ∃ a b, a ≠ b ∧ a ≠ j ∧ b ≠ j ∧ R a j ∧ R b j

lemma square_unsort {w : W n → Nat} {j : Fin n} {R : Fin n → Fin n → Prop}
    (hR : TwoNeighbors R) (loop : ∀ i, ¬ R i i) (one : ∀ x, w x ≤ 1)
    (pairs3 : ∀ i, pairs w i = 3) (pres : ∀ i, pairs w i = pairs (sortCoord j w) i)
    (sq : ∀ i k, R i k → HasSq (sortCoord j w) i k) :
    ∀ i k, R i k → HasSq w i k := by
  intro i k hik
  by_cases ij : i = j
  · subst i
    have neq : k ≠ j := fun e => loop j (e ▸ hik)
    exact hasSq_symm (square_unsort_axis neq (hasSq_symm (sq _ _ hik)))
  by_cases kj : k = j
  · subst k
    exact square_unsort_axis ij (sq _ _ hik)
  obtain ⟨a,b,ab,aj,bj,ha,hb⟩ := hR j
  obtain ⟨x,hx,hxa⟩ := hasSq_doubles aj (square_unsort_axis aj (sq _ _ ha))
  obtain ⟨y,hy,hyb⟩ := hasSq_doubles bj (square_unsort_axis bj (sq _ _ hb))
  have c : (doubled w j).card = 3 := (doubled_card one _).trans (pairs3 j)
  obtain ⟨r,path⟩ := three_path c ab hx hxa hy hyb
  exact square_unsort_off_axis one pres ab path ij kj (fun e => loop k (e ▸ hik)) (sq _ _ hik)

lemma sorts_with_lift (w : W n → Nat) (l : List (Fin n)) (good : ∀ i, 3 ≤ pairs w i) :
    ∃ v : W n → Nat, (∀ j ∈ l, SortedCoord j v) ∧
      (∑ x, v x) = ∑ x, w x ∧ (∀ i, pairs w i ≤ pairs v i) ∧
      (((∀ x, v x ≤ 1) ∧ (∀ i, pairs v i = 3)) →
        (∀ x, w x ≤ 1) ∧ (∀ i, pairs w i = 3) ∧
        ∀ R : Fin n → Fin n → Prop, TwoNeighbors R → (∀ i, ¬ R i i) →
          (∀ i j, R i j → HasSq v i j) → (∀ i j, R i j → HasSq w i j)) := by
  induction l with
  | nil => exact ⟨w, by simp, rfl, fun _ => le_rfl, fun h => ⟨h.1,h.2,fun _ _ _ => id⟩⟩
  | cons j l ih =>
      obtain ⟨v,hv,m,p,lift⟩ := ih
      refine ⟨sortCoord j v, ?_, (sortCoord_mass j v).trans m,
        fun i => (p i).trans (sortCoord_pairs i j v), ?_⟩
      · intro i hi
        by_cases e : i = j
        · subst i; exact sorted_self _ _
        · exact sorted_other e (hv i ((List.mem_cons.mp hi).resolve_left e))
      · rintro ⟨on,th⟩
        have one := sortCoord_reflect_one j v on
        have p3 (i : Fin n) : pairs v i = 3 := le_antisymm
          ((sortCoord_pairs i j v).trans (th i).le) ((good i).trans (p i))
        obtain ⟨oneW,pW,liftW⟩ := lift ⟨one,p3⟩
        exact ⟨oneW,pW,fun R two loop sq => liftW R two loop
          (square_unsort two loop one p3 (fun i => (p3 i).trans (th i).symm) sq)⟩

lemma extremal_squares {w : W n → Nat} (hn : 0 < n)
    (good : ∀ i, 3 ≤ pairs w i) (mass : (∑ x, w x) = 2*n+1) :
    (∀ x, w x ≤ 1) ∧ (∀ i, pairs w i = 3) ∧
    ∃ R : Fin n → Fin n → Prop,
      (∀ ⦃i j⦄, R i j → R j i) ∧ (∀ i, ¬ R i i) ∧
      (∀ i, (Finset.univ.filter (R i)).card = 2) ∧
      (∀ i j, R i j → HasSq w i j) := by
  classical
  obtain ⟨v,sv,mv,pv,lift⟩ := sorts_with_lift w (List.finRange n) good
  have anti := sorted_antitone (fun i => sv i (List.mem_finRange i))
  have gv (i : Fin n) := (good i).trans (pv i)
  have m := mv.trans mass
  obtain ⟨head,one,_⟩ := (sorted_mass hn anti gv).2 m
  have pv3 := sorted_exact_pairs hn anti gv m
  obtain ⟨oneW,pW,liftW⟩ := lift ⟨one,pv3⟩
  let R (i j : Fin n) : Prop := j ∈ link v i
  have rs {i j} (h : R i j) : R j i := by
    obtain ⟨ne,pos⟩ := link_mem.mp h
    exact link_mem.mpr ⟨ne.symm,by simpa only [Finset.pair_comm] using pos⟩
  have rl (i : Fin n) : ¬ R i i := fun h => (link_mem.mp h).1 rfl
  have rd := (sorted_exact hn anti gv m).1
  have r2 : TwoNeighbors R := by
    intro j
    obtain ⟨a,b,ne,e⟩ := Finset.card_eq_two.mp (rd j)
    have ha : R j a := by change a ∈ link v j; rw [e]; simp
    have hb : R j b := by change b ∈ link v j; rw [e]; simp
    exact ⟨a,b,ne,(link_mem.mp ha).1,(link_mem.mp hb).1,rs ha, rs hb⟩
  have sq (i j : Fin n) (h : R i j) : HasSq v i j := by
    obtain ⟨ne,pos⟩ := link_mem.mp h
    have f (i : Fin n) : flipBit i ∅ = ({i} : W n) := by simp [flip_of_low (by simp : i ∉ (∅ : W n))]
    refine ⟨∅,by omega,?_,?_,?_⟩
    · simpa only [f] using singleton_pos anti i (gv i)
    · simpa only [f] using singleton_pos anti j (gv j)
    · simpa only [f,flip_of_low (by simpa using ne.symm : i ∉ ({j} : W n))] using pos
  refine ⟨oneW,pW,R,@rs,rl,?_,liftW R r2 rl sq⟩
  intro i
  have card (d : DecidablePred (R i)) : (@Finset.filter _ (R i) d Finset.univ).card = 2 := by
    have e : @Finset.filter _ (R i) d Finset.univ = link v i := by ext j; simp [R]
    rw [e,rd]
  exact card _
end ExtremalSquaresSection

section CycleCoverSection
private noncomputable def degreeTwoBlock {n : Nat} (G : SimpleGraph (Fin n))
    (c : G.ConnectedComponent) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ c.supp)

private theorem mem_degreeTwoBlock {n : Nat} {G : SimpleGraph (Fin n)}
    {c : G.ConnectedComponent} {v : Fin n} : v ∈ degreeTwoBlock G c ↔ v ∈ c.supp := by
  classical
  simp [degreeTwoBlock]

private theorem degreeTwoBlock_ring {n : Nat} {G : SimpleGraph (Fin n)}
    (hcycles : G.IsCycles) (hn : ∀ v, (G.neighborSet v).Nonempty) (c : G.ConnectedComponent) :
    ∃ ring : Fin (degreeTwoBlock G c).card → Fin n,
      3 ≤ (degreeTwoBlock G c).card ∧ Function.Injective ring ∧
      (∀ i, i ∈ degreeTwoBlock G c ↔ ∃ h, ring h = i) ∧
      ∀ i j, i ∈ degreeTwoBlock G c →
        (G.Adj i j ↔ ∃ h l : Fin (degreeTwoBlock G c).card,
          l.val = (h.val + 1) % (degreeTwoBlock G c).card ∧
          ((ring h = i ∧ ring l = j) ∨ (ring h = j ∧ ring l = i))) := by
  classical
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨p, hp, hsupp⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv (hn v)
  have hlen : 3 ≤ p.length := hp.three_le_length
  let get : Fin p.length → Fin n := fun h => p.getVert h.val
  have hget : Function.Injective get := by
    intro h l he
    apply Fin.ext
    have hh := h.isLt
    have hl := l.isLt
    exact hp.getVert_injOn' (show h.val ≤ p.length - 1 by omega)
      (show l.val ≤ p.length - 1 by omega) he
  have hmem (i : Fin n) : i ∈ degreeTwoBlock G c ↔ i ∈ p.support := by
    rw [mem_degreeTwoBlock, ← hsupp, SimpleGraph.Walk.mem_verts_toSubgraph]
  have henum (i : Fin n) : i ∈ degreeTwoBlock G c ↔ ∃ h, get h = i := by
    rw [hmem, SimpleGraph.Walk.mem_support_iff_exists_getVert]
    constructor
    · rintro ⟨t, ht, hle⟩
      rcases lt_or_eq_of_le hle with hlt | he
      · exact ⟨⟨t, hlt⟩, ht⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [he, p.getVert_length] at ht
        exact p.getVert_zero.trans ht
    · rintro ⟨h, hh⟩
      exact ⟨h.val, hh, h.isLt.le⟩
  have himage : degreeTwoBlock G c = Finset.univ.image get := by
    ext i
    simpa only [Finset.mem_image, Finset.mem_univ, true_and] using henum i
  have hcard : (degreeTwoBlock G c).card = p.length := by
    rw [himage, Finset.card_image_of_injective _ hget, Finset.card_fin]
  let ring : Fin (degreeTwoBlock G c).card → Fin n := fun h => p.getVert h.val
  have hwrap (t : Nat) (ht : t < p.length) :
      p.getVert ((t + 1) % p.length) = p.getVert (t + 1) := by
    by_cases hs : t + 1 < p.length
    · rw [Nat.mod_eq_of_lt hs]
    · have he : t + 1 = p.length := by omega
      rw [he, Nat.mod_self, p.getVert_zero, p.getVert_length]
  refine ⟨ring, hcard.symm ▸ hlen, ?_, ?_, ?_⟩
  · intro h l he
    apply Fin.ext
    have hh := h.isLt
    have hl := l.isLt
    exact hp.getVert_injOn' (show h.val ≤ p.length - 1 by omega)
      (show l.val ≤ p.length - 1 by omega) he
  · intro i
    refine (henum i).trans ⟨?_, ?_⟩
    · rintro ⟨h, hh⟩
      exact ⟨⟨h.val, hcard.symm ▸ h.isLt⟩, hh⟩
    · rintro ⟨h, hh⟩
      exact ⟨⟨h.val, hcard ▸ h.isLt⟩, hh⟩
  · intro i j hi
    have hv' : i ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr ((hmem i).mp hi)
    constructor
    · intro hij
      have he := (hp.adj_toSubgraph_iff_of_isCycles hcycles hv' j).mpr hij
      obtain ⟨t, ht, hlt⟩ := (p.toSubgraph_adj_iff).mp he
      let h : Fin (degreeTwoBlock G c).card := ⟨t, hcard.symm ▸ hlt⟩
      let l : Fin (degreeTwoBlock G c).card :=
        ⟨(t + 1) % (degreeTwoBlock G c).card, Nat.mod_lt _ (by omega)⟩
      have hl : ring l = p.getVert (t + 1) := by
        change p.getVert ((t + 1) % (degreeTwoBlock G c).card) = _
        rw [hcard, hwrap t hlt]
      refine ⟨h, l, rfl, ?_⟩
      rcases Sym2.eq_iff.mp ht with ⟨hi', hj'⟩ | ⟨hj', hi'⟩
      · exact Or.inl ⟨hi', hl.trans hj'⟩
      · exact Or.inr ⟨hj', hl.trans hi'⟩
    · rintro ⟨h, l, hl, hor⟩
      have hlt : h.val < p.length := hcard ▸ h.isLt
      have hel : ring l = p.getVert (h.val + 1) := by
        change p.getVert l.val = _
        rw [hl]
        exact (congrArg p.getVert (congrArg (fun m => (h.val + 1) % m) hcard)).trans (hwrap _ hlt)
      have hadj : G.Adj (ring h) (ring l) := by
        rw [hel]
        exact p.adj_getVert_succ hlt
      rcases hor with ⟨hi', hj'⟩ | ⟨hj', hi'⟩
      · rwa [hi', hj'] at hadj
      · rw [hj', hi'] at hadj
        exact hadj.symm

/-- A symmetric, loopless relation with exactly two neighbors at every vertex partitions
`Fin n` into cyclic rings. Its edges are precisely the consecutive pairs of those rings. -/
theorem degreeTwoCyclePartition {n : Nat} (R : Fin n → Fin n → Prop) [dR : DecidableRel R]
    (hsymm : ∀ ⦃i j⦄, R i j → R j i) (hloop : ∀ i, ¬ R i i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card = 2) :
    ∃ (k : Nat) (B : Fin k → Finset (Fin n)) (ring : (j : Fin k) → Fin (B j).card → Fin n),
      (∀ j, 3 ≤ (B j).card ∧ Function.Injective (ring j) ∧
        ∀ i : Fin n, i ∈ B j ↔ ∃ h, ring j h = i) ∧
      (∀ j l, j ≠ l → Disjoint (B j) (B l)) ∧
      (∀ i : Fin n, ∃ j, i ∈ B j) ∧
      ∀ i j : Fin n, R i j ↔ ∃ (b : Fin k) (h l : Fin (B b).card),
        l.val = (h.val + 1) % (B b).card ∧
        ((ring b h = i ∧ ring b l = j) ∨ (ring b h = j ∧ ring b l = i)) := by
  classical
  let G : SimpleGraph (Fin n) := ⟨R, ⟨fun _ _ h => hsymm h⟩, ⟨hloop⟩⟩
  letI : DecidableRel G.Adj := dR
  have hdeg' (i : Fin n) : (G.neighborSet i).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    exact hdeg i
  have hcycles : G.IsCycles := fun {i} _ => hdeg' i
  have hn (i : Fin n) : (G.neighborSet i).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [hdeg' i]; decide)
  let k := Fintype.card G.ConnectedComponent
  let e : G.ConnectedComponent ≃ Fin k := Fintype.equivFin _
  let B : Fin k → Finset (Fin n) := fun b => degreeTwoBlock G (e.symm b)
  have hm (b : Fin k) (i : Fin n) : i ∈ B b ↔ G.connectedComponentMk i = e.symm b :=
    mem_degreeTwoBlock.trans ((e.symm b).mem_supp_iff i)
  choose ring hring using fun b : Fin k => degreeTwoBlock_ring hcycles hn (e.symm b)
  have hcover (i : Fin n) : ∃ b, i ∈ B b := by
    exact ⟨e (G.connectedComponentMk i), (hm _ _).mpr (e.symm_apply_apply _).symm⟩
  refine ⟨k, B, ring, ?_, ?_, hcover, ?_⟩
  · intro b
    exact ⟨(hring b).1, (hring b).2.1, (hring b).2.2.1⟩
  · intro b c hbc
    refine Finset.disjoint_left.mpr (fun i hb hc => hbc ?_)
    exact e.symm.injective (((hm b i).mp hb).symm.trans ((hm c i).mp hc))
  · intro i j
    change G.Adj i j ↔ _
    constructor
    · intro hij
      obtain ⟨b, hb⟩ := hcover i
      obtain ⟨h, l, hs, hor⟩ := ((hring b).2.2.2 i j hb).mp hij
      exact ⟨b, h, l, hs, hor⟩
    · rintro ⟨b, h, l, hs, hor⟩
      have hb : i ∈ B b := by
        apply ((hring b).2.2.1 i).mpr
        rcases hor with h' | h'
        · exact ⟨h, h'.1⟩
        · exact ⟨l, h'.2⟩
      exact ((hring b).2.2.2 i j hb).mpr ⟨h, l, hs, hor⟩
end CycleCoverSection

section GeometrySufficientSection
open scoped BigOperators Classical

def geomDelta (x y : W n) : W n := (x \ y) ∪ (y \ x)

theorem geomDelta_cancel (x c : W n) : geomDelta (geomDelta x c) c = x := by
  ext q
  simp only [geomDelta, Finset.mem_union, Finset.mem_sdiff]
  tauto

def geomNext (h : Fin d) : Fin d := ⟨(h.val+1)%d, Nat.mod_lt _ h.pos⟩

theorem geomNeighbors (hd : 3 ≤ d) (h : Fin d) :
    ∃ p : Fin d, geomNext p = h ∧ p ≠ h ∧ geomNext h ≠ h ∧ p ≠ geomNext h := by
  have hh := h.isLt
  by_cases hz : h.val = 0
  · let p : Fin d := ⟨d-1, by omega⟩
    have hp : p.val = d-1 := rfl
    have hn : (geomNext h).val = 1 := by
      change (h.val+1)%d = 1
      rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < d)]
    refine ⟨p, Fin.ext ?_, ?_, ?_, ?_⟩
    · change (p.val+1)%d = h.val
      have e : p.val+1 = d := by omega
      rw [e, Nat.mod_self, hz]
    · intro e; have := congrArg Fin.val e; omega
    · intro e; have := congrArg Fin.val e; omega
    · intro e; have := congrArg Fin.val e; omega
  · let p : Fin d := ⟨h.val-1, by omega⟩
    have hp : p.val = h.val-1 := rfl
    have hph : geomNext p = h := by
      apply Fin.ext
      change (p.val+1)%d = h.val
      have e : p.val+1 = h.val := by omega
      rw [e, Nat.mod_eq_of_lt hh]
    refine ⟨p, hph, ?_, ?_, ?_⟩
    · intro e; have := congrArg Fin.val e; omega
    · have hn : (geomNext h).val = (h.val+1)%d := rfl
      intro e
      have ev := congrArg Fin.val e
      by_cases he : h.val+1 = d
      · rw [he, Nat.mod_self] at hn; omega
      · rw [Nat.mod_eq_of_lt (by omega : h.val+1 < d)] at hn; omega
    · have hn : (geomNext h).val = (h.val+1)%d := rfl
      intro e
      have ev := congrArg Fin.val e
      by_cases he : h.val+1 = d
      · rw [he, Nat.mod_self] at hn; omega
      · rw [Nat.mod_eq_of_lt (by omega : h.val+1 < d)] at hn; omega

def geomOffset (B : W n) (ring : Fin B.card → Fin n) (s : W n) : Prop :=
  s = ∅ ∨ (∃ i ∈ B, s = {i}) ∨
    ∃ h l : Fin B.card, l.val = (h.val+1)%B.card ∧ s = {ring h, ring l}

noncomputable def geomPiece (B c : W n) (ring : Fin B.card → Fin n) : Finset (W n) :=
  Finset.univ.filter (fun x => geomOffset B ring (geomDelta x c))

noncomputable def Geom (A : Finset (W n)) : Prop :=
  ∃ (k : Nat) (B center : Fin k → W n) (ring : (j : Fin k) → Fin (B j).card → Fin n),
    (∀ j, 3 ≤ (B j).card ∧ Function.Injective (ring j) ∧
      ∀ i : Fin n, i ∈ B j ↔ ∃ h, ring j h = i) ∧
    (∀ j l, j ≠ l → Disjoint (B j) (B l)) ∧
    (∀ i : Fin n, ∃ j, i ∈ B j) ∧
    let piece := fun j : Fin k => geomPiece (B j) (center j) (ring j)
    (∀ j : Fin k, j.val = 0 ∨ ∃ h, h < j ∧ ∃ x, x ∈ piece j ∧ x ∈ piece h) ∧
    (∀ x, x ∈ A ↔ ∃ j, x ∈ piece j)

private theorem geomPiece_card (B c : W n) (ring : Fin B.card → Fin n) :
    (geomPiece B c ring).card ≤ 1+2*B.card := by
  let S := B.image (fun i => ({i} : W n))
  let E := Finset.univ.image (fun h : Fin B.card => ({ring h, ring (geomNext h)} : W n))
  let T := insert (∅ : W n) (S ∪ E)
  have hsub : geomPiece B c ring ⊆ T.image (fun s => geomDelta s c) := by
    intro x hx
    refine Finset.mem_image.mpr ⟨geomDelta x c, ?_, geomDelta_cancel x c⟩
    have off : geomOffset B ring (geomDelta x c) := (Finset.mem_filter.mp hx).2
    rcases off with e | ⟨i, hi, e⟩ | ⟨h, l, hl, e⟩
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inl (Finset.mem_image.mpr ⟨i, hi, e.symm⟩))))
    · have el : l = geomNext h := Fin.ext hl
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨h, Finset.mem_univ h, by rw [e, el]⟩))))
  have hs : S.card ≤ B.card := Finset.card_image_le
  have he : E.card ≤ B.card := by
    calc
      E.card ≤ (Finset.univ : Finset (Fin B.card)).card := Finset.card_image_le
      _ = B.card := by simp
  have hu := Finset.card_union_le S E
  have ht := Finset.card_insert_le (∅ : W n) (S ∪ E)
  calc
    (geomPiece B c ring).card ≤ (T.image (fun s => geomDelta s c)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ 1+2*B.card := by change (insert (∅ : W n) (S ∪ E)).card ≤ _; omega

private def geomPrefix {α : Type*} [DecidableEq α] (P : Fin k → Finset α) (t : ℕ) : Finset α :=
  (Finset.univ.filter (fun j : Fin k => j.val < t)).biUnion P

private theorem mem_geomPrefix {α : Type*} [DecidableEq α] (P : Fin k → Finset α) (t : ℕ) (x : α) :
    x ∈ geomPrefix P t ↔ ∃ j : Fin k, j.val < t ∧ x ∈ P j := by
  simp [geomPrefix, Finset.mem_biUnion]

private theorem geomPrefix_zero {α : Type*} [DecidableEq α] (P : Fin k → Finset α) :
    geomPrefix P 0 = ∅ := by
  ext x
  simp [mem_geomPrefix]

private theorem geomPrefix_succ {α : Type*} [DecidableEq α] (P : Fin k → Finset α) (t : ℕ) (ht : t < k) :
    geomPrefix P (t+1) = geomPrefix P t ∪ P ⟨t, ht⟩ := by
  ext x
  simp only [mem_geomPrefix, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hx⟩
    by_cases h : j.val < t
    · exact Or.inl ⟨j, h, hx⟩
    · have e : j = (⟨t, ht⟩ : Fin k) := Fin.ext (by change j.val = t; omega)
      exact Or.inr (e ▸ hx)
  · rintro (⟨j, hj, hx⟩ | hx)
    · exact ⟨j, by omega, hx⟩
    · exact ⟨⟨t, ht⟩, Nat.lt_succ_self _, hx⟩

private theorem geomPrefix_card (B : Fin k → W n) (P : Fin k → Finset (W n))
    (hpiece : ∀ j, (P j).card ≤ 1+2*(B j).card)
    (hdis : ∀ j l, j ≠ l → Disjoint (B j) (B l))
    (hattach : ∀ j, j.val = 0 ∨ ∃ l, l < j ∧ ∃ x, x ∈ P j ∧ x ∈ P l) :
    ∀ t ≤ k, (geomPrefix P t).card ≤ 1+2*(geomPrefix B t).card := by
  intro t
  induction t with
  | zero => simp [geomPrefix_zero]
  | succ t ih =>
    intro ht
    have htk : t < k := by omega
    let j : Fin k := ⟨t, htk⟩
    change (geomPrefix P (t+1)).card ≤ 1+2*(geomPrefix B (t+1)).card
    rw [geomPrefix_succ P t htk, geomPrefix_succ B t htk]
    change (geomPrefix P t ∪ P j).card ≤ 1+2*(geomPrefix B t ∪ B j).card
    by_cases ht0 : t = 0
    · simpa [ht0, geomPrefix_zero] using hpiece j
    have hd : Disjoint (geomPrefix B t) (B j) := by
      apply Finset.disjoint_left.mpr
      intro i hi hb
      obtain ⟨l, hl, hil⟩ := (mem_geomPrefix B t i).mp hi
      have hlj : l ≠ j := by
        intro e
        have hh : l.val = t := congrArg Fin.val e
        omega
      exact Finset.disjoint_left.mp (hdis l j hlj) hil hb
    have hor := hattach j
    have hj0 : j.val ≠ 0 := ht0
    obtain ⟨l, hl, x, hxj, hxl⟩ := hor.resolve_left hj0
    have hInt : 0 < (geomPrefix P t ∩ P j).card := by
      apply Finset.card_pos.mpr
      exact ⟨x, Finset.mem_inter.mpr ⟨(mem_geomPrefix P t x).mpr ⟨l, hl, hxl⟩, hxj⟩⟩
    have hc := Finset.card_union_add_card_inter (geomPrefix P t) (P j)
    have hprev := ih (by omega : t ≤ k)
    have hlast := hpiece j
    rw [Finset.card_union_of_disjoint hd]
    omega

private def geomLow (c : W n) (i : Fin n) (t : W n) : W n := geomDelta t (c.erase i)

private theorem geomLow_injective (c : W n) (i : Fin n) : Function.Injective (geomLow c i) := by
  intro s t e
  simpa only [geomLow, geomDelta_cancel] using congrArg (fun x => geomDelta x (c.erase i)) e

private theorem geomLow_notMem (c : W n) (i : Fin n) (t : W n) (ht : i ∉ t) :
    i ∉ geomLow c i t := by
  simp [geomLow, geomDelta, ht]

private theorem geomLow_offsets (c : W n) (i : Fin n) (t : W n) (ht : i ∉ t) :
    geomDelta (geomLow c i t) c = (if i ∈ c then insert i t else t) ∧
    geomDelta (insert i (geomLow c i t)) c = (if i ∈ c then t else insert i t) := by
  have hn := geomLow_notMem c i t ht
  by_cases hi : i ∈ c
  all_goals
    simp only [hi, if_true, if_false]
    constructor <;> ext q <;> by_cases hq : q = i
    all_goals
      first
      | subst q; simp [geomDelta, hn, hi, ht]
      | simp only [geomLow, geomDelta, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_erase, hq, false_or, not_false_eq_true, true_and]; tauto

private theorem geom_freq_pos {row : Fin m → W n} {x : W n}
    (hx : x ∈ Finset.univ.image row) : 1 ≤ freq row x := by
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

theorem geom_sufficient (row : Fin m → W n) (_hn : 3 ≤ n) (hinj : Function.Injective row)
    (hg : Geom (Finset.univ.image row)) : Robust 2 row ∧ m ≤ 2*n+1 := by
  classical
  obtain ⟨k, B, c, ring, hring, hdis, hcover, hattach, hA⟩ := hg
  let P := fun j => geomPiece (B j) (c j) (ring j)
  change (∀ j : Fin k, j.val = 0 ∨ ∃ l, l < j ∧ ∃ x, x ∈ P j ∧ x ∈ P l) at hattach
  change (∀ x, x ∈ Finset.univ.image row ↔ ∃ j, x ∈ P j) at hA
  constructor
  · apply (robust row 2).mpr
    intro i
    obtain ⟨j, hij⟩ := hcover i
    obtain ⟨hcard, hjinj, hrange⟩ := hring j
    obtain ⟨h, hh⟩ := (hrange i).mp hij
    obtain ⟨p, hp, hph, hnh, hpn⟩ := geomNeighbors hcard h
    let a := ring j p
    let b := ring j (geomNext h)
    have hai : a ≠ i := fun e => hph (hjinj (e.trans hh.symm))
    have hbi : b ≠ i := fun e => hnh (hjinj (e.trans hh.symm))
    have hab : a ≠ b := fun e => hpn (hjinj e)
    have haB : a ∈ B j := (hrange a).mpr ⟨p, rfl⟩
    have hbB : b ∈ B j := (hrange b).mpr ⟨geomNext h, rfl⟩
    let U : Finset (W n) := {∅, {a}, {b}}
    have ha0 : ({a} : W n) ≠ ∅ := by simp
    have habS : ({a} : W n) ≠ {b} := by simpa using hab
    have hu : U.card = 3 := by simp [U, ha0, habS]
    have hedge (t : W n) (ht : t ∈ U) :
        i ∉ t ∧ geomOffset (B j) (ring j) t ∧ geomOffset (B j) (ring j) (insert i t) := by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨by simp, Or.inl rfl, Or.inr (Or.inl ⟨i, hij, by simp⟩)⟩
      · refine ⟨by simpa using Ne.symm hai, Or.inr (Or.inl ⟨a, haB, rfl⟩),
          Or.inr (Or.inr ⟨p, h, ?_, ?_⟩)⟩
        · exact congrArg Fin.val hp.symm
        · change ({i, a} : W n) = {a, ring j h}
          ext q; simp [hh, or_comm]
      · refine ⟨by simpa using Ne.symm hbi, Or.inr (Or.inl ⟨b, hbB, rfl⟩),
          Or.inr (Or.inr ⟨h, geomNext h, rfl, ?_⟩)⟩
        change ({i, b} : W n) = {ring j h, b}
        rw [hh]
    let T := U.image (geomLow (c j) i)
    have hT : T.card = 3 := (Finset.card_image_of_injective U (geomLow_injective (c j) i)).trans hu
    have hrow (x : W n) (hx : x ∈ T) : x ∈ lows i ∧
        x ∈ Finset.univ.image row ∧ insert i x ∈ Finset.univ.image row := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hnt, hto, hito⟩ := hedge t ht
      obtain ⟨e, ei⟩ := geomLow_offsets (c j) i t hnt
      refine ⟨(lowMem ..).mpr (geomLow_notMem _ _ _ hnt), (hA _).mpr ⟨j, ?_⟩,
        (hA _).mpr ⟨j, ?_⟩⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [e]
        split_ifs <;> assumption
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ei]
        split_ifs <;> assumption
    change 3 ≤ pairs (freq row) i
    calc
      3 = T.sum (fun _ => (1 : ℕ)) := by simp [hT]
      _ ≤ T.sum (fun x => min (freq row x) (freq row (insert i x))) := by
        apply Finset.sum_le_sum
        intro x hx
        exact le_min (geom_freq_pos (hrow x hx).2.1) (geom_freq_pos (hrow x hx).2.2)
      _ ≤ pairs (freq row) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; exact (hrow x hx).1)
          (fun _ _ _ => Nat.zero_le _)
  · have eP : geomPrefix P k = Finset.univ.image row := by
      ext x
      rw [mem_geomPrefix, hA]
      exact ⟨fun ⟨j, _, hx⟩ => ⟨j, hx⟩, fun ⟨j, hx⟩ => ⟨j, j.isLt, hx⟩⟩
    have eB : geomPrefix B k = Finset.univ := by
      ext i
      rw [mem_geomPrefix]
      exact ⟨fun _ => Finset.mem_univ _, fun _ =>
        let ⟨j, hj⟩ := hcover i; ⟨j, j.isLt, hj⟩⟩
    have hc := geomPrefix_card B P (fun j => geomPiece_card (B j) (c j) (ring j)) hdis hattach k le_rfl
    rw [eP, eB, Finset.card_image_of_injective _ hinj] at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
end GeometrySufficientSection

section CornerCycleSection
open scoped BigOperators Classical

lemma one_step_zero {ι : Type*} [Fintype ι] (succ : ι ≃ ι) (f : ι → Int) (p : ι)
    (hf : ∀ i, i ≠ p → f (succ i) = f i) : f (succ p) = f p := by
  classical
  have e : (∑ i, (f (succ i) - f i)) = 0 := by
    rw [Finset.sum_sub_distrib, succ.sum_comp f, sub_self]
  have h := Finset.sum_eq_single p (s := (Finset.univ : Finset ι))
    (f := fun i => f (succ i) - f i) (fun i _ ne => sub_eq_zero.mpr (hf i ne)) (by simp)
  omega

lemma corners_succ_equal {n l : Nat} (hn : 3 ≤ l) {ring : Fin l → Fin n}
    (ir : Function.Injective ring) (center : Fin l → W n)
    (step : ∀ i, center (cycNext i) = center i ∨
      center (cycNext i) = flipBit (ring (cycNext i)) (center i)) :
    ∀ i, center (cycNext i) = center i := by
  obtain ⟨m,rfl⟩ : ∃ m, l = m+3 := ⟨l-3,by omega⟩
  let succ : Fin (m+3) ≃ Fin (m+3) := Equiv.addRight 1
  have su (i : Fin (m+3)) : succ i = cycNext i := (cycNext_eq i).symm
  intro i
  ext k
  let f : Fin (m+3) → Int := fun j => if k ∈ center j then 1 else 0
  have hu (j : Fin (m+3)) (ne : k ≠ ring (succ j)) : f (succ j) = f j := by
    have st := step j
    rw [←su] at st
    rcases st with h | h <;> simp [f,h,flip_mem,ne]
  have e : f (succ i) = f i := by
    by_cases ne : k = ring (succ i)
    · refine one_step_zero succ f i (fun j nj => hu j ?_)
      intro e
      exact nj (succ.injective (ir (e.symm.trans ne)))
    · exact hu i ne
  rw [su] at e
  by_cases h : k ∈ center (cycNext i) <;> by_cases h' : k ∈ center i <;> simp_all [f]

lemma corners_constant {n l : Nat} (hn : 3 ≤ l) (center : Fin l → W n)
    (step : ∀ i, center (cycNext i) = center i) (i : Fin l) :
    center i = center ⟨0,by omega⟩ := by
  have h (j : Nat) : ∀ hj : j < l, center ⟨j,hj⟩ = center ⟨0,by omega⟩ := by
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
        intro hj
        let q : Fin l := ⟨j,by omega⟩
        have e : cycNext q = ⟨j+1,hj⟩ := by
          apply Fin.ext
          change (j+1)%l = j+1
          exact Nat.mod_eq_of_lt hj
        rw [←e, step]
        exact ih q.isLt
  exact h i.val i.isLt
end CornerCycleSection

section SharedCornersSection
open scoped Classical

private def AxisPoint (i : Fin n) (x y : W n) : Prop :=
  y = x ∨ y = flipBit i x

private lemma axisPoint_symm {i : Fin n} {x y : W n} (h : AxisPoint i x y) :
    AxisPoint i y x := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (flip_self i x).symm

private lemma axisPoint_trans {i : Fin n} {x y z : W n} (h : AxisPoint i x y)
    (g : AxisPoint i y z) : AxisPoint i x z := by
  rcases h with rfl | rfl
  · exact g
  · rcases g with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (flip_self i x)

private lemma fullSq_low_edge {w : W n → Nat} {i j : Fin n} {x : W n}
    (ne : i ≠ j) (h : FullSq w i j x) :
    ∃ p, AxisPoint j x p ∧ p ∈ doubled w j ∧ flipBit i p ∈ doubled w j := by
  have low {p : W n} (lo : j ∉ p) (hp : FullSq w i j p) :
      p ∈ doubled w j ∧ flipBit i p ∈ doubled w j := by
    exact ⟨doubled_mem.mpr ⟨lo, hp.1, hp.2.2.1⟩,
      doubled_mem.mpr ⟨flip_preserve_low ne lo, hp.2.1,
        by simpa only [flip_comm j i p] using hp.2.2.2⟩⟩
  by_cases hit : j ∈ x
  · exact ⟨flipBit j x, Or.inr rfl, low (by simp [flip_mem, hit]) (fullSq_rotate h)⟩
  · exact ⟨x, Or.inl rfl, low hit h⟩

private lemma three_path_root {S : Finset (W n)} {a b : Fin n} {r u : W n}
    (ne : a ≠ b) (shape : S = {r, flipBit a r, flipBit b r})
    (hu : u ∈ S) (hv : flipBit a u ∈ S) : r = u ∨ r = flipBit a u := by
  rw [shape] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with e | e | e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, flip_self])
  · rw [e] at hv
    rcases hv with h | h | h
    · exact (flip_two_ne_self ne _ h).elim
    · exact (flip_two_ne ne _ _ h).elim
    · exact (flip_two_ne ne _ _ h).elim

private lemma swap_edge_order {i j : Fin n} {x p r : W n}
    (hp : AxisPoint j x p) (hr : AxisPoint i p r) :
    ∃ a, AxisPoint i x a ∧ AxisPoint j a r := by
  rcases hp with rfl | rfl
  · exact ⟨r, hr, Or.inl rfl⟩
  · rcases hr with rfl | rfl
    · exact ⟨x, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨flipBit i x, Or.inr rfl, Or.inr (flip_comm i j x)⟩

private lemma squares_shared_edge {w : W n → Nat} {i j k : Fin n} {x y : W n}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (card : (doubled w j).card = 3)
    (hx : FullSq w i j x) (hy : FullSq w j k y) :
    ∃ r, (∃ a, AxisPoint i x a ∧ AxisPoint j a r) ∧
      (∃ b, AxisPoint k y b ∧ AxisPoint j b r) := by
  obtain ⟨p, hp, pm, pf⟩ := fullSq_low_edge ij hx
  obtain ⟨q, hq, qm, qf⟩ := fullSq_low_edge jk.symm (fullSq_swap hy)
  obtain ⟨r, shape⟩ := three_path card ik pm pf qm qf
  have shape' : doubled w j = {r, flipBit k r, flipBit i r} := by
    rw [shape]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact ⟨r, swap_edge_order hp (three_path_root ik shape pm pf),
    swap_edge_order hq (three_path_root ik.symm shape' qm qf)⟩

private lemma square_corner_join {w : W n → Nat} {i j : Fin n} {x p q : W n}
    (hx : FullSq w i j x)
    (left : ∃ b, AxisPoint j x b ∧ AxisPoint i b p)
    (right : ∃ a, AxisPoint i x a ∧ AxisPoint j a q) :
    ∃ c, FullSq w i j c ∧ AxisPoint i p c ∧ AxisPoint j q c := by
  obtain ⟨b, hb, hp⟩ := left
  obtain ⟨a, ha, hq⟩ := right
  have fb : FullSq w i j b := by
    rcases hb with e | e
    · simpa only [e] using hx
    · simpa only [e] using fullSq_rotate hx
  rcases ha with rfl | rfl
  · exact ⟨b, fb, axisPoint_symm hp, axisPoint_trans (axisPoint_symm hq) hb⟩
  · have hb' : AxisPoint j (flipBit i x) (flipBit i b) := by
      rcases hb with e | e
      · exact Or.inl (congrArg (flipBit i) e)
      · exact Or.inr ((congrArg (flipBit i) e).trans (flip_comm i j x))
    exact ⟨flipBit i b, fullSq_swap (fullSq_rotate (fullSq_swap fb)),
      axisPoint_trans (axisPoint_symm hp) (Or.inr rfl),
      axisPoint_trans (axisPoint_symm hq) hb'⟩

lemma ring_centers {n l : Nat} {w : W n → Nat} (one : ∀ x, w x ≤ 1)
    (pc : ∀ i, pairs w i = 3) {ring : Fin l → Fin n} (ir : Function.Injective ring)
    (hl : 3 ≤ l) (hs : ∀ h, HasSq w (ring h) (ring (cycNext h))) :
    ∃ c, ∀ h, FullSq w (ring h) (ring (cycNext h)) c := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 3 := ⟨l - 3, by omega⟩
  let next : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addRight 1
  have su (h : Fin (m + 3)) : next h = cycNext h := (cycNext_eq h).symm
  have first_ne (h : Fin (m + 3)) : h ≠ next h := by
    intro e
    change h = h + 1 at e
    have z : (0 : Fin (m + 3)) = 1 := add_left_cancel (by simpa only [add_zero] using e)
    have v := congrArg Fin.val z
    simp [Fin.val_one] at v
  have second_ne (h : Fin (m + 3)) : h ≠ next (next h) := by
    intro e
    change h = (h + 1) + 1 at e
    rw [add_assoc] at e
    have z : (0 : Fin (m + 3)) = 1 + 1 := add_left_cancel (by simpa only [add_zero] using e)
    have v := congrArg Fin.val z
    norm_num [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)] at v
  have sq (h : Fin (m + 3)) : ∃ x, FullSq w (ring h) (ring (next h)) x := by
    rw [su]
    exact hs h
  choose base hbase using sq
  have sharedExists (h : Fin (m + 3)) :
      ∃ r, (∃ a, AxisPoint (ring h) (base h) a ∧ AxisPoint (ring (next h)) a r) ∧
        (∃ b, AxisPoint (ring (next (next h))) (base (next h)) b ∧
          AxisPoint (ring (next h)) b r) :=
    squares_shared_edge (fun e => first_ne h (ir e))
      (fun e => first_ne (next h) (ir e)) (fun e => second_ne h (ir e))
      ((doubled_card one _).trans (pc _)) (hbase h) (hbase (next h))
  choose shared hshared using sharedExists
  have cornerExists (h : Fin (m + 3)) :
      ∃ c, FullSq w (ring h) (ring (next h)) c ∧
        AxisPoint (ring h) (shared (next.symm h)) c ∧
        AxisPoint (ring (next h)) (shared h) c := by
    have p := (hshared (next.symm h)).2
    rw [next.apply_symm_apply] at p
    exact square_corner_join (hbase h) p (hshared h).1
  choose center hc using cornerExists
  have step (h : Fin (m + 3)) : center (cycNext h) = center h ∨
      center (cycNext h) = flipBit (ring (cycNext h)) (center h) := by
    rw [←su]
    have p := (hc (next h)).2.1
    rw [next.symm_apply_apply] at p
    exact axisPoint_trans (axisPoint_symm (hc h).2.2) p
  have he := corners_succ_equal hl ir center step
  refine ⟨center ⟨0, by omega⟩, ?_⟩
  intro h
  rw [← corners_constant hl center he h, ← su]
  exact (hc h).1
end SharedCornersSection

section CyclePiecesSection
open scoped BigOperators Classical symmDiff

lemma cycNext_injective (hd : 3 ≤ d) : Function.Injective (@cycNext d) := by
  obtain ⟨m,rfl⟩ : ∃ m, d = m+3 := ⟨d-3,by omega⟩
  intro a b e
  rw [cycNext_eq,cycNext_eq] at e
  exact add_right_cancel e

lemma cyclicPair_injective {d : Nat} (hd : 3 ≤ d) {ring : Fin d → Fin n}
    (inj : Function.Injective ring) : Function.Injective (fun h => ({ring h,ring (cycNext h)} : W n)) := by
  intro a b e
  change ({ring a,ring (cycNext a)} : W n) = {ring b,ring (cycNext b)} at e
  have hm : ring a ∈ ({ring b, ring (cycNext b)} : W n) := by rw [←e]; simp
  rcases Finset.mem_insert.mp hm with h | h
  · exact inj h
  · have ab : a = cycNext b := inj (Finset.mem_singleton.mp h)
    have hh : ring (cycNext a) ∈ ({ring b,ring (cycNext b)} : W n) := by rw [←e]; simp
    have nb : cycNext a ≠ cycNext b := by
      intro en
      have hb := cycNext_injective hd en
      obtain ⟨_,_,_,hf,_⟩ := geomNeighbors hd b
      exact hf (ab.symm.trans hb)
    have cb : cycNext a = b := by
      apply inj
      simpa [Finset.mem_insert, Finset.mem_singleton, show ring (cycNext a) ≠ ring (cycNext b) from fun f => nb (inj f)] using hh
    obtain ⟨p,hp,_,_,hne⟩ := geomNeighbors hd b
    exact (hne ((cycNext_injective hd (hp.trans cb.symm)).trans ab)).elim

lemma geomPiece_exact (B c : W n) (ring : Fin B.card → Fin n)
    (hd : 3 ≤ B.card) (inj : Function.Injective ring) :
    (geomPiece B c ring).card = 2*B.card+1 := by
  let S := B.image (fun i => ({i} : W n))
  let E := Finset.univ.image (fun h : Fin B.card => ({ring h,ring (cycNext h)} : W n))
  let T : Finset (W n) := insert ∅ (S ∪ E)
  have form (x : W n) : x ∈ T ↔ geomOffset B ring x := by
    simp only [T,S,E,geomOffset,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro (e | ⟨i,hi,e⟩ | ⟨h,e⟩)
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨i,hi,e.symm⟩)
      · exact Or.inr (Or.inr ⟨h,cycNext h,rfl,e.symm⟩)
    · rintro (e | ⟨i,hi,e⟩ | ⟨h,l,hl,e⟩)
      · exact Or.inl e
      · exact Or.inr (Or.inl ⟨i,hi,e.symm⟩)
      · have eq : l = cycNext h := Fin.ext hl
        exact Or.inr (Or.inr ⟨h,by rw [←eq,e]⟩)
  have eq : geomPiece B c ring = T.image (fun x => geomDelta x c) := by
    ext x
    simp only [geomPiece,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,form]
    constructor
    · intro hx; exact ⟨geomDelta x c,hx,geomDelta_cancel x c⟩
    · rintro ⟨y,hy,rfl⟩; simpa only [geomDelta_cancel] using hy
  have cs : S.card = B.card := Finset.card_image_of_injective _ (fun _ _ e => Finset.singleton_inj.mp e)
  have ce : E.card = B.card := by
    unfold E
    simp [Finset.card_image_of_injective _ (cyclicPair_injective hd inj)]
  have memS {x : W n} (hx : x ∈ S) : x.card = 1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simp
  have memE {x : W n} (hx : x ∈ E) : x.card = 2 := by
    obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.card_pair
    intro e
    obtain ⟨_,_,_,no,_⟩ := geomNeighbors hd h
    exact no (inj e).symm
  have dis : Disjoint S E := Finset.disjoint_left.mpr (fun x hs he => by
    have := memS hs; have := memE he; omega)
  have empty : (∅ : W n) ∉ S ∪ E := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · simpa using memS h
    · simpa using memE h
  rw [eq, Finset.card_image_of_injective _ (fun x y e => by
    simpa only [geomDelta_cancel] using congrArg (fun t => geomDelta t c) e)]
  change (insert ∅ (S ∪ E)).card = _
  rw [Finset.card_insert_of_notMem empty, Finset.card_union_of_disjoint dis,cs,ce]
  omega

lemma geomDelta_empty (c : W n) : geomDelta ∅ c = c := by simp [geomDelta]

lemma geomDelta_single (c : W n) (i : Fin n) : geomDelta {i} c = flipBit i c := by
  exact symmDiff_comm {i} c

lemma geomDelta_pair (c : W n) {i j : Fin n} (h : i ≠ j) :
    geomDelta {i,j} c = flipBit i (flipBit j c) := by
  change ({i,j} : W n) ∆ c = (c ∆ {j}) ∆ {i}
  have e : ({j} : W n) ∆ {i} = {i,j} := by
    rw [Finset.symmDiff_eq_union (by simpa using h.symm)]
    ext q
    simp [or_comm]
  rw [symmDiff_assoc, e, symmDiff_comm]

lemma geomPiece_variation {B c : W n} {ring : Fin B.card → Fin n}
    (cover : ∀ i, i ∈ B ↔ ∃ h, ring h = i) {x y : W n}
    (hx : x ∈ geomPiece B c ring) (hy : y ∈ geomPiece B c ring)
    (i : Fin n) (hi : i ∉ B) : i ∈ x ↔ i ∈ y := by
  have same {x : W n} (hx : x ∈ geomPiece B c ring) : i ∈ x ↔ i ∈ c := by
    have om : i ∉ geomDelta x c := by
      have h : geomOffset B ring (geomDelta x c) := (Finset.mem_filter.mp hx).2
      rcases h with e | ⟨j,hj,e⟩ | ⟨h,l,_,e⟩
      · simp [e]
      · have ne : i ≠ j := fun h => hi (h ▸ hj)
        simp [e,ne]
      · have h1 : i ≠ ring h := fun e => hi (cover i |>.mpr ⟨h,e.symm⟩)
        have h2 : i ≠ ring l := fun e => hi (cover i |>.mpr ⟨l,e.symm⟩)
        simp [e,h1,h2]
    simp only [geomDelta,Finset.mem_union,Finset.mem_sdiff] at om
    tauto
  exact (same hx).trans (same hy).symm

lemma geomPiece_pos {w : W n → Nat} {B c : W n} {ring : Fin B.card → Fin n}
    (hd : 3 ≤ B.card) (inR : Function.Injective ring)
    (cover : ∀ i, i ∈ B ↔ ∃ h, ring h = i)
    (sq : ∀ h, FullSq w (ring h) (ring (cycNext h)) c)
    {x : W n} (hx : x ∈ geomPiece B c ring) : 0 < w x := by
  have off : geomOffset B ring (geomDelta x c) := (Finset.mem_filter.mp hx).2
  have shift := geomDelta_cancel x c
  rcases off with e | ⟨i,hi,e⟩ | ⟨h,l,hl,e⟩
  · rw [e,geomDelta_empty] at shift
    rw [←shift]
    exact (sq ⟨0,by omega⟩).1
  · rw [e,geomDelta_single] at shift
    obtain ⟨h,rfl⟩ := (cover i).mp hi
    rw [←shift]
    exact (sq h).2.1
  · have hle : l = cycNext h := Fin.ext hl
    subst l
    have ne : ring h ≠ ring (cycNext h) := by
      intro ee
      obtain ⟨_,_,_,no,_⟩ := geomNeighbors hd h
      exact no (inR ee).symm
    rw [e,geomDelta_pair c ne] at shift
    rw [←shift]
    exact (sq h).2.2.2
end CyclePiecesSection

section PieceAttachmentSection
private def PieceAgree {n : ℕ} (D : Finset (Fin n)) (Q : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, ∀ i ∉ D, i ∈ x ↔ i ∈ y

private def PieceStep {n k : ℕ} (P : Fin k → Finset (Finset (Fin n)))
    (a b : Finset (Fin k) × List (Fin k)) : Prop :=
  ∃ j, j ∉ a.1 ∧ (a.1 = ∅ ∨ (P j ∩ a.1.biUnion P).Nonempty) ∧
    b = (insert j a.1,a.2 ++ [j])

private def PieceChain {n k : ℕ} (P : Fin k → Finset (Finset (Fin n)))
    (T : Finset (Fin k)) (l : List (Fin k)) : Prop :=
  Relation.ReflTransGen (PieceStep P) (∅,[]) (T,l)

private theorem PieceChain.nil {n k : ℕ} {P : Fin k → Finset (Finset (Fin n))} :
    PieceChain P ∅ [] := Relation.ReflTransGen.refl

private theorem PieceChain.snoc {n k : ℕ} {P : Fin k → Finset (Finset (Fin n))}
    {T l j} (h : PieceChain P T l) (hj : j ∉ T)
    (link : T = ∅ ∨ (P j ∩ T.biUnion P).Nonempty) :
    PieceChain P (insert j T) (l ++ [j]) :=
  Relation.ReflTransGen.tail h ⟨j,hj,link,rfl⟩

private theorem pieceChain_order {n k : ℕ} {P : Fin k → Finset (Finset (Fin n))}
    {T l} (h : PieceChain P T l) :
    l.toFinset = T ∧ l.Nodup ∧
      ∀ (a : Nat) (ha : a < l.length), a = 0 ∨ ∃ (b : Nat) (hb : b < a),
        ∃ x, x ∈ P (l[a]'ha) ∧ x ∈ P (l[b]'(hb.trans ha)) := by
  change (T,l).2.toFinset = (T,l).1 ∧ (T,l).2.Nodup ∧
    ∀ (a : Nat) (ha : a < (T,l).2.length), a = 0 ∨ ∃ (b : Nat) (hb : b < a),
      ∃ x, x ∈ P ((T,l).2[a]'ha) ∧ x ∈ P ((T,l).2[b]'(hb.trans ha))
  unfold PieceChain at h
  generalize (T,l) = state at h ⊢
  induction h with
  | refl => simp
  | @tail current next _ hn ih =>
      obtain ⟨T,l⟩ := current
      obtain ⟨j,hj,hlink,rfl⟩ := hn
      dsimp at ih hj hlink ⊢
      obtain ⟨hT, hn, ho⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [List.toFinset_append, hT]
        ext a
        simp [or_comm]
      · apply List.nodup_append'.mpr
        refine ⟨hn, by simp, List.disjoint_iff_ne.mpr ?_⟩
        intro a ha b hb hab
        have hb' : b = j := by simpa using hb
        have ha' : a ∈ T := hT ▸ List.mem_toFinset.mpr ha
        rw [hab, hb'] at ha'
        exact hj ha'
      · intro a ha
        by_cases hal : a < l.length
        · rcases ho a hal with h0 | ⟨b, hb, x, hxa, hxb⟩
          · exact Or.inl h0
          · refine Or.inr ⟨b, hb, x, ?_, ?_⟩
            · rwa [List.getElem_append_left hal]
            · rwa [List.getElem_append_left (hb.trans hal)]
        · have habound : a < l.length + 1 := by simpa using ha
          have hae : a = l.length := by omega
          have hja : (l ++ [j])[a]'ha = j := by
            rw [List.getElem_append_right (by omega : l.length ≤ a)]
            simp [hae]
          rcases hlink with he | ⟨x, hx⟩
          · left
            have hc := List.toFinset_card_of_nodup hn
            rw [hT, he, Finset.card_empty] at hc
            omega
          · have hx' := Finset.mem_inter.mp hx
            obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx'.2
            have hbl : b ∈ l := List.mem_toFinset.mp (hT.symm ▸ hb)
            obtain ⟨c, hc, hcb⟩ := List.mem_iff_getElem.mp hbl
            refine Or.inr ⟨c, by omega, x, ?_, ?_⟩
            · simpa only [hja] using hx'.1
            · simpa only [List.getElem_append_left hc, hcb] using hxb

private theorem pieceChain_card {n k : ℕ}
    {B : Fin k → Finset (Fin n)} {P : Fin k → Finset (Finset (Fin n))}
    (hB : ∀ j l, j ≠ l → Disjoint (B j) (B l))
    (hcard : ∀ j, (P j).card = 2 * (B j).card + 1)
    (hP : ∀ j, PieceAgree (B j) (P j))
    {T l} (h : PieceChain P T l) :
    PieceAgree (T.biUnion B) (T.biUnion P) ∧
      (T.Nonempty → (T.biUnion P).card = 2 * (T.biUnion B).card + 1) := by
  change PieceAgree ((T,l).1.biUnion B) ((T,l).1.biUnion P) ∧
    ((T,l).1.Nonempty → ((T,l).1.biUnion P).card = 2 * ((T,l).1.biUnion B).card + 1)
  unfold PieceChain at h
  generalize (T,l) = state at h ⊢
  induction h with
  | refl => simp [PieceAgree]
  | @tail current next _ hs ih =>
      obtain ⟨T,l⟩ := current
      obtain ⟨j,hj,hlink,rfl⟩ := hs
      dsimp at ih hj hlink ⊢
      rw [Finset.biUnion_insert, Finset.biUnion_insert]
      rcases hlink with rfl | ht
      · constructor
        · simpa using hP j
        · intro _
          simpa using hcard j
      · obtain ⟨w, hw⟩ := ht
        have hw' := Finset.mem_inter.mp hw
        have hne : T.Nonempty := by
          obtain ⟨b, hb, _⟩ := Finset.mem_biUnion.mp hw'.2
          exact ⟨b, hb⟩
        have hd : Disjoint (B j) (T.biUnion B) := by
          rw [disjoint_comm, Finset.disjoint_biUnion_left]
          intro b hb
          exact hB b j (fun e => hj (e ▸ hb))
        -- Distinct points in the intersection would need to differ on both disjoint supports.
        have hci : (P j ∩ T.biUnion P).card = 1 := by
          have hle : (P j ∩ T.biUnion P).card ≤ 1 := by
            apply Finset.card_le_one.mpr
            intro x hx y hy
            have hx' := Finset.mem_inter.mp hx
            have hy' := Finset.mem_inter.mp hy
            ext i
            by_cases hi : i ∈ B j
            · exact ih.1 x hx'.2 y hy'.2 i (Finset.disjoint_left.mp hd hi)
            · exact hP j x hx'.1 y hy'.1 i hi
          have hge : 1 ≤ (P j ∩ T.biUnion P).card := Finset.one_le_card.mpr ⟨w,hw⟩
          omega
        constructor
        · intro x hx y hy i hi
          have h₁ : i ∉ B j := fun hmem => hi (Finset.mem_union_left _ hmem)
          have h₂ : i ∉ T.biUnion B := fun hmem => hi (Finset.mem_union_right _ hmem)
          have agree (z : Finset (Fin n)) (hz : z ∈ P j ∪ T.biUnion P) : i ∈ z ↔ i ∈ w := by
            rcases Finset.mem_union.mp hz with hz | hz
            · exact hP j z hz w hw'.1 i h₁
            · exact ih.1 z hz w hw'.2 i h₂
          exact (agree x hx).trans (agree y hy).symm
        · intro _
          have hc := Finset.card_union_add_card_inter (P j) (T.biUnion P)
          rw [hci, hcard, ih.2 hne] at hc
          rw [Finset.card_union_of_disjoint hd]
          omega

private theorem pieceAttachment_subset {n k : ℕ}
    {B : Fin k → Finset (Fin n)} {P : Fin k → Finset (Finset (Fin n))}
    (hB : ∀ j l, j ≠ l → Disjoint (B j) (B l))
    (hcard : ∀ j, (P j).card = 2 * (B j).card + 1)
    (hP : ∀ j, PieceAgree (B j) (P j)) (S : Finset (Fin k)) :
    S.Nonempty → 2 * (S.biUnion B).card + 1 ≤ (S.biUnion P).card ∧
      ((S.biUnion P).card ≤ 2 * (S.biUnion B).card + 1 → ∃ l, PieceChain P S l) := by
  classical
  induction S using Finset.strongInductionOn
  all_goals
      rename_i S ih
      rintro ⟨j₀, hj₀⟩
      -- Grow a maximal attached subfamily; every unused piece is disjoint from its union.
      let C := S.powerset.filter (fun T => ∃ l, PieceChain P T l)
      have memC (T : Finset (Fin k)) : T ∈ C ↔ T ⊆ S ∧ ∃ l, PieceChain P T l := by
        simp [C]
      have hC₀ : {j₀} ∈ C := by
        apply (memC _).mpr
        exact ⟨Finset.singleton_subset_iff.mpr hj₀,
          [j₀], PieceChain.snoc PieceChain.nil (by simp) (Or.inl rfl)⟩
      obtain ⟨T, hTC, hmax⟩ := Finset.exists_max_image C Finset.card ⟨_, hC₀⟩
      obtain ⟨hTS, l, hl⟩ := (memC _).mp hTC
      have hTn : T.Nonempty := Finset.one_le_card.mp (by simpa using hmax _ hC₀)
      have hTc := (pieceChain_card hB hcard hP hl).2 hTn
      by_cases he : T = S
      · subst T
        exact ⟨hTc.ge, fun _ => ⟨l, hl⟩⟩
      · let R := S \ T
        have hRn : R.Nonempty := by
          by_contra h
          have hsub : S ⊆ T := by
            intro j hj
            by_contra hnj
            exact h ⟨j, Finset.mem_sdiff.mpr ⟨hj, hnj⟩⟩
          exact he (Finset.Subset.antisymm hTS hsub)
        have hRs : R ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          obtain ⟨j, hj⟩ := hTn
          intro e
          have h : j ∈ R := e.symm ▸ hTS hj
          exact (Finset.mem_sdiff.mp h).2 hj
        have hRc := (ih R hRs hRn).1
        have hBd : Disjoint (T.biUnion B) (R.biUnion B) := by
          apply Finset.disjoint_left.mpr
          intro i hi hi'
          obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
          obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hi'
          have hba : b ≠ a := by
            intro e
            subst b
            exact (Finset.mem_sdiff.mp hb).2 ha
          exact Finset.disjoint_left.mp (hB b a hba) hib hia
        have hPd : Disjoint (T.biUnion P) (R.biUnion P) := by
          apply Finset.disjoint_left.mpr
          intro x hx hx'
          obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx'
          obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
          have hnew : insert j T ∈ C := (memC _).mpr
            ⟨Finset.insert_subset_iff.mpr ⟨hjs, hTS⟩,
              l ++ [j], PieceChain.snoc hl hjt (Or.inr ⟨x, Finset.mem_inter.mpr ⟨hxj, hx⟩⟩)⟩
          have hle := hmax _ hnew
          rw [Finset.card_insert_of_notMem hjt] at hle
          omega
        have hTR : T ∪ R = S := Finset.union_sdiff_of_subset hTS
        have hBS : (S.biUnion B).card = (T.biUnion B).card + (R.biUnion B).card := by
          rw [← hTR, Finset.union_biUnion, Finset.card_union_of_disjoint hBd]
        have hPS : (S.biUnion P).card = (T.biUnion P).card + (R.biUnion P).card := by
          rw [← hTR, Finset.union_biUnion, Finset.card_union_of_disjoint hPd]
        exact ⟨by omega, fun h => by omega⟩

/-- Pieces supported on disjoint coordinate blocks attach in a single ordering at equality. -/
theorem pieceAttachment {n k : ℕ} (hn : 0 < n)
    (B : Fin k → Finset (Fin n)) (P : Fin k → Finset (Finset (Fin n)))
    (A : Finset (Finset (Fin n)))
    (hB : ∀ j l, j ≠ l → Disjoint (B j) (B l))
    (hcover : ∀ i : Fin n, ∃ j, i ∈ B j)
    (hcard : ∀ j, (P j).card = 2 * (B j).card + 1)
    (hsub : ∀ j, P j ⊆ A) (hA : A.card = 2 * n + 1)
    (hP : ∀ j, ∀ x ∈ P j, ∀ y ∈ P j, ∀ i ∉ B j, i ∈ x ↔ i ∈ y) :
    ∃ perm : Fin k ≃ Fin k,
      (∀ j, j.val = 0 ∨ ∃ h < j, ∃ x, x ∈ P (perm j) ∧ x ∈ P (perm h)) ∧
      ∀ x, x ∈ A ↔ ∃ j, x ∈ P j := by
  classical
  let S : Finset (Fin k) := Finset.univ
  obtain ⟨j₀, _⟩ := hcover ⟨0, hn⟩
  have hSn : S.Nonempty := ⟨j₀, Finset.mem_univ _⟩
  have hBU : S.biUnion B = Finset.univ := by
    ext i
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcover i
  have hBC : (S.biUnion B).card = n := by simp [hBU]
  have hPA : S.biUnion P ⊆ A := by
    intro x hx
    obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
    exact hsub j hxj
  have hle : (S.biUnion P).card ≤ 2 * (S.biUnion B).card + 1 := by
    rw [hBC, ← hA]
    exact Finset.card_le_card hPA
  obtain ⟨hge, hchain⟩ := pieceAttachment_subset hB hcard hP S hSn
  obtain ⟨l, hl⟩ := hchain hle
  have hfull : S.biUnion P = A := Finset.eq_of_subset_of_card_le hPA (by simpa [hBC, hA] using hge)
  obtain ⟨hT, hnd, ho⟩ := pieceChain_order hl
  have hlen : l.length = k := by
    rw [← List.toFinset_card_of_nodup hnd, hT]
    simp [S]
  let f (j : Fin k) : Fin k := l[j.val]'(by rw [hlen]; exact j.isLt)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hnd).mp hab
    · intro j
      have hj : j ∈ l := by
        apply List.mem_toFinset.mp
        rw [hT]
        exact Finset.mem_univ j
      obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hj
      exact ⟨⟨i, hlen ▸ hi⟩, h⟩
  let perm := Equiv.ofBijective f hbij
  refine ⟨perm, ?_, ?_⟩
  · intro j
    rcases ho j.val (hlen.symm ▸ j.isLt) with h | ⟨b, hb, x, hj, hx⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨b, hb.trans j.isLt⟩, hb, x, hj, hx⟩
  · intro x
    rw [← hfull]
    simp [S]
end PieceAttachmentSection

section CloseoutSection
open scoped BigOperators Classical

lemma freq_pos_image {row : Fin m → W n} {x : W n} :
    0 < freq row x ↔ x ∈ Finset.univ.image row := by
  rw [freq, Finset.card_pos]
  simp [Finset.Nonempty]

lemma geom_necessary (hn : 3 ≤ n) (row : Fin m → W n)
    (hr : Robust 2 row) (hm : m = 2*n+1) : Geom (Finset.univ.image row) := by
  classical
  let A := Finset.univ.image row
  let w := freq row
  have inj := (lower_bank (by omega) row hr).2 hm
  have ac : A.card = 2*n+1 := by
    simp [A, Finset.card_image_of_injective _ inj, hm]
  have mass : (∑ x, w x) = 2*n+1 := (allRows row).trans hm
  obtain ⟨one,p3,R,rs,rl,rd,squares⟩ := extremal_squares (by omega) ((robust row 2).mp hr) mass
  obtain ⟨k,B,ring,hring,hdis,hcover,redge⟩ := degreeTwoCyclePartition R rs rl rd
  have chain (j : Fin k) (h : Fin (B j).card) : HasSq w (ring j h) (ring j (cycNext h)) :=
    squares _ _ ((redge _ _).mpr ⟨j,h,cycNext h,rfl,Or.inl ⟨rfl,rfl⟩⟩)
  choose center hc using fun j : Fin k => ring_centers one p3 (hring j).2.1 (hring j).1 (chain j)
  let P := fun j : Fin k => geomPiece (B j) (center j) (ring j)
  have ps (j : Fin k) : P j ⊆ A := by
    intro x hx
    exact freq_pos_image.mp (geomPiece_pos (hring j).1 (hring j).2.1 (hring j).2.2 (hc j) hx)
  have cp (j : Fin k) : (P j).card = 2*(B j).card+1 :=
    geomPiece_exact _ _ _ (hring j).1 (hring j).2.1
  have var (j : Fin k) (x : W n) (hx : x ∈ P j) (y : W n) (hy : y ∈ P j) (i : Fin n) (hi : i ∉ B j) :
      i ∈ x ↔ i ∈ y := geomPiece_variation (hring j).2.2 hx hy i hi
  obtain ⟨e,attach,hA⟩ := pieceAttachment (by omega : 0 < n) B P A hdis hcover cp ps ac var
  refine ⟨k,fun j => B (e j),fun j => center (e j),fun j => ring (e j),
    fun j => hring (e j),fun j l ne => hdis _ _ (fun eq => ne (e.injective eq)),?_,attach,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hcover i
    exact ⟨e.symm j,by simpa using hj⟩
  · intro x
    change x ∈ A ↔ ∃ j, x ∈ P (e j)
    rw [hA x]
    constructor
    · rintro ⟨j,h⟩
      exact ⟨e.symm j,by simpa using h⟩
    · rintro ⟨j,h⟩
      exact ⟨e j,h⟩

lemma large_class (hn : 3 ≤ n) (row : Fin m → W n) :
    (Robust 2 row ∧ (∀ b (other : Fin b → W n), Robust 2 other → m ≤ b)) ↔
      Function.Injective row ∧ Geom (Finset.univ.image row) := by
  rw [large_minimal hn]
  constructor
  · rintro ⟨hr,hm⟩
    exact ⟨(lower_bank (by omega) row hr).2 hm,geom_necessary hn row hr hm⟩
  · rintro ⟨inj,hg⟩
    obtain ⟨hr,hm⟩ := geom_sufficient row hn inj hg
    exact ⟨hr,le_antisymm hm (lower_bank (by omega) row hr).1⟩
end CloseoutSection

end PEqualNP.Outside.L_meta_57948

open PEqualNP.Outside.L_meta_57948 in
theorem PEqualNP.Outside.L_meta_57948 : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 3 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let delta := fun x y : W => (x \ y) ∪ (y \ x)
  let geom := fun (A : Finset W) => ∃ (k : Nat) (B center : Fin k → W)
      (ring : (j : Fin k) → Fin (B j).card → Fin n),
    (∀ j, 3 ≤ (B j).card ∧ Function.Injective (ring j) ∧
      ∀ i : Fin n, i ∈ B j ↔ ∃ h, ring j h = i) ∧
    (∀ j l, j ≠ l → Disjoint (B j) (B l)) ∧
    (∀ i : Fin n, ∃ j, i ∈ B j) ∧
    let piece := fun j : Fin k => Finset.univ.filter (fun x : W =>
      let s := delta x (center j)
      s = ∅ ∨ (∃ i ∈ B j, s = {i}) ∨
        ∃ h l : Fin (B j).card, l.val = (h.val+1) % (B j).card ∧ s = {ring j h, ring j l})
    (∀ j : Fin k, j.val = 0 ∨ ∃ h, h < j ∧ ∃ x, x ∈ piece j ∧ x ∈ piece h) ∧
    (∀ x, x ∈ A ↔ ∃ j, x ∈ piece j)
  ∀ (m : Nat) (row : Fin m → W),
    let count := fun x : W => (Finset.univ.filter (fun a => row a = x)).card
    (keeps m row ∧ (∀ (b : Nat) (other : Fin b → W), keeps b other → m ≤ b)) ↔
    (n = 0 ∧ m = 0) ∨ (n = 1 ∧ ∀ x, count x = 3) ∨
    (n = 2 ∧ ∃ u : W, ∀ x, count x = if x = u then 1 else 2) ∨
    (3 ≤ n ∧ Function.Injective row ∧ geom (Finset.univ.image row)) := by
  classical
  intro n W' keeps' delta' geom' m row count'
  have hk (b : Nat) (other : Fin b → W n) : keeps' b other ↔ Robust 2 other :=
    (postedReduction n b other).trans (robust other 2).symm
  have hc (x : W n) : count' x = freq row x := by
    unfold count' freq
    congr 1
    ext j
    simp only [Finset.mem_filter]
  have gm (B c : W n) (ring : Fin B.card → Fin n) (x : W n) :
      x ∈ geomPiece B c ring ↔ geomOffset B ring (geomDelta x c) := by
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  have gd (x y : W n) : delta' x y = geomDelta x y := by
    let op (d : DecidableEq (Fin n)) : W n :=
      letI := d
      (x \ y) ∪ (y \ x)
    have eq : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    exact congrArg op eq
  have gp (i j : Fin n) :
      @Insert.insert (Fin n) (W n)
        (@Finset.instInsert (Fin n) (fun a b => Classical.propDecidable (a = b))) i {j} = inserted i {j} :=
    sameInsert _ _ _
  have hg (A : Finset (W n)) : geom' A ↔ Geom A := by
    simp only [geom', Geom, gm, geomOffset, gd, Finset.mem_filter, Finset.mem_univ, true_and,
      gp, @sameInsert] <;> simp (config := {zetaDelta := true}) only
  have him : @Finset.image (Fin m) (W n) (fun x y => Classical.propDecidable (x = y)) row Finset.univ =
      Finset.univ.image row := by
    ext x
    simp only [Finset.mem_image]
  simp only [hk,hc,hg,him]
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  rcases hn with rfl | rfl | rfl | hn
  · simpa using low_zero row
  · simpa using low_one row
  · have hi (x u : W 2) :
        @ite Nat (x = u) (Classical.propDecidable (x = u)) 1 2 = twoProfile u x := by
      by_cases e : x = u <;> simp [twoProfile,e]
    simpa [hi] using low_two row
  · have n0 : n ≠ 0 := by omega
    have n1 : n ≠ 1 := by omega
    have n2 : n ≠ 2 := by omega
    simpa [n0,n1,n2,hn] using large_class hn row
