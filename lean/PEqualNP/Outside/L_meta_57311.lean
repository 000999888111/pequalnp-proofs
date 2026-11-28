import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57311
open scoped BigOperators Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphSeedSamples

-- Weighted pairs and circuit normalization adapted from lean/PEqualNP/Outside/L_lib_1461.lean

-- at ae429b2efe101c20cc9d03042c45fcdb27f533e4.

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

def flip (j : Fin n) (x : W n) := if j∈x then x.erase j else insert j x
theorem memFlip {j b : Fin n} (x : W n) : b∈flip j x ↔ (if b=j then b∉x else b∈x) := by
  unfold flip; split_ifs <;> simp_all
theorem flipIns {j l : Fin n} (hne : j≠l) (x : W n) : flip l (insert j x)=insert j (flip l x) := by
  ext b; by_cases bj : b=j <;> by_cases bl : b=l <;> simp_all [memFlip]

def freq (row : Fin m → W n) (x : W n) := (Finset.univ.filter (fun j => row j=x)).card
def kept (row : Fin m → W n) (lost : Finset (Fin m)) := (Finset.univ\lost).image row
def flipPair (A : Finset (W n)) (i : Fin n) := ∃x∈lows i,x∈A ∧ insert i x∈A
theorem allRows (row : Fin m → W n) : ∑x,freq row x=m := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ row
  simpa [freq] using h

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
open scoped Classical
def Robust (d : ℕ) (row : Fin m → W n) := ∀lost : Finset (Fin m), lost.card≤d → ∀S p, Has (kept row lost) S p ↔ S=Finset.univ
theorem robust (row : Fin m → W n) (d : ℕ) : Robust d row ↔ ∀i,d+1≤pairs (freq row) i := by
  constructor
  · intro h i; apply (eraseIff row d i).mp; intro z small; exact (detects _).mp (h z small) i
  · intro h z small; apply (detects _).mpr; intro i; exact (eraseIff row d i).mpr (h i) z small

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

def PostedKeep (t : Nat) (m : Nat) (row : Fin m → W n) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : W) (p : Nat),
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
        ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
      S = Finset.univ


lemma keep_eq (t : Nat) (row : Fin m → W n) :
    PostedKeep t m row ↔ ∀ i, 2^(t-1) ≤ pairs (freq row) i := by
  classical
  have dp : 0 < 2^(t-1) := by positivity
  have eqKeep : PostedKeep t m row ↔ Robust (2^(t-1)-1) row := by
    unfold PostedKeep Robust
    apply forall_congr'; intro z
    have he : z.card < 2^(t-1) ↔ z.card ≤ 2^(t-1)-1 := by omega
    rw [←he]
    apply imp_congr_right; intro _
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    refine iff_congr ?_ Iff.rfl
    rw [onRows]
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
  rw [eqKeep, robust]
  have e : 2^(t-1)-1+1 = 2^(t-1) := by omega
  rw [e]


def sortWeight (i : Fin n) (w : W n → ℕ) (x : W n) : ℕ :=
  if i∈x then min (w (x.erase i)) (w x) else max (w x) (w (insert i x))

lemma sort_low (w : W n → ℕ) {i : Fin n} {x : W n} (h : i∉x) :
    sortWeight i w x = max (w x) (w (insert i x)) := by simp [sortWeight,h]

lemma sort_high (w : W n → ℕ) {i : Fin n} {x : W n} (h : i∉x) :
    sortWeight i w (insert i x) = min (w x) (w (insert i x)) := by
  simp [sortWeight,Finset.erase_insert h]

lemma sum_sort (w : W n → ℕ) (i : Fin n) : ∑ x, sortWeight i w x = ∑ x, w x := by
  rw [splitSum i (sortWeight i w),splitSum i w]
  apply Finset.sum_congr rfl
  intro x hx
  rw [sort_low w ((lowMem ..).mp hx),sort_high w ((lowMem ..).mp hx)]
  omega

lemma split_lows {i j : Fin n} (h : i≠j) (f : W n → ℕ) :
    (lows j).sum f = ((lows i).filter (fun x => j∉x)).sum (fun x => f x + f (insert i x)) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ x : W n, if j∉x then f x else 0 := Finset.sum_filter ..
    _ = _ := by
      rw [splitSum i]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hj : j∈x <;> simp [h.symm,hj]

lemma pairs_sort_self (w : W n → ℕ) (i : Fin n) : pairs (sortWeight i w) i = pairs w i := by
  unfold pairs
  apply Finset.sum_congr rfl
  intro x hx
  rw [sort_low w ((lowMem ..).mp hx),sort_high w ((lowMem ..).mp hx)]
  omega

lemma sort_min_quad (a b c d : ℕ) :
    min a c + min b d ≤ min (max a b) (max c d) + min (min a b) (min c d) := by omega

lemma pairs_sort (w : W n → ℕ) (i j : Fin n) : pairs w j ≤ pairs (sortWeight i w) j := by
  classical
  by_cases h : i=j
  · subst j; rw [pairs_sort_self]
  unfold pairs
  rw [split_lows h,split_lows h]
  apply Finset.sum_le_sum
  intro x hx
  have hi := (lowMem ..).mp (Finset.mem_filter.mp hx).1
  have hij : i∉insert j x := by simp [h,hi]
  have e : insert j (insert i x) = insert i (insert j x) := Finset.insert_comm ..
  rw [e,sort_low w hi,sort_low w hij,sort_high w hi,sort_high w hij]
  exact sort_min_quad ..

def potential (w : W n → ℕ) : ℕ := ∑ x, w x * x.card

lemma potential_sort_kern (a b c : ℕ) :
    max a b*c + min a b*(c+1) ≤ a*c+b*(c+1) := by
  rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_mul,←Nat.add_mul]
  have e : max a b + min a b = a+b := by omega
  rw [e]; omega

lemma potential_sort_kern_lt (a b c : ℕ) (h : a<b) :
    max a b*c + min a b*(c+1) < a*c+b*(c+1) := by
  rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_mul,←Nat.add_mul]
  have e : max a b + min a b = a+b := by omega
  rw [e]; omega

lemma potential_sort_lt (w : W n → ℕ) {i : Fin n} {x : W n} (hi : i∉x)
    (h : w x < w (insert i x)) : potential (sortWeight i w) < potential w := by
  unfold potential
  rw [splitSum i,splitSum i]
  have kern (y) (hy : y∈lows i) (R : ℕ → ℕ → Prop)
      (hr : R (max (w y) (w (insert i y))*y.card + min (w y) (w (insert i y))*(y.card+1))
        (w y*y.card + w (insert i y)*(y.card+1))) :
      R (sortWeight i w y*y.card + sortWeight i w (insert i y)*(insert i y).card)
        (w y*y.card + w (insert i y)*(insert i y).card) := by
    have hiy := (lowMem ..).mp hy
    rwa [sort_low w hiy,sort_high w hiy,Finset.card_insert_of_notMem hiy]
  apply Finset.sum_lt_sum (fun y hy => kern y hy _ (potential_sort_kern ..))
  exact ⟨x,(lowMem ..).mpr hi,kern x ((lowMem ..).mpr hi) _ (potential_sort_kern_lt _ _ _ h)⟩

lemma down_of_local {w : W n → ℕ}
    (h : ∀ (i : Fin n) (x : W n), i∉x → w (insert i x) ≤ w x) : Antitone w := by
  intro x y hxy
  have aux (a z : W n) : w (a∪z) ≤ w a := by
    induction z using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.union_insert]
      by_cases hb : i ∈ a∪s
      · simpa [Finset.insert_eq_of_mem hb] using ih
      · exact (h i _ hb).trans ih
  simpa [Finset.union_eq_right.mpr hxy] using aux x y

noncomputable def exponent (z : ℝ) := Real.log (1+z) / Real.log 2

lemma exponent_pos {z : ℝ} (hz : 0<z) : 0 < exponent z := by
  unfold exponent
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by norm_num))

lemma exponent_lt_one {z : ℝ} (hz : 0<z) (hz' : z<1) : exponent z < 1 := by
  unfold exponent
  rw [div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by linarith) (by linarith)

lemma exponent_pow {z : ℝ} (hz : 0<z) : (2:ℝ)^exponent z = 1+z := by
  rw [Real.rpow_def_of_pos (by norm_num),exponent,mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',Real.exp_log (by linarith)]

lemma split_rpow {z a b : ℝ} (hz : 0<z) (hz' : z<1) (hb : 0≤b) (hba : b≤a) :
    (a+b)^exponent z ≤ a^exponent z + z*b^exponent z ∧
      ((a+b)^exponent z = a^exponent z + z*b^exponent z → b=0 ∨ b=a) := by
  let q := exponent z
  change (a+b)^q ≤ a^q + z*b^q ∧ ((a+b)^q = a^q + z*b^q → b=0 ∨ b=a)
  have qp : 0<q := exponent_pos hz
  have ql : q<1 := exponent_lt_one hz hz'
  have q0 : (0:ℝ)^q=0 := Real.zero_rpow qp.ne'
  have qp2 : (2:ℝ)^q=1+z := exponent_pow hz
  by_cases hb0 : b=0
  · simp [hb0,q0]
  by_cases hba' : b=a
  · have eq : (a+a)^q = a^q+z*a^q := by
      rw [← two_mul,Real.mul_rpow (by norm_num) (hb.trans hba),qp2]
      ring
    simpa [hba'] using (show (a+a)^q ≤ a^q+z*a^q from eq.le)
  have bp : 0<b := lt_of_le_of_ne hb (Ne.symm hb0)
  have ba : b<a := lt_of_le_of_ne hba hba'
  let s := a+b
  let r := (2*b)/s
  have sp : 0<s := by dsimp [s]; linarith
  have rp : 0<r := div_pos (by positivity) sp
  have rl : r<1 := (div_lt_one sp).2 (by dsimp [s]; linarith)
  have rs : r*(s/2)=b := by dsimp [r]; field_simp
  have rsa : (1-r)*s+r*(s/2)=a := by
    have h : r*s=2*b := by linarith only [rs]
    dsimp [s] at h ⊢
    nlinarith only [h,rs]
  have half : (1+z)*(s/2)^q = s^q := by
    rw [Real.div_rpow sp.le (by norm_num),qp2]
    field_simp
  have cc := (Real.strictConcaveOn_rpow qp ql).2
  have h1 := cc (Set.mem_Ici.mpr sp.le) (Set.mem_Ici.mpr (by positivity : 0 ≤ s/2))
    (by linarith : s≠s/2) (sub_pos.mpr rl) rp (by ring : (1-r)+r=1)
  have h2 := cc (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr (by positivity : 0 ≤ s/2))
    (by linarith : (0:ℝ)≠s/2) (sub_pos.mpr rl) rp (by ring : (1-r)+r=1)
  simp only [smul_eq_mul, rsa] at h1
  simp only [smul_eq_mul, q0, mul_zero, zero_add, rs] at h2
  have hcombine := add_lt_add h1 (mul_lt_mul_of_pos_left h2 hz)
  have lhs : (1-r)*s^q+r*(s/2)^q+z*(r*(s/2)^q)=s^q := by
    calc
      _ = (1-r)*s^q+r*((1+z)*(s/2)^q) := by ring
      _ = s^q := by rw [half]; ring
  rw [lhs] at hcombine
  exact ⟨hcombine.le,fun e => False.elim ((ne_of_lt hcombine) e)⟩

def massOn (s : W n) (w : W n → ℕ) : ℕ := s.powerset.sum w

noncomputable def rankPoly (s : W n) (w : W n → ℕ) (z : ℝ) : ℝ :=
  s.powerset.sum (fun u => (w u:ℝ)*z^u.card)

lemma sum_zero_weight {s : W n} {w : W n → ℕ} (hz : massOn s w=0) {u : W n} (hu : u⊆s) :
    w u=0 := by
  have h := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr hu)
  change w u ≤ massOn s w at h
  omega

lemma rankPoly_sharp (s : W n) (w : W n → ℕ) (hw : Antitone w) {z : ℝ} (hz : 0<z) (hz' : z<1) :
    (massOn s w:ℝ)^exponent z ≤ rankPoly s w z ∧
      ((massOn s w:ℝ)^exponent z = rankPoly s w z → massOn s w=0 ∨
        ∃ d⊆s, ∀ u⊆s, w u = if u⊆d then 1 else 0) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty =>
    simp only [massOn,rankPoly,Finset.powerset_empty,Finset.sum_singleton,Finset.card_empty,pow_zero,mul_one]
    let k := w ∅
    change (k:ℝ)^exponent z ≤ k ∧ ((k:ℝ)^exponent z = k → k=0 ∨ _)
    by_cases h0 : k=0
    · simp [h0, Real.zero_rpow (exponent_pos hz).ne']
    by_cases h1 : k=1
    · simp only [h1, Nat.cast_one, Real.one_rpow, le_refl, true_and, true_implies]
      refine Or.inr ⟨∅, Finset.Subset.rfl,?_⟩
      intro u hu
      obtain rfl := Finset.subset_empty.mp hu
      simpa using h1
    have hk : 1<(k:ℝ) := by exact_mod_cast (show 1<k by omega)
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hk (exponent_lt_one hz hz')
    rw [Real.rpow_one] at hlt
    exact ⟨hlt.le,fun e => False.elim (hlt.ne e)⟩
  | @insert i s hi ih =>
    let v (u : W n) := w (insert i u)
    have hv : Antitone v := fun a b e => hw (Finset.insert_subset_insert _ e)
    let a := massOn s w
    let b := massOn s v
    have hba : b≤a := Finset.sum_le_sum (fun u _ => hw (by simp))
    have mass : massOn (insert i s) w = a+b := Finset.sum_powerset_insert hi _
    have poly : rankPoly (insert i s) w z = rankPoly s w z + z*rankPoly s v z := by
      unfold rankPoly
      rw [Finset.sum_powerset_insert hi,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      have hin : i∉u := fun h => hi (Finset.mem_powerset.mp hu h)
      rw [Finset.card_insert_of_notMem hin,pow_succ]
      dsimp [v]
      ring
    have p := ih w hw
    have q := ih v hv
    have h := split_rpow hz hz' (by positivity : 0 ≤ (b:ℝ)) (by exact_mod_cast hba : (b:ℝ) ≤ (a:ℝ))
    rw [mass,Nat.cast_add,poly]
    refine ⟨h.1.trans (add_le_add p.1 (mul_le_mul_of_nonneg_left q.1 hz.le)),?_⟩
    intro eq
    have ep : (a:ℝ)^exponent z = rankPoly s w z := by
      linarith only [eq,h.1,p.1,mul_le_mul_of_nonneg_left q.1 hz.le]
    have hcases : (b:ℝ)=0 ∨ (b:ℝ)=(a:ℝ) := h.2 (by
      linarith only [eq,h.1,p.1,mul_le_mul_of_nonneg_left q.1 hz.le])
    rcases p.2 ep with ha | ⟨d,hd,ed⟩
    · exact Or.inl (by omega)
    right
    rcases hcases with hzero | hfull
    · have hb0 : b=0 := by exact_mod_cast hzero
      refine ⟨d,hd.trans (Finset.subset_insert ..),?_⟩
      intro u hu
      by_cases hu' : i∈u
      · have he : u.erase i⊆s := by
          intro j hj
          rcases Finset.mem_insert.mp (hu (Finset.mem_of_mem_erase hj)) with e|h
          · subst j; exact False.elim ((Finset.notMem_erase i u) hj)
          · exact h
        have e0 := sum_zero_weight hb0 he
        change w (insert i (u.erase i))=0 at e0
        rw [Finset.insert_erase hu'] at e0
        have hnd : ¬u⊆d := fun h => hi (hd (h hu'))
        simp [hnd,e0]
      · exact ed u (by
          intro j hj
          rcases Finset.mem_insert.mp (hu hj) with rfl|h
          · exact False.elim (hu' hj)
          · exact h)
    · have heb : b=a := by exact_mod_cast hfull
      have point {u : W n} (hu : u⊆s) : v u = w u := by
        by_contra! hne
        have hlt : v u < w u := lt_of_le_of_ne (hw (by simp)) hne
        have hsum : b<a := Finset.sum_lt_sum (fun y _ => hw (by simp))
          ⟨u,Finset.mem_powerset.mpr hu,hlt⟩
        exact hsum.ne heb
      refine ⟨insert i d,Finset.insert_subset_insert _ hd,?_⟩
      intro u hu
      let u' := u.erase i
      have hu' : u'⊆s := by
        intro j hj
        rcases Finset.mem_insert.mp (hu (Finset.mem_of_mem_erase hj)) with e|h
        · subst j; exact False.elim ((Finset.notMem_erase i u) hj)
        · exact h
      have char : u⊆insert i d ↔ u'⊆d := by
        constructor
        · intro h j hj
          rcases Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hj)) with e|h'
          · subst j; exact False.elim ((Finset.notMem_erase i u) hj)
          · exact h'
        · intro h j hj
          by_cases ej : j=i
          · simp [ej]
          exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨ej,hj⟩))
      simp only [char, ←ed u' hu']
      by_cases hui : i∈u
      · have e := point hu'
        change w (insert i (u.erase i))=w u' at e
        rwa [Finset.insert_erase hui] at e
      · simp [u',Finset.erase_eq_of_notMem hui]



open MeasureTheory intervalIntegral

noncomputable def charge (w : W n → ℕ) (i : Fin n) : ℝ :=
  ((Finset.univ.erase i : W n).powerset).sum (fun u => (w (insert i u):ℝ)/(u.card+1))

lemma lows_eq_pow (i : Fin n) : lows i = (Finset.univ.erase i).powerset := by
  ext u
  rw [lowMem,Finset.mem_powerset]
  simp [Finset.subset_iff]

lemma pairs_down {w : W n → ℕ} (hw : Antitone w) (i : Fin n) :
    pairs w i = massOn (Finset.univ.erase i) (w ∘ insert i) := by
  unfold pairs massOn
  rw [lows_eq_pow]
  apply Finset.sum_congr rfl
  intro u _
  exact min_eq_right (hw (by simp))

lemma rank_integral (s : W n) (w : W n → ℕ) :
    (∫ z : ℝ in 0..1, rankPoly s w z) = s.powerset.sum (fun u => (w u:ℝ)/(u.card+1)) := by
  unfold rankPoly
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro u _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [pow_succ,mul_div_assoc]
    exact (div_eq_mul_inv _ _).symm
  · intro u _
    exact (continuous_const.mul (continuous_id.pow _)).intervalIntegrable ..

lemma basic_integral (t : ℕ) (ht : 0<t) :
    (∫ z : ℝ in 0..1, (1+z)^(t-1)) = ((2:ℝ)^t-1)/t := by
  have e := integral_comp_add_left (f := fun z : ℝ => z^(t-1)) (a := (0:ℝ)) (b := 1) 1
  rw [e,integral_pow]
  have ht' : t-1+1=t := by omega
  rw [ht']
  norm_num [Nat.cast_sub (by omega : 1≤t)]

lemma rank_poly_floor {s : W n} {w : W n → ℕ} (hw : Antitone w) {t : ℕ}
    (h : 2^(t-1) ≤ massOn s w) {z : ℝ} (hz : 0<z) (hz' : z<1) :
    (1+z)^(t-1) ≤ rankPoly s w z := by
  have hl := (rankPoly_sharp s w hw hz hz').1
  have hp : ((2:ℝ)^(t-1))^exponent z = (1+z)^(t-1) := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),exponent_pow hz]
  rw [←hp]
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (exponent_pos hz).le).trans hl

lemma link_inequality {s : W n} {w : W n → ℕ} (hw : Antitone w) {t : ℕ} (ht : 0<t)
    (h : 2^(t-1) ≤ massOn s w) :
    let L := s.powerset.sum (fun u => (w u:ℝ)/(u.card+1))
    (2:ℝ)^t-1 ≤ t*L ∧
      ((2:ℝ)^t-1 = t*L → massOn s w=2^(t-1) ∧
        ∃ d⊆s, ∀ u⊆s, w u = if u⊆d then 1 else 0) := by
  dsimp only
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have c1 : Continuous (fun z : ℝ => (1+z)^(t-1)) := (continuous_const.add continuous_id).pow _
  have c2 : Continuous (rankPoly s w) := by
    unfold rankPoly
    exact continuous_finsetSum _ (fun u _ => continuous_const.mul (continuous_id.pow _))
  have cmp := fun z (hz : z ∈ Set.Ioo (0:ℝ) 1) => rank_poly_floor hw h hz.1 hz.2
  have le := integral_mono_on_of_le_Ioo (μ := volume) (by norm_num : (0:ℝ)≤1)
    (c1.intervalIntegrable ..) (c2.intervalIntegrable ..) cmp
  rw [basic_integral t ht,rank_integral] at le
  refine ⟨by simpa [mul_comm] using (div_le_iff₀ htR).mp le,?_⟩
  intro eq
  have midpoint : (1+(1/2:ℝ))^(t-1)=rankPoly s w (1/2) := by
    apply (cmp (1/2) (by constructor <;> norm_num)).antisymm
    contrapose! eq
    have leIoc : ∀ z ∈ Set.Ioc (0:ℝ) 1, (1+z)^(t-1) ≤ rankPoly s w z := by
      intro z hz
      rcases hz.2.lt_or_eq with k|rfl
      · exact cmp z ⟨hz.1,k⟩
      · simpa [rankPoly,massOn,←Nat.cast_sum,←Nat.cast_pow,show (1:ℝ)+1=2 by norm_num] using
          (show ((2^(t-1):ℕ):ℝ) ≤ massOn s w by exact_mod_cast h)
    have strict := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num : (0:ℝ)<1)
      c1.continuousOn c2.continuousOn leIoc ⟨1/2,by constructor <;> norm_num,eq⟩
    rw [basic_integral t ht,rank_integral] at strict
    have := (div_lt_iff₀ htR).mp strict
    exact (ne_of_lt (by simpa [mul_comm] using this))
  have hp : ((2:ℝ)^(t-1))^exponent (1/2) = (1+(1/2:ℝ))^(t-1) := by
    rw [←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),exponent_pow (by norm_num)]
  have H := rankPoly_sharp s w hw (z := 1/2) (by norm_num) (by norm_num)
  have bound : ((2:ℝ)^(t-1)) ≤ (massOn s w:ℝ) := by exact_mod_cast h
  have e0 : (massOn s w:ℝ)=(2:ℝ)^(t-1) := by
    apply bound.antisymm'
    by_contra! hlt
    have k := Real.rpow_lt_rpow (by positivity : 0≤(2:ℝ)^(t-1)) hlt
      (exponent_pos (show (0:ℝ)<1/2 by norm_num))
    rw [hp,midpoint] at k
    exact k.not_ge H.1
  have e1 : massOn s w=2^(t-1) := by exact_mod_cast e0
  refine ⟨e1,?_⟩
  have ep : (massOn s w:ℝ)^exponent (1/2)=rankPoly s w (1/2) := by rw [e0,hp,midpoint]
  rcases H.2 ep with zero|yes
  · rw [e1] at zero
    have pos : 0 < (2:ℕ)^(t-1) := by positivity
    omega
  · exact yes



lemma charge_as_sum (w : W n → ℕ) (i : Fin n) :
    charge w i = ∑ x : W n, if i∈x then (w x:ℝ)/x.card else 0 := by
  classical
  rw [←Finset.sum_filter]
  have e : (Finset.univ.erase i : W n).powerset.image (insert i) =
      (Finset.univ : Finset (W n)).filter (fun x => i∈x) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,_,rfl⟩; simp
    · intro hx
      refine ⟨x.erase i, ?_, Finset.insert_erase hx⟩
      rw [←lows_eq_pow,lowMem]; simp
  have inj : Set.InjOn (insert i) (↑((Finset.univ.erase i : W n).powerset) : Set (W n)) := by
    intro a ha b hb e
    rw [Finset.mem_coe,←lows_eq_pow,lowMem] at ha hb
    simpa [Finset.erase_insert ha,Finset.erase_insert hb] using congrArg (fun z : W n => z.erase i) e
  rw [←e,Finset.sum_image inj]
  unfold charge
  apply Finset.sum_congr rfl
  intro u hu
  have hn : i∉u := by rwa [←lows_eq_pow,lowMem] at hu
  simp [Finset.card_insert_of_notMem hn]

lemma sum_charge (w : W n → ℕ) : (∑ i, charge w i) + (w ∅:ℝ) = (∑ x, w x : ℕ) := by
  classical
  simp_rw [charge_as_sum]
  rw [Finset.sum_comm, Nat.cast_sum]
  have e (x : W n) : (∑ i : Fin n, if i∈x then (w x:ℝ)/x.card else 0) =
        if x≠∅ then (w x:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    have h : (Finset.univ : W n).filter (fun i => i∈x) = x := by ext; simp
    rw [h,Finset.sum_const,nsmul_eq_mul]
    by_cases hx : x=∅
    · simp [hx]
    · have pos : (0:ℝ)<x.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hx)
      simp [hx,pos.ne',mul_div_cancel₀]
  simp_rw [e]
  rw [←Finset.sum_filter]
  have sf : ((Finset.univ : Finset (W n)).filter (fun x => ¬x=∅)) = Finset.univ.erase ∅ := by ext; simp
  rw [sf]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ _)

lemma sharp_links (hn : 0<n) (ht : 0<t) {w : W n → ℕ} (hw : Antitone w)
    (h : ∀ i, 2^(t-1) ≤ pairs w i) (mass : t*(∑ x,w x)=t+n*(2^t-1)) :
    w ∅=1 ∧ ∀ i, pairs w i=2^(t-1) ∧ ∃ d : W n, i∈d ∧ d.card=t ∧
      ∀ x : W n, i∈x → w x=if x⊆d then 1 else 0 := by
  classical
  have htR : 0<(t:ℝ) := by exact_mod_cast ht
  have powNat : 1 ≤ (2:ℕ)^t := Nat.succ_le_of_lt (by positivity)
  have massR : (t:ℝ)*(∑ x,w x : ℕ)=t+n*((2:ℝ)^t-1) := by
    exact_mod_cast (show t*(∑ x,w x)=t+n*(2^t-1) from mass)
  let K := (2:ℝ)^t-1
  have isi (i : Fin n) := link_inequality (s := Finset.univ.erase i) (w := w ∘ insert i)
    (fun a b e => hw (Finset.insert_subset_insert _ e)) ht (by rw [←pairs_down hw]; exact h i)
  have lower (i : Fin n) : K ≤ (t:ℝ)*charge w i := (isi i).1
  have tsum : (∑ i : Fin n,(t:ℝ)*charge w i) + t*(w ∅:ℝ) = t+n*K := by
    rw [←Finset.mul_sum,←mul_add,sum_charge]
    exact massR
  have hsum : n*K ≤ ∑ i : Fin n,(t:ℝ)*charge w i := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := (Finset.univ : W n)) (fun i _ => lower i)
  have hpos : 0<w ∅ := by
    by_contra! h0
    have z : w=(fun _ => 0) := funext fun x => Nat.eq_zero_of_le_zero ((hw (Finset.empty_subset x)).trans h0)
    have hp := h ⟨0,hn⟩
    simp [z,pairs] at hp
  have hposR : 1≤(w ∅:ℝ) := by exact_mod_cast hpos
  have h0 : w ∅=1 := by
    have hprod' : (t:ℝ)*(w ∅:ℝ) ≤ t*1 := by linarith only [tsum,hsum]
    exact_mod_cast (le_antisymm (le_of_mul_le_mul_left hprod' htR) hposR)
  have eq (i : Fin n) : K = (t:ℝ)*charge w i := by
    apply (lower i).antisymm
    by_contra! hlt
    have st := Finset.sum_lt_sum (s := (Finset.univ : W n)) (fun j _ => lower j)
      ⟨i,Finset.mem_univ _,hlt⟩
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at st
    simp only [h0,Nat.cast_one,mul_one] at tsum
    linarith only [tsum,st]
  refine ⟨h0,fun i => ?_⟩
  obtain ⟨ec,d,hd,ew⟩ := (isi i).2 (eq i)
  have hi : i∉d := fun h => (Finset.mem_erase.mp (hd h)).1 rfl
  have em : massOn (Finset.univ.erase i) (w ∘ insert i) = 2^d.card := by
    unfold massOn
    have ef : ((Finset.univ.erase i : W n).powerset.filter (fun x => x⊆d)) = d.powerset := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_powerset]
      exact ⟨And.right,fun hx => ⟨hx.trans hd,hx⟩⟩
    calc
      _ = d.powerset.sum (fun _ => 1) := by
        rw [←ef,Finset.sum_filter]
        exact Finset.sum_congr rfl (fun x hx => ew x (Finset.mem_powerset.mp hx))
      _ = _ := by simp
  have ecard : d.card=t-1 := by
    exact (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) (em.symm.trans ec)
  refine ⟨(pairs_down hw i).trans ec,insert i d,by simp,by rw [Finset.card_insert_of_notMem hi,ecard]; omega,?_⟩
  intro x hx
  have es : x.erase i ⊆ (Finset.univ.erase i : W n) := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
  have e := ew (x.erase i) es
  change w (insert i (x.erase i)) = _ at e
  have equival : x ⊆ insert i d ↔ x.erase i ⊆ d := by
    constructor
    · intro h j hj
      exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hj))).resolve_left (Finset.mem_erase.mp hj).1
    · intro h j hj
      by_cases e : j=i
      · simp [e]
      exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨e,hj⟩))
  simpa only [Finset.insert_erase hx,equival] using e

noncomputable def cubeSet (u d : W n) : Finset (W n) :=
  Finset.univ.filter (fun x => ∀ i : Fin n, i∉d → (i∈x ↔ i∈u))

lemma cube_mem {u d x : W n} : x∈cubeSet u d ↔ ∀ i : Fin n, i∉d → (i∈x ↔ i∈u) := by
  simp [cubeSet]

lemma cube_self_mem (u d : W n) : u∈cubeSet u d := cube_mem.mpr (fun _ _ => Iff.rfl)

lemma cube_congr {u d v : W n} (h : v ∈ cubeSet u d) : cubeSet v d = cubeSet u d := by
  ext x
  simp only [cube_mem] at h ⊢
  exact ⟨fun p i hi => (p i hi).trans (h i hi),fun p i hi => (p i hi).trans (h i hi).symm⟩

lemma cube_empty (d : W n) : cubeSet ∅ d = d.powerset := by
  ext x
  rw [cube_mem,Finset.mem_powerset]
  constructor
  · intro h i hi
    by_contra ni
    simpa using (h i ni).mp hi
  · intro h i hi
    simp only [Finset.notMem_empty,iff_false]
    exact fun hx => hi (h hx)

lemma cube_flip {u d x : W n} {i : Fin n} (hx : x∈cubeSet u d) (hi : i∈d) :
    flip i x ∈ cubeSet u d := by
  apply cube_mem.mpr
  intro j hj
  have ne : j≠i := fun e => hj (e.symm ▸ hi)
  rw [memFlip, if_neg ne]
  exact cube_mem.mp hx j hj

lemma cube_inter_unique {u v d e x y : W n} (h : Disjoint d e)
    (hx : x∈cubeSet u d) (hx' : x∈cubeSet v e) (hy : y∈cubeSet u d) (hy' : y∈cubeSet v e) : x=y := by
  ext i
  by_cases hi : i∈d
  · have hn : i∉e := fun he => Finset.disjoint_left.mp h hi he
    exact (cube_mem.mp hx' i hn).trans (cube_mem.mp hy' i hn).symm
  · exact (cube_mem.mp hx i hi).trans (cube_mem.mp hy i hi).symm

def RowConnected (A : Finset (W n)) : Prop :=
  ∀ P : W n → Prop, (∀ x∈A, ∀ i : Fin n, flip i x ∈ A → (P x ↔ P (flip i x))) →
    ∀ x∈A, ∀ y∈A, P x → P y

def supportW (w : W n → ℕ) : Finset (W n) := Finset.univ.filter (fun x => 0<w x)

lemma support_mem {w : W n → ℕ} {x : W n} : x∈supportW w ↔ 0<w x := by simp [supportW]

def CubeSystem (t : ℕ) (w : W n → ℕ) : Prop :=
  let A := supportW w
  (∀ x, w x≤1) ∧ ∃ B : Finset (W n), ∃ root : W n → W n,
    (∀ b∈B, b.card=t) ∧
    (∀ b∈B, ∀ c∈B, b≠c → Disjoint b c) ∧
    (∀ i : Fin n, ∃ b∈B, i∈b) ∧
    (∀ x, x∈A ↔ ∃ b∈B, x∈cubeSet (root b) b) ∧
    (∀ b∈B, ∀ i∈b, ∀ x, x∈A ∧ flip i x∈A ↔ x∈cubeSet (root b) b) ∧
    RowConnected A

lemma down_connected {w : W n → ℕ} (hw : Antitone w) : RowConnected (supportW w) := by
  intro P hp x hx y hy hpx
  have k (z : W n) (hz : z∈supportW w) : P z ↔ P ∅ := by
    induction z using Finset.induction_on with
    | empty => rfl
    | @insert i a hi ih =>
      have ha : a∈supportW w := support_mem.mpr ((support_mem.mp hz).trans_le (hw (by simp)))
      have ef : flip i a=insert i a := by simp [flip,hi]
      have hh := hp a ha i (ef.symm ▸ hz)
      rw [ef] at hh
      exact hh.symm.trans (ih ha)
  exact (k y hy).mpr ((k x hx).mp hpx)

lemma sharp_down (hn : 0<n) (ht : 0<t) {w : W n → ℕ} (hw : Antitone w)
    (h : ∀ i, 2^(t-1) ≤ pairs w i) (mass : t*(∑ x,w x)=t+n*(2^t-1)) :
    CubeSystem t w ∧ ∀ i, pairs w i=2^(t-1) := by
  classical
  obtain ⟨h0,H⟩ := sharp_links hn ht hw h mass
  choose d hd hc eq using fun i => (H i).2
  let B := Finset.univ.image d
  have mem (i : Fin n) : d i∈B := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have same (i j : Fin n) (hj : j∈d i) : d j=d i := by
    have p : w (d i)=1 := by simp [eq i (d i) (hd i)]
    have le : d i ⊆ d j := by
      by_contra! no
      simpa [eq j (d i) hj,no] using p
    exact (Finset.eq_of_subset_of_card_le le (by rw [hc,hc])).symm
  have allowed (x : W n) : w x≤1 := by
    by_cases he : x=∅
    · simp [he,h0]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
      rw [eq i x hi]; split <;> decide
  have cover (x : W n) : x∈supportW w ↔ ∃ b∈B, x⊆b := by
    constructor
    · intro h
      by_cases he : x=∅
      · exact ⟨d ⟨0,hn⟩,mem _,by simp [he]⟩
      · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
        refine ⟨d i,mem _,?_⟩
        by_contra hsub
        simpa [support_mem,eq i x hi,hsub] using h
    · rintro ⟨b,hb,hsub⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
      have pd : w (d i)=1 := by simp [eq i (d i) (hd i)]
      exact support_mem.mpr ((show 0 < w (d i) by rw [pd]; decide).trans_le (hw hsub))
  refine ⟨⟨allowed,B,fun _ => ∅,?_,?_,fun i => ⟨d i,mem i,hd i⟩,?_,?_,down_connected hw⟩,fun i => (H i).1⟩
  · intro b hb; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb; exact hc i
  · intro b hb c hc' ne
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc'
    exact Finset.disjoint_left.mpr (fun k ki kj => ne ((same i k ki).symm.trans (same j k kj)))
  · intro x; simpa [cube_empty,Finset.mem_powerset] using cover x
  · intro b hb i hi x
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    rw [←same j i hi,cube_empty,Finset.mem_powerset]
    constructor
    · intro hs
      by_cases ii : i∈x
      · by_contra hn
        simpa [support_mem,eq i x ii,hn] using hs.1
      · have ef : flip i x = insert i x := by simp [flip,ii]
        have hsub : insert i x ⊆ d i := by
          by_contra hn
          simpa [ef,support_mem,eq i _ (Finset.mem_insert_self ..),hn] using hs.2
        exact (Finset.subset_insert ..).trans hsub
    · intro sub
      refine ⟨(cover x).mpr ⟨d i,mem _,sub⟩,?_⟩
      apply (cover _).mpr
      refine ⟨d i,mem _,?_⟩
      exact Finset.mem_powerset.mp (cube_empty _ ▸ cube_flip (cube_empty _ ▸ Finset.mem_powerset.mpr sub) (hd i))



lemma flip_invol (i : Fin n) (x : W n) : flip i (flip i x)=x := by
  ext j
  by_cases h : j=i <;> simp [memFlip,h]

lemma flip_ne_self (i : Fin n) (x : W n) : flip i x ≠ x := by
  intro h
  have e := memFlip (j := i) (b := i) x
  rw [if_pos rfl,h] at e
  tauto

lemma cube_card (r b : W n) : (cubeSet r b).card=2^b.card := by
  classical
  let f (x : W n) := (r\b)∪x
  have ef : b.powerset.image f = cubeSet r b := by
    ext z
    simp only [Finset.mem_image,Finset.mem_powerset,cube_mem]
    constructor
    · rintro ⟨x,hx,rfl⟩ j hj
      have no : j∉x := fun h => hj (hx h)
      simp [f,hj,no]
    · intro h
      refine ⟨z∩b,Finset.inter_subset_right,?_⟩
      ext j
      by_cases hj : j∈b
      · simp [f,hj]
      · simpa [f,hj] using (h j hj).symm
  have inj : Set.InjOn f (↑b.powerset : Set (W n)) := by
    intro x hx y hy e
    have hx' := Finset.mem_powerset.mp (Finset.mem_coe.mp hx)
    have hy' := Finset.mem_powerset.mp (Finset.mem_coe.mp hy)
    ext j
    by_cases hj : j∈b
    · simpa [f,hj] using Iff.of_eq (congrArg (fun z : W n => j∈z) e)
    · simp [show j∉x from fun h => hj (hx' h),show j∉y from fun h => hj (hy' h)]
  rw [←ef,Finset.card_image_of_injOn inj,Finset.card_powerset]

lemma restrict_cube_low {r b : W n} {i : Fin n} (hi : i∈b) :
    (cubeSet r b).filter (fun x => i∉x) = cubeSet (r.erase i) (b.erase i) := by
  ext x
  simp only [Finset.mem_filter,cube_mem]
  constructor
  · rintro ⟨h,hlo⟩ j hj
    by_cases ee : j=i
    · subst j; simp [hlo]
    have hnb : j∉b := fun hb => hj (Finset.mem_erase.mpr ⟨ee,hb⟩)
    simpa [ee] using h j hnb
  · intro h
    refine ⟨?_,by simpa using h i (Finset.notMem_erase i b)⟩
    intro j hj
    have ne : j≠i := fun e => hj (e.symm ▸ hi)
    simpa [ne] using h j (fun h' => hj (Finset.mem_of_mem_erase h'))

lemma cube_low_card {r b : W n} {i : Fin n} (hi : i∈b) :
    ((cubeSet r b).filter (fun x => i∉x)).card = 2^(b.card-1) := by
  rw [restrict_cube_low hi,cube_card,Finset.card_erase_of_mem hi]

lemma pairs_card {w : W n → ℕ} (hw : ∀ x, w x≤1) (i : Fin n) :
    pairs w i = ((lows i).filter (fun x => x∈supportW w ∧ insert i x∈supportW w)).card := by
  unfold pairs
  let T := (lows i).filter (fun x => x∈supportW w ∧ insert i x∈supportW w)
  have e : T.card = T.sum (fun _ => (1:ℕ)) := by simp
  rw [e]
  unfold T
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  simp only [support_mem]
  have h := hw x
  have h' := hw (insert i x)
  split <;> omega

lemma cube_pairs_ge {r b : W n} {w : W n → ℕ} (hw : ∀ x, w x≤1) {i : Fin n} (hi : i∈b)
    (h : cubeSet r b ⊆ supportW w) : 2^(b.card-1) ≤ pairs w i := by
  rw [pairs_card hw,←cube_low_card (r := r) hi]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx,hxi⟩ := Finset.mem_filter.mp hx
  have hh := h (cube_flip hx hi)
  rw [flip,if_neg hxi] at hh
  exact Finset.mem_filter.mpr ⟨(lowMem ..).mpr hxi,h hx,hh⟩

lemma cube_edges_exact {r b : W n} {w : W n → ℕ} (hw : ∀ x, w x≤1) {i : Fin n} (hi : i∈b)
    (h : cubeSet r b ⊆ supportW w) (hc : pairs w i ≤ 2^(b.card-1)) (x : W n) :
    (x∈supportW w ∧ flip i x∈supportW w) ↔ x∈cubeSet r b := by
  have incl : (cubeSet r b).filter (fun x => i∉x) ⊆
      (lows i).filter (fun x => x∈supportW w ∧ insert i x∈supportW w) := by
    intro y hy
    obtain ⟨hy,hyi⟩ := Finset.mem_filter.mp hy
    have hh := h (cube_flip hy hi)
    rw [flip,if_neg hyi] at hh
    exact Finset.mem_filter.mpr ⟨(lowMem ..).mpr hyi,h hy,hh⟩
  have eq := Finset.eq_of_subset_of_card_le incl (by rw [cube_low_card hi,←pairs_card hw]; exact hc)
  have low {y : W n} (hyi : i∉y) :
      (y∈supportW w ∧ flip i y∈supportW w) ↔ y∈cubeSet r b := by
    have ee : y ∈ (cubeSet r b).filter (fun x => i∉x) ↔
        y ∈ (lows i).filter (fun x => x∈supportW w ∧ insert i x∈supportW w) := by rw [eq]
    simpa [flip,hyi,lowMem] using ee.symm
  by_cases he : i∈x
  · have hh : i∉flip i x := by simp [memFlip,he]
    constructor
    · intro hx
      have hc' := (low hh).mp ⟨hx.2,by simpa only [flip_invol] using hx.1⟩
      simpa only [flip_invol] using cube_flip hc' hi
    · intro hx; exact ⟨h hx,h (cube_flip hx hi)⟩
  · exact low he

lemma erase_eq_or_flip {a : Fin n} {x y : W n} (h : x.erase a=y.erase a) : y=x ∨ y=flip a x := by
  have bit (j : Fin n) (hj : j≠a) : j∈y ↔ j∈x := by
    have e := Iff.of_eq (congrArg (fun z : W n => j∈z) h.symm)
    simpa [hj] using e
  by_cases H : a∈y ↔ a∈x
  · left; ext j; by_cases hj : j=a
    · simpa [hj] using H
    · exact bit j hj
  · right; ext j
    by_cases hj : j=a
    · subst j; rw [memFlip,if_pos rfl]; tauto
    · simpa [memFlip,hj] using bit j hj

lemma erase_flip_comm {a j : Fin n} (h : a≠j) (x : W n) :
    (flip j x).erase a = flip j (x.erase a) := by
  ext b
  by_cases ha : b=a <;> by_cases hj : b=j <;> simp_all [memFlip]

lemma sort_doubled {a : Fin n} {w : W n → ℕ} {x : W n} (hi : a∉x) :
    insert a x∈supportW (sortWeight a w) ↔ x∈supportW w ∧ insert a x∈supportW w := by
  simp [support_mem,sort_high w hi]

lemma sort_low_live {a : Fin n} {w : W n → ℕ} {x : W n} (hi : a∉x) :
    x∈supportW (sortWeight a w) ↔ x∈supportW w ∨ insert a x∈supportW w := by
  simp [support_mem,sort_low w hi]

lemma sort_erase_live {a : Fin n} {w : W n → ℕ} {x : W n} (h : x∈supportW w) :
    x.erase a∈supportW (sortWeight a w) := by
  apply (sort_low_live (Finset.notMem_erase a x)).mpr
  by_cases hi : a∈x
  · exact Or.inr (by rwa [Finset.insert_erase hi])
  · exact Or.inl (by rwa [Finset.erase_eq_of_notMem hi])

lemma sort_live_erase {a : Fin n} {w : W n → ℕ} {x : W n} (h : x∈supportW (sortWeight a w)) :
    x.erase a∈supportW (sortWeight a w) := by
  by_cases hi : a∈x
  · rw [←Finset.insert_erase hi] at h
    exact (sort_low_live (Finset.notMem_erase a x)).mpr (Or.inl ((sort_doubled (Finset.notMem_erase a x)).mp h).1)
  · rwa [Finset.erase_eq_of_notMem hi]

lemma sort_quad_eq {a j : Fin n} (h : a≠j) {w : W n → ℕ}
    (he : pairs w j=pairs (sortWeight a w) j) {x : W n} (ha : a∉x) (hj : j∉x) :
    let f := fun (v : W n → ℕ) (y : W n) => min (v y) (v (insert j y))
    f w x + f w (insert a x) = f (sortWeight a w) x + f (sortWeight a w) (insert a x) := by
  let S := (lows a).filter (fun x => j∉x)
  let F (v : W n → ℕ) (x : W n) := min (v x) (v (insert j x)) + min (v (insert a x)) (v (insert j (insert a x)))
  have le (y) (hy : y∈S) : F w y ≤ F (sortWeight a w) y := by
    have hi := (lowMem ..).mp (Finset.mem_filter.mp hy).1
    have hij : a∉insert j y := by simp [h,hi]
    unfold F
    rw [Finset.insert_comm j a y,sort_low w hi,sort_low w hij,sort_high w hi,sort_high w hij]
    exact sort_min_quad ..
  change F w x = F (sortWeight a w) x
  have hx : x∈S := Finset.mem_filter.mpr ⟨(lowMem ..).mpr ha,hj⟩
  apply (le x hx).antisymm
  by_contra! hl
  have hsum := Finset.sum_lt_sum le ⟨x,hx,hl⟩
  unfold pairs at he
  rw [split_lows h,split_lows h] at he
  exact hsum.ne he

lemma sort_quad_transport {a j : Fin n} (h : a≠j) {w : W n → ℕ}
    (he : pairs w j=pairs (sortWeight a w) j) {x : W n} (ha : a∉x) (hj : j∉x)
    (hx : x∈supportW (sortWeight a w)) (hy : insert j x∈supportW (sortWeight a w)) :
    (x∈supportW w ∧ insert j x∈supportW w) ∨
      (insert a x∈supportW w ∧ insert a (insert j x)∈supportW w) := by
  have eq := sort_quad_eq h he ha hj
  simp only [support_mem] at hx hy ⊢
  dsimp only at eq
  rw [Finset.insert_comm j a x] at eq
  omega

lemma sort_transport {a j : Fin n} (h : a≠j) {w : W n → ℕ}
    (he : pairs w j=pairs (sortWeight a w) j) {x : W n}
    (hx : x∈supportW (sortWeight a w)) (hy : flip j x∈supportW (sortWeight a w)) :
    ∃ y, y∈supportW w ∧ flip j y∈supportW w ∧ y.erase a=x.erase a ∧
      (flip j y).erase a=(flip j x).erase a := by
  let z := x.erase a
  have hz : z∈supportW (sortWeight a w) := sort_live_erase hx
  have hzz : flip j z∈supportW (sortWeight a w) := by
    rw [←erase_flip_comm h]; exact sort_live_erase hy
  have aux (u : W n) (ha : a∉u) (hj : j∉u)
      (h1 : u∈supportW (sortWeight a w)) (h2 : insert j u∈supportW (sortWeight a w)) :
      ∃ y, y∈supportW w ∧ flip j y∈supportW w ∧ y.erase a=u ∧ (flip j y).erase a=insert j u := by
    rcases sort_quad_transport h he ha hj h1 h2 with p|p
    · refine ⟨u,p.1,?_,Finset.erase_eq_of_notMem ha,?_⟩
      · simpa [flip,hj] using p.2
      · simp [flip,hj,Finset.erase_eq_of_notMem (show a∉insert j u by simp [h,ha])]
    · refine ⟨insert a u,p.1,?_,Finset.erase_insert ha,?_⟩
      · have ef : flip j (insert a u) = insert a (insert j u) := by rw [flipIns h,flip,if_neg hj]
        simpa only [ef] using p.2
      · rw [erase_flip_comm h,Finset.erase_insert ha,flip,if_neg hj]
  by_cases hp : j∈z
  · have eh : flip j z=z.erase j := by simp [flip,hp]
    have hae : a∉flip j z := by simp [memFlip,h,Ne.symm h,z]
    have hje : j∉flip j z := by simp [memFlip,hp]
    have ehi : insert j (flip j z)=z := by rw [eh,Finset.insert_erase hp]
    obtain ⟨y,hy,hy',e1,e2⟩ := aux (flip j z) hae hje hzz (ehi.symm ▸ hz)
    refine ⟨flip j y,hy',by simpa only [flip_invol] using hy, e2.trans ehi,?_⟩
    rw [flip_invol,erase_flip_comm h]
    exact e1
  · have e : flip j z=insert j z := by simp [flip,hp]
    obtain ⟨y,hy,hy',e1,e2⟩ := aux z (Finset.notMem_erase a x) hp hz (e ▸ hzz)
    refine ⟨y,hy,hy',e1,?_⟩
    exact e2.trans (e.symm.trans (erase_flip_comm h x).symm)

lemma cube_connected (u d : W n) : RowConnected (cubeSet u d) := by
  classical
  intro P hstep x hx y hy hPx
  have walk : ∀ (s : W n), s ⊆ d → ∀ (a : W n), a ∈ cubeSet u d →
      (∀ i : Fin n, i ∉ s → (i ∈ a ↔ i ∈ y)) → P a → P y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ a _ agree hPa
      have eq : a = y := Finset.ext fun i => agree i (by simp)
      exact eq ▸ hPa
    | @insert i s _hi ih =>
      intro hs a ha agree hPa
      have hid : i ∈ d := hs (Finset.mem_insert_self _ _)
      have hsd : s ⊆ d := by
        intro j hj
        exact hs (Finset.mem_insert_of_mem hj)
      have other (j : Fin n) (hjs : j ∉ s) (hji : j ≠ i) : j ∈ a ↔ j ∈ y :=
        agree j (fun h => (Finset.mem_insert.mp h).elim hji hjs)
      by_cases same : i ∈ a ↔ i ∈ y
      · refine ih hsd a ha ?_ hPa
        intro j hj
        by_cases e : j = i
        · subst j
          exact same
        · exact other j hj e
      · have hf : flip i a ∈ cubeSet u d := by
          apply cube_mem.mpr
          intro j hj
          have e : j ≠ i := fun h => hj (h.symm ▸ hid)
          rw [memFlip, if_neg e]
          exact (cube_mem.mp ha) j hj
        refine ih hsd (flip i a) hf ?_ ((hstep a ha i hf).mp hPa)
        intro j hj
        by_cases e : j = i
        · subst j
          rw [memFlip, if_pos rfl]
          tauto
        · rw [memFlip, if_neg e]
          exact other j hj e
  refine walk (d.filter fun i => ¬ (i ∈ x ↔ i ∈ y)) ?_ x hx ?_ hPx
  · intro i hi
    exact (Finset.mem_filter.mp hi).1
  · intro i hi
    by_cases hid : i ∈ d
    · by_contra h
      exact hi (Finset.mem_filter.mpr ⟨hid, h⟩)
    · exact ((cube_mem.mp hx) i hid).trans ((cube_mem.mp hy) i hid).symm

lemma punctured_cube_connected (u d z : W n) : RowConnected ((cubeSet u d).erase z) := by
  classical
  intro P hstep x hx y hy hPx
  by_cases hz : z ∈ cubeSet u d
  · let c : W n := (z \ d) ∪ (d \ z)
    have c_axis (i : Fin n) (hi : i ∈ d) : i ∈ c ↔ i ∉ z := by
      simp [c, Finset.mem_union, Finset.mem_sdiff, hi]
    have c_fixed (i : Fin n) (hi : i ∉ d) : i ∈ c ↔ i ∈ u := by
      have cz : i ∈ c ↔ i ∈ z := by simp [c, Finset.mem_union, Finset.mem_sdiff, hi]
      exact cz.trans ((cube_mem.mp hz) i hi)
    have toCorner (a : W n) (ha : a ∈ (cubeSet u d).erase z) : P a ↔ P c := by
      obtain ⟨hne, ha_cube⟩ := Finset.mem_erase.mp ha
      have sep : ∃ i : Fin n, ¬ (i ∈ a ↔ i ∈ z) := by
        by_contra h
        apply hne
        apply Finset.ext
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨i, hi⟩ := sep
      have hid : i ∈ d := by
        by_contra ho
        exact hi (((cube_mem.mp ha_cube) i ho).trans ((cube_mem.mp hz) i ho).symm)
      have sub : ∀ b ∈ cubeSet a (d.erase i), b ∈ (cubeSet u d).erase z := by
        intro b hb
        apply Finset.mem_erase.mpr
        refine ⟨?_, cube_mem.mpr ?_⟩
        · intro e
          have fixed := (cube_mem.mp hb) i (by simp)
          subst b
          exact hi fixed.symm
        · intro j hj
          have hjs : j ∉ d.erase i := by simp [Finset.mem_erase, hj]
          exact ((cube_mem.mp hb) j hjs).trans ((cube_mem.mp ha_cube) j hj)
      have haa : a ∈ cubeSet a (d.erase i) := cube_mem.mpr (fun _ _ => Iff.rfl)
      have hcc : c ∈ cubeSet a (d.erase i) := by
        apply cube_mem.mpr
        intro j hj
        by_cases hji : j = i
        · subst j
          exact (c_axis i hid).trans (by tauto)
        · have ho : j ∉ d := fun hjd => hj (Finset.mem_erase.mpr ⟨hji, hjd⟩)
          exact (c_fixed j ho).trans ((cube_mem.mp ha_cube) j ho).symm
      have spread : ∀ b ∈ cubeSet a (d.erase i), ∀ e ∈ cubeSet a (d.erase i), P b → P e :=
        cube_connected a (d.erase i) P (fun b hb j hj => hstep b (sub b hb) j (sub _ hj))
      exact ⟨spread a haa c hcc, spread c hcc a haa⟩
    exact (toCorner y hy).mpr ((toCorner x hx).mp hPx)
  · have sub : ∀ a ∈ cubeSet u d, a ∈ (cubeSet u d).erase z := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun e => hz (e ▸ ha), ha⟩
    exact cube_connected u d P (fun a ha i hi => hstep a (sub a ha) i (sub _ hi))
      x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hPx


lemma ordered_cubes {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (A B : Finset (W n)) (root : W n → W n)
    (hcard : ∀ b ∈ B, b.card = t)
    (hdisj : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → Disjoint b c)
    (hcover : ∀ i : Fin n, ∃ b ∈ B, i ∈ b)
    (hA : ∀ x, x ∈ A ↔ ∃ b ∈ B, x ∈ cubeSet (root b) b)
    (hedge : ∀ b ∈ B, ∀ i ∈ b, ∀ x,
      x ∈ A ∧ flip i x ∈ A ↔ x ∈ cubeSet (root b) b)
    (hconn : RowConnected A) :
    ∃ (start : W n) (dirs roots : Fin (n / t) → W n),
      (∀ j, (dirs j).card = t) ∧
      (∀ j h, j ≠ h → Disjoint (dirs j) (dirs h)) ∧
      (∀ i : Fin n, ∃ j, i ∈ dirs j) ∧
      (∀ j, roots j = start ∨ ∃ h, h < j ∧ roots j ∈ cubeSet (roots h) (dirs h)) ∧
      (∀ x, x ∈ A ↔ x = start ∨ ∃ j, x ∈ cubeSet (roots j) (dirs j)) := by
  classical
  have hall : B.biUnion id = (Finset.univ : Finset (Fin n)) := by
    ext i
    constructor
    · intro _
      exact Finset.mem_univ i
    · intro _
      obtain ⟨b, hb, hi⟩ := hcover i
      exact Finset.mem_biUnion.mpr ⟨b, hb, hi⟩
  have hpair : (B : Set (W n)).PairwiseDisjoint id := by
    intro b hb c hc hbc
    exact hdisj b hb c hc hbc
  have hlength : n = B.card * t := calc
    n = (B.biUnion id).card := by simp [hall]
    _ = Finset.sum B (fun b => b.card) := Finset.card_biUnion hpair
    _ = B.card * t := Finset.sum_const_nat hcard
  have hcount : n / t = B.card :=
    (congrArg (· / t) hlength).trans (Nat.mul_div_cancel _ ht)
  obtain ⟨b₀, hb₀, _⟩ := hcover ⟨0, hn⟩
  let start := root b₀
  have hstart : start ∈ A := (hA _).2 ⟨b₀, hb₀, cube_self_mem _ _⟩
  have used_subset (k : ℕ) (dirs : Fin k → W n) (hd : ∀ j, dirs j ∈ B) :
      Finset.univ.image dirs ⊆ B := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact hd j
  have used_card (k : ℕ) (dirs : Fin k → W n) (hd : Function.Injective dirs) :
      (Finset.univ.image dirs).card = k := by
    rw [Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin]
  have build : ∀ k : ℕ, k ≤ B.card →
      ∃ (dirs roots : Fin k → W n),
        (∀ j, dirs j ∈ B) ∧ Function.Injective dirs ∧
        (∀ j, cubeSet (roots j) (dirs j) = cubeSet (root (dirs j)) (dirs j)) ∧
        (∀ j, roots j = start ∨ ∃ h, h < j ∧ roots j ∈ cubeSet (roots h) (dirs h)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
    | succ k ih =>
      intro hk
      obtain ⟨dirs, roots, hd, hinj, hshape, horder⟩ := ih (by omega)
      let used := Finset.univ.image dirs
      have hused : used.card = k := used_card k dirs hinj
      have hmissing : ∃ b ∈ B, b ∉ used := by
        by_contra hnobody
        have hsub : B ⊆ used := by
          intro b hb
          by_contra hbu
          exact hnobody ⟨b, hb, hbu⟩
        have hle := Finset.card_le_card hsub
        omega
      let U (x : W n) : Prop := x = start ∨ ∃ j, x ∈ cubeSet (roots j) (dirs j)
      have hattach : ∃ b ∈ B, b ∉ used ∧ ∃ x, U x ∧ x ∈ cubeSet (root b) b := by
        by_contra hnone
        have hclosed : ∀ x ∈ A, ∀ i : Fin n, flip i x ∈ A → (U x ↔ U (flip i x)) := by
          intro x hx i hfx
          obtain ⟨c, hc, hi⟩ := hcover i
          have hxc := (hedge c hc i hi x).mp ⟨hx, hfx⟩
          have hfxc := cube_flip hxc hi
          by_cases hcu : c ∈ used
          · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hcu
            have add (y : W n) (hy : y ∈ cubeSet (root c) c) : U y := by
              refine Or.inr ⟨j, ?_⟩
              rw [hshape j, hj]
              exact hy
            exact ⟨fun _ => add _ hfxc, fun _ => add _ hxc⟩
          · exact ⟨fun hu => (hnone ⟨c, hc, hcu, x, hu, hxc⟩).elim,
              fun hu => (hnone ⟨c, hc, hcu, flip i x, hu, hfxc⟩).elim⟩
        obtain ⟨c, hc, hcu⟩ := hmissing
        have hself := cube_self_mem (root c) c
        have hcA : root c ∈ A := (hA _).2 ⟨c, hc, hself⟩
        have hu : U (root c) := hconn U hclosed start hstart (root c) hcA (Or.inl rfl)
        exact hnone ⟨c, hc, hcu, root c, hu, hself⟩
      obtain ⟨b, hb, hbu, r, hrU, hr⟩ := hattach
      have hbNew (j : Fin k) : dirs j ≠ b := by
        intro e
        exact hbu (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e⟩)
      let d' : Fin (k + 1) → W n := Fin.lastCases b dirs
      let r' : Fin (k + 1) → W n := Fin.lastCases r roots
      refine ⟨d', r', ?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa [d'] using hb
        · simpa [d'] using hd j
      · intro j h
        refine Fin.lastCases ?_ (fun j => ?_) j
        · refine Fin.lastCases ?_ (fun h => ?_) h
          · intro _
            rfl
          · intro e
            exact (hbNew h (by simpa [d'] using e.symm)).elim
        · refine Fin.lastCases ?_ (fun h => ?_) h
          · intro e
            exact (hbNew j (by simpa [d'] using e)).elim
          · intro e
            exact congrArg Fin.castSucc (hinj (by simpa [d'] using e))
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa [d', r'] using cube_congr hr
        · simpa [d', r'] using hshape j
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rcases hrU with e | ⟨h, hh⟩
          · exact Or.inl (by simpa [r'] using e)
          · refine Or.inr ⟨h.castSucc, h.castSucc_lt_last, ?_⟩
            simpa [d', r'] using hh
        · rcases horder j with e | ⟨h, hj, hh⟩
          · exact Or.inl (by simpa [r'] using e)
          · refine Or.inr ⟨h.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, ?_⟩
            simpa [d', r'] using hh
  obtain ⟨dirs, roots, hd, hinj, hshape, horder⟩ := build B.card (Nat.le_refl _)
  have hused : Finset.univ.image dirs = B :=
    Finset.eq_of_subset_of_card_le (used_subset _ dirs hd) (by rw [used_card _ dirs hinj])
  have hindex (c : W n) (hc : c ∈ B) : ∃ j, dirs j = c := by
    have hc' : c ∈ Finset.univ.image dirs := by rwa [hused]
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc'
    exact ⟨j, hj⟩
  rw [hcount]
  refine ⟨start, dirs, roots, (fun j => hcard _ (hd j)), ?_, ?_, horder, ?_⟩
  · intro j h hjh
    exact hdisj _ (hd j) _ (hd h) (fun e => hjh (hinj e))
  · intro i
    obtain ⟨c, hc, hi⟩ := hcover i
    obtain ⟨j, hj⟩ := hindex c hc
    exact ⟨j, hj.symm ▸ hi⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := (hA x).mp hx
      obtain ⟨j, hj⟩ := hindex c hc
      refine Or.inr ⟨j, ?_⟩
      rw [hshape j, hj]
      exact hxc
    · rintro (rfl | ⟨j, hj⟩)
      · exact hstart
      · exact (hA x).2 ⟨dirs j, hd j, hshape j ▸ hj⟩



lemma erase_flip_self (a : Fin n) (x : W n) : (flip a x).erase a = x.erase a := by
  ext i
  by_cases h : i=a <;> simp [memFlip,h]

lemma cube_erase_axis {a : Fin n} {u d x : W n} (ha : a∈d) :
    x.erase a∈cubeSet u d ↔ x∈cubeSet u d := by
  simp only [cube_mem]
  constructor <;> intro H j hj
  · have e : j≠a := fun e => hj (e.symm ▸ ha)
    simpa [e] using H j hj
  · have e : j≠a := fun e => hj (e.symm ▸ ha)
    simpa [e] using H j hj

lemma cube_insert_root {a : Fin n} {u d x : W n} (ha : a∉d) (hu : a∉u) :
    x∈cubeSet (insert a u) d ↔ a∈x ∧ x.erase a∈cubeSet u d := by
  simp only [cube_mem]
  constructor
  · intro H
    refine ⟨(H a ha).2 (by simp),?_⟩
    intro i hi
    by_cases he : i=a
    · subst i; simp [hu]
    · simpa [he] using H i hi
  · rintro ⟨ax,H⟩ i hi
    by_cases he : i=a
    · simp [he,ax]
    · simpa [he] using H i hi

lemma connected_unSort {w : W n → ℕ} (a : Fin n)
    (he : ∀ j, pairs w j=pairs (sortWeight a w) j)
    (hc : RowConnected (supportW (sortWeight a w))) : RowConnected (supportW w) := by
  intro P hP x hx y hy px
  have same {u v : W n} (hu : u∈supportW w) (hv : v∈supportW w) (e : u.erase a=v.erase a) :
      P u ↔ P v := by
    rcases erase_eq_or_flip e with rfl|rfl
    · exact Iff.rfl
    · exact hP u hu a hv
  let Q (z : W n) : Prop := ∃ u∈supportW w, u.erase a=z.erase a ∧ P u
  have H (z : W n) (hz : z∈supportW (sortWeight a w)) (j : Fin n)
      (hz' : flip j z∈supportW (sortWeight a w)) : Q z ↔ Q (flip j z) := by
    by_cases hj : a=j
    · subst j; simp [Q,erase_flip_self]
    obtain ⟨u,hu,hv,e1,e2⟩ := sort_transport hj (he j) hz hz'
    constructor
    · rintro ⟨v,hv',e,Pv⟩
      have Pu := (same hv' hu (e.trans e1.symm)).mp Pv
      exact ⟨flip j u,hv,e2,(hP u hu j hv).mp Pu⟩
    · rintro ⟨v,hv',e,Pv⟩
      have Pu := (same hv' hv (e.trans e2.symm)).mp Pv
      exact ⟨u,hu,e1,(hP u hu j hv).mpr Pu⟩
  have Y := hc Q H (x.erase a) (sort_erase_live hx) (y.erase a) (sort_erase_live hy)
    ⟨x,hx,by simp,px⟩
  obtain ⟨u,hu,eq,pu⟩ := Y
  exact (same hu hy (by simpa using eq)).mp pu

lemma cubeSystem_unSort {w : W n → ℕ} (a : Fin n) (ht : 0<t)
    (he : ∀ j, pairs w j=2^(t-1)) (he' : ∀ j, pairs (sortWeight a w) j=2^(t-1))
    (hc : CubeSystem t (sortWeight a w)) : CubeSystem t w := by
  classical
  let A := supportW w
  let A' := supportW (sortWeight a w)
  rcases hc with ⟨one,B,root,card,dis,cover,hA,edge,conn⟩
  let Q (b : W n) := cubeSet (root b) b
  obtain ⟨ba,hba,ha⟩ := cover a
  have heq (j : Fin n) := (he j).trans (he' j).symm
  have one' (x : W n) : w x≤1 := by
    by_cases hx : a∈x
    · have e := one (x.erase a)
      rw [sort_low w (Finset.notMem_erase a x), Finset.insert_erase hx] at e
      exact (le_max_right ..).trans e
    · have e := one x
      rw [sort_low w hx] at e
      exact (le_max_left ..).trans e
  have doubled {x : W n} (hx : a∉x) : x∈Q ba ↔ x∈A ∧ insert a x∈A := by
    have e := edge ba hba a ha x
    rw [flip,if_neg hx] at e
    rw [←e]
    constructor
    · exact fun h => (sort_doubled hx).mp h.2
    · intro h
      exact ⟨(sort_low_live hx).mpr (Or.inl h.1),(sort_doubled hx).mpr h⟩
  have wholeA : Q ba ⊆ A := by
    intro x hx
    have e := (doubled (Finset.notMem_erase a x)).mp ((cube_erase_axis ha).mpr hx)
    by_cases hit : a∈x
    · simpa [Finset.insert_erase hit] using e.2
    · simpa [Finset.erase_eq_of_notMem hit] using e.1
  have low {b : W n} (hb : b∈B) (hne : b≠ba) {x : W n} (hx : x∈Q b) : a∉x := by
    have disj := dis b hb ba hba hne
    have hab : a∉b := fun hit => Finset.disjoint_left.mp disj hit ha
    intro hit
    have allIn (y : W n) (hy : y∈Q b) : y∈Q ba := by
      have hiy : a∈y := (cube_mem.mp hy a hab).mpr ((cube_mem.mp hx a hab).mp hit)
      have hy' := (hA y).mpr ⟨b,hb,hy⟩
      have hhigh : insert a (y.erase a)∈A' := by rwa [Finset.insert_erase hiy]
      exact (cube_erase_axis ha).mp ((doubled (Finset.notMem_erase a y)).mpr ((sort_doubled (Finset.notMem_erase a y)).mp hhigh))
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rwa [card b hb])
    have hh := cube_flip hx hj
    exact flip_ne_self j x (cube_inter_unique disj hh (allIn _ hh) hx (allIn _ hx))
  have singleton_side {x y : W n} (hx : a∉x) (hbad : x∉Q ba) (hy : y∈A) (he : y.erase a=x) :
      x∈A ↔ a∉y := by
    constructor
    · intro z hiy
      apply hbad
      have ey : insert a x=y := by rw [←he,Finset.insert_erase hiy]
      exact (doubled hx).mpr ⟨z,ey.symm ▸ hy⟩
    · intro hiy
      rw [Finset.erase_eq_of_notMem hiy] at he
      simpa [←he] using hy
  have return_side (b : W n) : ∃ s : Bool, b∈B → b≠ba → ∀ x∈Q b,
      if s then insert a x∈A else x∈A := by
    by_cases hb : b∈B
    · by_cases hne : b=ba
      · exact ⟨false,fun _ h => False.elim (h hne)⟩
      have disj := dis b hb ba hba hne
      let R := (Q b).filter (fun x => x∉Q ba)
      have rconn : RowConnected R := by
        by_cases hI : ∃ x∈Q b, x∈Q ba
        · obtain ⟨z,hz,hz'⟩ := hI
          have re : R=(Q b).erase z := by
            ext x; simp only [R,Finset.mem_filter,Finset.mem_erase]
            exact ⟨fun ⟨hx,hx'⟩ => ⟨fun e => hx' (e.symm ▸ hz'),hx⟩,
              fun ⟨hn,hx⟩ => ⟨hx,fun hx' => hn (cube_inter_unique disj hx hx' hz hz')⟩⟩
          rw [re]; exact punctured_cube_connected (root b) b z
        · have re : R=Q b := Finset.filter_eq_self.mpr (fun x hx hx' => hI ⟨x,hx,hx'⟩)
          rw [re]; exact cube_connected (root b) b
      have prop (x : W n) (hx : x∈R) (i : Fin n) (hy : flip i x∈R) : x∈A ↔ flip i x∈A := by
        have xx := Finset.mem_filter.mp hx
        have yy := Finset.mem_filter.mp hy
        have lx := low hb hne xx.1
        have ly := low hb hne yy.1
        have ne : a≠i := by
          intro e; subst i; exact ly (by simp [memFlip,lx])
        obtain ⟨u,hu,hu',eu,ev⟩ := sort_transport ne (heq i) ((hA _).mpr ⟨b,hb,xx.1⟩) ((hA _).mpr ⟨b,hb,yy.1⟩)
        rw [Finset.erase_eq_of_notMem lx] at eu
        rw [Finset.erase_eq_of_notMem ly] at ev
        rw [singleton_side lx xx.2 hu eu,singleton_side ly yy.2 hu' ev,memFlip,if_neg ne]
      by_cases h0 : ∃ x∈R, x∈A
      · obtain ⟨x,hx,ax⟩ := h0
        refine ⟨false,fun _ _ y hy => ?_⟩
        change y∈A
        by_cases hy' : y∈Q ba
        · exact wholeA hy'
        · exact rconn (fun z => z∈A) prop x hx y (Finset.mem_filter.mpr ⟨hy,hy'⟩) ax
      · refine ⟨true,fun _ _ x hx => ?_⟩
        change insert a x∈A
        have lx := low hb hne hx
        by_cases hx' : x∈Q ba
        · exact ((doubled lx).mp hx').2
        · have live := (sort_low_live lx).mp ((hA x).mpr ⟨b,hb,hx⟩)
          exact live.resolve_left (fun h => h0 ⟨x,Finset.mem_filter.mpr ⟨hx,hx'⟩,h⟩)
    · exact ⟨false,fun h => False.elim (hb h)⟩
  choose side hside using return_side
  let root' (b : W n) := if b=ba then root b else if side b then insert a (root b) else root b
  have high_spec {b : W n} (hb : b∈B) (hne : b≠ba) (hs : side b = true) (x : W n) :
      x∈cubeSet (root' b) b ↔ a∈x ∧ x.erase a∈Q b := by
    have ab : a∉b := fun hit => Finset.disjoint_left.mp (dis b hb ba hba hne) hit ha
    have ar := low hb hne (cube_self_mem (root b) b)
    simpa [root',hne,hs,Q] using (cube_insert_root (x := x) ab ar)
  have low_spec {b : W n} (hne : b≠ba) (hs : side b = false) : cubeSet (root' b) b = Q b := by
    simp [root',hne,hs,Q]
  have inside (b : W n) (hb : b∈B) : cubeSet (root' b) b ⊆ A := by
    intro x hx
    by_cases hne : b=ba
    · apply wholeA; simpa [root',Q,hne] using hx
    cases hs : side b
    · rw [low_spec hne hs] at hx
      simpa [hs] using hside b hb hne x hx
    · obtain ⟨hit,hx'⟩ := (high_spec hb hne hs x).mp hx
      simpa [hs,Finset.insert_erase hit] using hside b hb hne (x.erase a) hx'
  have cover' (x : W n) : x∈A ↔ ∃ b∈B, x∈cubeSet (root' b) b := by
    refine ⟨?_,fun ⟨b,hb,hx⟩ => inside b hb hx⟩
    intro hx
    let z := x.erase a
    by_cases hz : z∈Q ba
    · exact ⟨ba,hba,by simpa [root',Q] using (cube_erase_axis ha).mp hz⟩
    obtain ⟨b,hb,hzb⟩ := (hA z).mp (sort_erase_live hx)
    have hne : b≠ba := by rintro rfl; exact hz hzb
    have lz : a∉z := Finset.notMem_erase a x
    refine ⟨b,hb,?_⟩
    have choice := hside b hb hne z hzb
    have bit := singleton_side lz hz hx rfl
    cases hs : side b
    · rw [low_spec hne hs]
      have hit : a∉x := bit.mp (by simpa [hs] using choice)
      simpa [z,Finset.erase_eq_of_notMem hit] using hzb
    · apply (high_spec hb hne hs x).mpr
      refine ⟨?_,hzb⟩
      by_contra hit
      have hzz := bit.mpr hit
      exact hz ((doubled lz).mpr ⟨hzz,by simpa [hs] using choice⟩)
  refine ⟨one',B,root',card,dis,cover,cover',?_,connected_unSort a heq conn⟩
  intro b hb i hi x
  apply cube_edges_exact one' hi (inside b hb)
  rw [card b hb,he]

lemma sharp_weight (hn : 0<n) (ht : 0<t) {w : W n → ℕ}
    (h : ∀ i, 2^(t-1) ≤ pairs w i) (mass : t*(∑ x,w x)=t+n*(2^t-1)) :
    CubeSystem t w ∧ ∀ i, pairs w i=2^(t-1) := by
  suffices aux : ∀ p : ℕ, ∀ w : W n → ℕ, potential w=p →
      (∀ i, 2^(t-1) ≤ pairs w i) → (t*(∑ x,w x)=t+n*(2^t-1)) →
      CubeSystem t w ∧ ∀ i, pairs w i=2^(t-1) by exact aux _ w rfl h mass
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro w hp h mass
    by_cases hlocal : ∀ (a : Fin n) (x : W n), a∉x → w (insert a x) ≤ w x
    · exact sharp_down hn ht (down_of_local hlocal) h mass
    push Not at hlocal
    obtain ⟨a,x,hx,hl⟩ := hlocal
    have small := potential_sort_lt w hx hl
    obtain ⟨sys,eq⟩ := ih _ (small.trans_eq hp) _ rfl (fun i => (h i).trans (pairs_sort w a i))
      (by rwa [sum_sort])
    have eq' (i : Fin n) : pairs w i=2^(t-1) := (h i).antisymm' ((pairs_sort w a i).trans_eq (eq i))
    exact ⟨cubeSystem_unSort a ht eq' eq sys,eq'⟩



lemma mem_support_freq {row : Fin m → W n} {x : W n} :
    x∈supportW (freq row) ↔ ∃ k, row k=x := by
  rw [support_mem,freq,Finset.card_pos]
  simp [Finset.Nonempty]

lemma row_injective_iff (row : Fin m → W n) : Function.Injective row ↔ ∀ x, freq row x≤1 := by
  constructor
  · intro inj x
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  · intro h a b eq
    exact Finset.card_le_one_iff.mp (h (row a)) (by simp) (by simp [eq])

lemma attached_prefix_card {q : ℕ} (start : W n) (dirs roots : Fin q → W n)
    (hc : ∀ j, (dirs j).card=t) (hd : ∀ j h, j≠h → Disjoint (dirs j) (dirs h))
    (ha : ∀ j, roots j=start ∨ ∃ h, h<j ∧ roots j∈cubeSet (roots h) (dirs h)) :
    (insert start ((Finset.univ : Finset (Fin q)).biUnion (fun j => cubeSet (roots j) (dirs j)))).card
      = 1+q*(2^t-1) := by
  classical
  let C (j : Fin q) := cubeSet (roots j) (dirs j)
  let P (k : ℕ) := insert start ((Finset.univ.filter (fun j : Fin q => j.val<k)).biUnion C)
  have pmem (x : W n) (k : ℕ) : x∈P k ↔ x=start ∨ ∃ j : Fin q, j.val<k ∧ x∈C j := by simp [P]
  have grow (k : ℕ) (hk : k<q) : P (k+1)=P k ∪ C ⟨k,hk⟩ := by
    ext x
    rw [Finset.mem_union,pmem,pmem]
    constructor
    · rintro (rfl|⟨j,hj,hx⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases h : j.val<k
        · exact Or.inl (Or.inr ⟨j,h,hx⟩)
        · have e : j = ⟨k,hk⟩ := Fin.ext (by dsimp; omega)
          exact Or.inr (e ▸ hx)
    · rintro ((rfl|⟨j,hj,hx⟩)|hx)
      · exact Or.inl rfl
      · exact Or.inr ⟨j,by omega,hx⟩
      · exact Or.inr ⟨⟨k,hk⟩,by dsimp; omega,hx⟩
  have root_prior (j : Fin q) : roots j∈P j.val := by
    rw [pmem]
    exact ha j
  have agree (k : ℕ) : ∀ j : Fin q, k≤j.val → ∀ x∈P k, ∀ i∈dirs j, (i∈x ↔ i∈start) := by
    induction k with
    | zero =>
      intro j h x hx i hi
      rw [pmem] at hx
      rcases hx with rfl|⟨l,hl,_⟩
      · exact Iff.rfl
      · omega
    | succ k ih =>
      intro j hj x hx i hi
      have h : k<q := lt_trans (Nat.lt_of_succ_le hj) j.isLt
      rw [grow k h,Finset.mem_union] at hx
      rcases hx with hx|hx
      · exact ih j (by omega) x hx i hi
      · let l : Fin q := ⟨k,h⟩
        have ne : j≠l := by
          intro e
          have he := congrArg Fin.val e
          dsimp [l] at he
          omega
        have hni := fun hl => Finset.disjoint_left.mp (hd j l ne) hi hl
        exact (cube_mem.mp hx i hni).trans (ih j (by omega) (roots l) (root_prior l) i hi)
  have inter (k : ℕ) (hk : k<q) : P k ∩ C ⟨k,hk⟩ = {roots ⟨k,hk⟩} := by
    let j : Fin q := ⟨k,hk⟩
    ext x
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hp,hc'⟩
      ext i
      by_cases hii : i∈dirs j
      · exact (agree k j le_rfl x hp i hii).trans (agree k j le_rfl (roots j) (root_prior j) i hii).symm
      · exact cube_mem.mp hc' i hii
    · rintro rfl
      exact ⟨root_prior j,cube_self_mem ..⟩
  have count : ∀ k≤q, (P k).card=1+k*(2^t-1) := by
    intro k
    induction k with
    | zero => intro _; simp [P]
    | succ k ih =>
      intro hk
      have hl : k<q := by omega
      let j : Fin q := ⟨k,hl⟩
      have e := Finset.card_union_add_card_inter (P k) (C j)
      rw [←grow k hl,inter k hl,Finset.card_singleton,ih (k.le_succ.trans hk)] at e
      have ec : (C j).card=2^t := by dsimp [C]; rw [cube_card,hc]
      rw [ec] at e
      have pos : 0 < (2:ℕ)^t := by positivity
      rw [Nat.succ_mul]
      omega
  have e : P q = insert start ((Finset.univ : Finset (Fin q)).biUnion C) := by
    ext x
    rw [pmem]
    simp only [Finset.mem_insert,Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact or_congr Iff.rfl ⟨fun ⟨j,_,hj⟩ => ⟨j,hj⟩,fun ⟨j,hj⟩ => ⟨j,j.isLt,hj⟩⟩
  rw [←e]
  exact count q le_rfl

lemma attached_sound (ht : 0<t) (row : Fin m → W n) (inj : Function.Injective row)
    (start : W n) (dirs roots : Fin (n/t) → W n) (hc : ∀ j, (dirs j).card=t)
    (hd : ∀ j h, j≠h → Disjoint (dirs j) (dirs h))
    (hcov : ∀ i : Fin n, ∃ j, i∈dirs j)
    (ha : ∀ j, roots j=start ∨ ∃ h, h<j ∧ roots j∈cubeSet (roots h) (dirs h))
    (hr : ∀ x : W n, (∃ k, row k=x) ↔ x=start ∨ ∃ j, x∈cubeSet (roots j) (dirs j)) :
    (∀ i, 2^(t-1) ≤ pairs (freq row) i) ∧ t*m=t+n*(2^t-1) := by
  classical
  have hmass := (row_injective_iff row).mp inj
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hcov i
    have h := cube_pairs_ge hmass hj (r := roots j) (fun x hx => mem_support_freq.mpr ((hr x).mpr (Or.inr ⟨j,hx⟩)))
    simpa [hc] using h
  · have hall : (Finset.univ : Finset (Fin (n/t))).biUnion dirs = (Finset.univ : W n) := by
      ext i; constructor
      · exact fun _ => Finset.mem_univ _
      · intro _
        obtain ⟨j,hj⟩ := hcov i
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
    have hpair : ((Finset.univ : Finset (Fin (n/t))) : Set (Fin (n/t))).PairwiseDisjoint dirs := by
      intro j _ h _ ne; exact hd j h ne
    have length : n=(n/t)*t := by
      calc
        n = ((Finset.univ : W n)).card := by simp
        _ = ((Finset.univ : Finset (Fin (n/t))).biUnion dirs).card := by rw [hall]
        _ = ∑ j, (dirs j).card := Finset.card_biUnion hpair
        _ = _ := by simp [hc]
    have eq : (Finset.univ.image row) =
        insert start ((Finset.univ : Finset (Fin (n/t))).biUnion (fun j => cubeSet (roots j) (dirs j))) := by
      ext x
      simpa using hr x
    have total := congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,attached_prefix_card start dirs roots hc hd ha] at total
    calc
      t*m = t + ((n/t)*t)*(2^t-1) := by rw [total]; ring
      _ = _ := by rw [←length]

lemma mainProof (n t : ℕ) (hn : 0<n) (ht : 0<t) (m : ℕ) (row : Fin m → W n) :
    (PostedKeep t m row ∧ t*m=t+n*(2^t-1)) ↔
      Function.Injective row ∧ ∃ (start : W n) (dirs roots : Fin (n/t) → W n),
        (∀ j, (dirs j).card=t) ∧
        (∀ j h, j≠h → Disjoint (dirs j) (dirs h)) ∧
        (∀ i : Fin n, ∃ j, i∈dirs j) ∧
        (∀ j, roots j=start ∨ ∃ h,h<j ∧ roots j∈cubeSet (roots h) (dirs h)) ∧
        (∀ x : W n, (∃ a,row a=x) ↔ x=start ∨ ∃ j,x∈cubeSet (roots j) (dirs j)) := by
  rw [keep_eq]
  constructor
  · rintro ⟨hp,hm⟩
    have hw := (sharp_weight hn ht hp (by rwa [allRows])).1
    obtain ⟨hinj,B,R,hcard,hdis,hcov,hA,hedge,hconn⟩ := hw
    refine ⟨(row_injective_iff row).mpr hinj,?_⟩
    simpa only [mem_support_freq] using ordered_cubes hn ht (supportW (freq row)) B R hcard hdis hcov hA hedge hconn
  · rintro ⟨inj,start,dirs,roots,hc,hd,hcov,ha,hr⟩
    exact attached_sound ht row inj start dirs roots hc hd hcov ha hr


end PEqualNP.Outside.L_meta_57311

open PEqualNP.Outside.L_meta_57311

theorem PEqualNP.Outside.L_meta_57311 : ∀ (n t : Nat), 0 < n → 0 < t →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let cube := fun (root axes : W) => Finset.univ.filter (fun x : W =>
    ∀ i : Fin n, i ∉ axes → (i ∈ x ↔ i ∈ root))
  ∀ (m : Nat) (row : Fin m → W),
    (keeps m row ∧ t*m = t+n*(2^t-1)) ↔
      Function.Injective row ∧ ∃ (start : W) (dirs roots : Fin (n/t) → W),
        (∀ j, (dirs j).card = t) ∧
        (∀ j h, j ≠ h → Disjoint (dirs j) (dirs h)) ∧
        (∀ i : Fin n, ∃ j, i ∈ dirs j) ∧
        (∀ j, roots j = start ∨ ∃ h, h < j ∧ roots j ∈ cube (roots h) (dirs h)) ∧
        (∀ x : W, (∃ a, row a = x) ↔ x = start ∨ ∃ j, x ∈ cube (roots j) (dirs j)) := by
  classical
  intro n t hn ht
  intro W' keeps' cube' m row
  have hk : keeps' m row ↔ PostedKeep t m row := Iff.rfl
  have hc (x d : Finset (Fin n)) : cube' x d = cubeSet x d := by
    ext y
    simp [cube', W', cubeSet]
  rw [hk]
  simp only [hc]
  exact mainProof n t hn ht m row

