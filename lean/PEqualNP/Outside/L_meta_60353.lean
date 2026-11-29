import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60353
-- Column counting adapted from lean/PEqualNP/Outside/L_meta_60349.lean
-- at 31ee423395ed809627a9146acb8e935f58dfbf98.
open scoped BigOperators Classical

noncomputable def load {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  ∑ j ∈ A, min (S ∩ T j).card (S.card - (S ∩ T j).card)

def num (a k s : ℕ) : ℕ :=
  a * (Finset.range (s+1)).sum (fun j => min j (s-j) * Nat.choose k j * Nat.choose (k+1) (s-j))

theorem cnt {α : Type*} [DecidableEq α] (U T : Finset α) (r t : ℕ) (ht : t ≤ r) :
    ((Finset.powersetCard r U).filter (fun R => (R ∩ T).card = t)).card =
      Nat.choose (U ∩ T).card t * Nat.choose (U \ T).card (r - t) := by
  rw [← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
  apply Finset.card_nbij' (fun R => (R ∩ T, R \ T)) (fun p => p.1 ∪ p.2)
  · intro R hR
    obtain ⟨hP, hc⟩ := Finset.mem_filter.mp hR
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hP
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_inter_right hsub, hc⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hsub le_rfl, ?_⟩⟩
    have := Finset.card_sdiff_add_card_inter R T
    dsimp only
    omega
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨s1, c1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := Finset.mem_powersetCard.mp h2
    have dis : Disjoint p.1 p.2 := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp (s2 hy)).2 (Finset.mem_inter.mp (s1 hx)).2
    have e1 : (p.1 ∪ p.2) ∩ T = p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact h
        · exact absurd hT (Finset.mem_sdiff.mp (s2 h)).2
      · intro h; exact ⟨Or.inl h, (Finset.mem_inter.mp (s1 h)).2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (s1.trans Finset.inter_subset_left) (s2.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint dis]; omega
    · dsimp only; rw [e1]; exact c1
  · intro R _
    dsimp only
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨s1, c1⟩ := Finset.mem_powersetCard.mp h1
    obtain ⟨s2, c2⟩ := Finset.mem_powersetCard.mp h2
    dsimp only
    apply Prod.ext
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact h
        · exact absurd hT (Finset.mem_sdiff.mp (s2 h)).2
      · intro h; exact ⟨Or.inl h, (Finset.mem_inter.mp (s1 h)).2⟩
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact absurd (Finset.mem_inter.mp (s1 h)).2 hT
        · exact h
      · intro h; exact ⟨Or.inr h, (Finset.mem_sdiff.mp (s2 h)).2⟩

theorem sumCnt {α : Type*} [DecidableEq α] (U T : Finset α) (r : ℕ) (F : ℕ → ℕ) :
    ∑ R ∈ Finset.powersetCard r U, F (R ∩ T).card =
      ∑ t ∈ Finset.range (r+1),
        Nat.choose (U ∩ T).card t * Nat.choose (U \ T).card (r - t) * F t := by
  have maps : ∀ R ∈ Finset.powersetCard r U, (fun R => (R ∩ T).card) R ∈ Finset.range (r+1) := by
    intro R hR
    have h1 := (Finset.mem_powersetCard.mp hR).2
    have h2 : (R ∩ T).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun R => F (R ∩ T).card)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← cnt U T r t (by have := Finset.mem_range.mp ht; omega), Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro R hR
  rw [(Finset.mem_filter.mp hR).2, one_mul]
-- Circuit reduction adapted from lean/PEqualNP/Outside/L_meta_60349.lean
-- at 31ee423395ed809627a9146acb8e935f58dfbf98.
namespace G
open scoped BigOperators Classical
abbrev W (n : ℕ) := Finset (Fin n)
def lows (i : Fin n) := Finset.univ.filter (fun x : W n => i∉x)
theorem lowMem (i : Fin n) (x : W n) : x∈lows i ↔ i∉x := by simp [lows]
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
def flipPair (A : Finset (W n)) (i : Fin n) := ∃x∈lows i,x∈A ∧ insert i x∈A
end G

namespace G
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
end G

namespace G
open PEqualNP.GraphSeedSamples PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
noncomputable def truth (P : Prop) := @decide P (Classical.propDecidable P)
theorem sameTruth (P : Prop) (d : Decidable P) : @decide P d=truth P := by unfold truth; congr 1
noncomputable def chooseF {α : Type*} (P : α → Prop) (A : Finset α) := @Finset.filter α P (fun _ => Classical.propDecidable _) A
theorem normFilter {α : Type*} (P : α → Prop) (d : DecidablePred P) (A : Finset α) : @Finset.filter α P d A=chooseF P A := by
  ext j; simp only [chooseF,Finset.mem_filter]
def inserted (i : Fin n) (A : W n) := insert i A
theorem sameInsert (d : DecidableEq (Fin n)) (i : Fin n) (A : W n) :
    @Insert.insert _ _ (@Finset.instInsert _ d) i A=inserted i A := by ext j; simp only [inserted,Finset.mem_insert]
end G

namespace G
open scoped BigOperators Classical
theorem validIff (w : W n → ℕ) (D : ℕ) :
    (∀ lost : W n → ℕ, ∑ x, lost x < D →
      ∀ S p, Has (chooseF (fun x => lost x < w x) Finset.univ) S p ↔ S = Finset.univ)
    ↔ ∀ i, D ≤ pairs w i := by
  constructor
  · intro h i
    by_contra lt
    let lost : W n → ℕ := fun x =>
      if i ∈ x then (if w (x.erase i) ≤ w x then 0 else w x)
      else (if w x ≤ w (insert i x) then w x else 0)
    have e (x : W n) (no : i ∉ x) : lost x = (if w x ≤ w (insert i x) then w x else 0) ∧
        lost (insert i x) = (if w x ≤ w (insert i x) then 0 else w (insert i x)) := by
      constructor
      · simp only [lost, no, if_false]
      · simp only [lost, Finset.mem_insert_self, if_true, Finset.erase_insert no]
    have sum : ∑ x, lost x = pairs w i := by
      rw [splitSum i, pairs]
      apply Finset.sum_congr rfl; intro x hx
      have no := (lowMem ..).mp hx
      rw [(e x no).1, (e x no).2]; split_ifs with c <;> omega
    obtain ⟨x, hx, a, c⟩ := (detects _).mp (h lost (by rw [sum]; omega)) i
    have no := (lowMem ..).mp hx
    have a' : lost x < w x := by simpa [chooseF] using a
    have c' : lost (insert i x) < w (insert i x) := by simpa [chooseF] using c
    rw [(e x no).1] at a'; rw [(e x no).2] at c'
    split_ifs at a' c' <;> omega
  · intro h lost small
    apply (detects _).mpr; intro i
    by_contra fail
    have le : pairs w i ≤ ∑ x, lost x := by
      rw [splitSum i, pairs]; apply Finset.sum_le_sum; intro x hx
      by_contra bad
      apply fail; refine ⟨x, hx, ?_, ?_⟩
      · simp only [chooseF, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · simp only [chooseF, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have := h i; omega

theorem flipFlip (j : Fin n) (x : W n) : flip j (flip j x) = x := by
  ext a; simp only [memFlip]; by_cases h : a = j <;> simp [h]
theorem flipComm {i b : Fin n} (hne : i ≠ b) (x : W n) : flip i (flip b x) = flip b (flip i x) := by
  ext a; simp only [memFlip]; by_cases h : a = i <;> by_cases h' : a = b <;> simp_all
theorem sumFlip (j : Fin n) (F : W n → ℕ) : ∑ x, F (flip j x) = ∑ x, F x :=
  Function.Bijective.sum_comp (Function.Involutive.bijective (flipFlip j)) F
theorem twoPairs (w : W n → ℕ) (i : Fin n) : ∑ x, min (w x) (w (flip i x)) = 2 * pairs w i := by
  rw [splitSum i, pairs, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x hx
  have no := (lowMem ..).mp hx
  have e1 : flip i x = insert i x := by simp [flip, no]
  have e2 : flip i (insert i x) = x := by simp [flip, Finset.erase_insert no]
  rw [e1, e2]; omega
theorem dom (w : W n → ℕ) (s : ℕ) (b : Fin n) (hs : ∀ x, w x + w (flip b x) = s) (i : Fin n) :
    pairs w b ≤ pairs w i := by
  by_cases hne : i = b
  · rw [hne]
  have h1 : ∑ x, (min (w x) (w (flip b x)) + min (w (flip i x)) (w (flip b (flip i x))))
      = 2 * (2 * pairs w b) := by
    have a := sumFlip i (fun x => min (w x) (w (flip b x)))
    rw [Finset.sum_add_distrib, a, twoPairs]; ring
  have h2 : ∑ x, (min (w x) (w (flip i x)) + min (w (flip b x)) (w (flip i (flip b x))))
      = 2 * (2 * pairs w i) := by
    have a := sumFlip b (fun x => min (w x) (w (flip i x)))
    rw [Finset.sum_add_distrib, a, twoPairs]; ring
  have le : ∑ x, (min (w x) (w (flip b x)) + min (w (flip i x)) (w (flip b (flip i x))))
      ≤ ∑ x, (min (w x) (w (flip i x)) + min (w (flip b x)) (w (flip i (flip b x)))) := by
    apply Finset.sum_le_sum; intro x _
    have a := hs x; have c := hs (flip i x)
    rw [flipComm hne x]
    omega
  omega

def idx (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) : Fin P :=
  row.symm ⟨x.erase b, Finset.notMem_erase b x⟩
theorem rowIdx (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) :
    (row (idx b row x)).val = x.erase b := by simp [idx]
theorem idxOf (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (j : Fin P) (x : W n)
    (h : x.erase b = (row j).val) : idx b row x = j := by
  unfold idx; apply (Equiv.symm_apply_eq row).mpr; exact Subtype.ext h
theorem memBlock (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (c : Finset (Fin P)) (x : W n) :
    ((∃ j ∈ c, (row j).val = x) ∨ (∃ j, j ∉ c ∧ inserted b (row j).val = x)) ↔
      (b ∈ x ↔ idx b row x ∉ c) := by
  by_cases hb : b ∈ x
  · simp only [hb, true_iff]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact absurd hb (row j).2
      · rwa [idxOf b row j _ (by simp [inserted, Finset.erase_insert (row j).2])]
    · intro h
      exact Or.inr ⟨_, h, by rw [rowIdx]; simp [inserted, Finset.insert_erase hb]⟩
  · simp only [hb, false_iff, not_not]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩)
      · rwa [idxOf b row j _ (by simp [Finset.erase_eq_of_notMem (row j).2])]
      · exact absurd (by simp [inserted]) hb
    · intro h
      exact Or.inl ⟨_, h, by rw [rowIdx, Finset.erase_eq_of_notMem hb]⟩
theorem rowSum (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (g : Fin P → ℕ) :
    (lows b).sum (fun x => g (idx b row x)) = ∑ j, g j := by
  apply Finset.sum_nbij' (fun x => idx b row x) (fun j => (row j).val)
  · intros; exact Finset.mem_univ _
  · intro j _; exact (lowMem ..).mpr (row j).2
  · intro x hx; rw [rowIdx]; exact Finset.erase_eq_of_notMem ((lowMem ..).mp hx)
  · intro j _; exact idxOf b row j _ (Finset.erase_eq_of_notMem (row j).2)
  · intros; rfl

noncomputable def wt (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) : ℕ :=
  (chooseF (fun i => (b ∈ x ↔ idx b row x ∉ C i)) S).card
noncomputable def cnt (C : Fin K → Finset (Fin P)) (S : Finset (Fin K)) (j : Fin P) : ℕ :=
  (chooseF (fun i => j ∈ C i) S).card
theorem idxFlip (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (x : W n) :
    idx b row (flip b x) = idx b row x := by
  apply idxOf; rw [rowIdx]
  ext a; by_cases h : a = b <;> simp [memFlip, h]
theorem wtFlip (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) : wt b row C S x + wt b row C S (flip b x) = S.card := by
  unfold wt
  rw [idxFlip]
  have e : (fun i => (b ∈ flip b x ↔ idx b row x ∉ C i)) = fun i => ¬ (b ∈ x ↔ idx b row x ∉ C i) := by
    funext i; apply propext; simp only [memFlip, if_true]; tauto
  rw [e]
  unfold chooseF
  exact @Finset.card_filter_add_card_filter_not _ S _ (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)
theorem wtLow (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (S : Finset (Fin K)) (x : W n) (hb : b ∉ x) : wt b row C S x = cnt C S (idx b row x) := by
  unfold wt cnt
  apply congrArg Finset.card
  apply congrArg (fun Q => chooseF Q S)
  funext i; simp [hb]
theorem pairsB (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (A : Finset (Fin P)) (hC : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) :
    pairs (wt b row C S) b = load T A S := by
  have step : pairs (wt b row C S) b
      = (lows b).sum (fun x => (fun j => min (cnt C S j) (S.card - cnt C S j)) (idx b row x)) := by
    unfold pairs; apply Finset.sum_congr rfl; intro x hx
    have no := (lowMem ..).mp hx
    have e1 := wtLow b row C S x no
    have e2 := wtFlip b row C S x
    have e3 : flip b x = insert b x := by simp [flip, no]
    rw [e3] at e2
    dsimp only
    rw [← e1]; omega
  rw [step, rowSum b row (fun j => min (cnt C S j) (S.card - cnt C S j))]
  unfold load
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl; intro j hj
    have e : S ∩ T j = chooseF (fun i => j ∈ C i) S := by
      ext i; simp [chooseF, hT j hj]
    rw [e]; rfl
  · intro j _ hj
    have e : cnt C S j = 0 := by
      unfold cnt
      apply Finset.card_eq_zero.mpr
      ext i
      simp only [chooseF, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h; exact hj (hC i h)
    simp [e]
theorem validWt (b : Fin n) (row : Fin P ≃ {x : W n // b ∉ x}) (C : Fin K → Finset (Fin P))
    (A : Finset (Fin P)) (hC : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) (D : ℕ) :
    (∀ lost : W n → ℕ, ∑ x, lost x < D →
      ∀ S' p, Has (chooseF (fun x => lost x < wt b row C S x) Finset.univ) S' p ↔ S' = Finset.univ)
    ↔ D ≤ load T A S := by
  rw [validIff, ← pairsB b row C A hC T hT S]
  exact ⟨fun h => h b, fun h i => h.trans (dom _ S.card b (wtFlip b row C S) i)⟩
end G
def fd (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => f
  | r + 1 => fun a => fd f r (a+1) - fd f r a

def shell (f : ℕ → ℤ) (u v q : ℕ) : ℤ :=
  ∑ a ∈ Finset.range (q+1), (Nat.choose u a : ℤ) * (Nat.choose v (q-a) : ℤ) * f a

def tent (s a : ℕ) : ℤ := (min a (s-a) : ℕ)

theorem fd_first (f : ℕ → ℤ) (r : ℕ) :
    fd (fun a => f (a+1) - f a) r = fd f (r+1) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fd, ih]

section Kernel
variable {α β : Type*} [DecidableEq α]

def kz (A : Finset β) (T : β → Finset α) (w : β → ℤ) (f : ℕ → ℤ) (S : Finset α) : ℤ :=
  ∑ j ∈ A, w j * f (S ∩ T j).card

def uniOn (U : Finset α) (s : ℕ) (F : Finset α → ℤ) : Prop :=
  ∀ S ∈ U.powersetCard s, ∀ R ∈ U.powersetCard s, F S = F R

def hit (r a : ℕ) : ℤ := if a = r then 1 else 0

theorem hit_eq (R T : Finset α) (hR : R.card = r) :
    hit r (R ∩ T).card = if R ⊆ T then 1 else 0 := by
  have h : (R ∩ T).card = r ↔ R ⊆ T := by
    rw [← hR]
    constructor
    · intro hc
      have e := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : R ∩ T ⊆ R) hc.ge
      exact e ▸ Finset.inter_subset_right
    · intro h
      rw [Finset.inter_eq_left.mpr h]
  simp only [hit, h]

theorem countShell (U T : Finset α) (s : ℕ) (f : ℕ → ℤ) :
    ∑ S ∈ U.powersetCard s, f (S ∩ T).card =
      shell f (U ∩ T).card (U \ T).card s := by
  have maps : ∀ R ∈ U.powersetCard s, (fun R => (R ∩ T).card) R ∈ Finset.range (s+1) := by
    intro R hR
    have h := (Finset.mem_powersetCard.mp hR).2
    have ha : (R ∩ T).card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
    simp only [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun R => f (R ∩ T).card)]
  unfold shell
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ s := by simpa [Finset.mem_range] using ha
  rw [Finset.sum_congr rfl (fun R hR => congrArg f (Finset.mem_filter.mp hR).2),
    Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul]
  convert congrArg (fun c : ℕ => (c : ℤ) * f a) (cnt U T s a ha') using 3

theorem shell_mean (U : Finset α) (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (f : ℕ → ℤ) (s k : ℕ) (hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k) :
    ∑ S ∈ U.powersetCard s, kz A T w f S =
      (∑ j ∈ A, w j) * shell f k (U.card-k) s := by
  unfold kz
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨hjU, hjk⟩ := hT j hj
  rw [← Finset.mul_sum, countShell, Finset.inter_eq_right.mpr hjU,
    Finset.card_sdiff_of_subset hjU, hjk]

theorem shell_hit (k v r : ℕ) : shell (hit r) k v r = Nat.choose k r := by
  unfold shell
  rw [Finset.sum_eq_single r]
  · simp [hit]
  · intro a _ ha
    simp [hit, ha]
  · simp

theorem zeroFromMean {U : Finset α} {s : ℕ} {F : Finset α → ℤ} (hF : uniOn U s F)
    (hzero : ∑ S ∈ U.powersetCard s, F S = 0) :
    ∀ S ∈ U.powersetCard s, F S = 0 := by
  intro S hS
  have e : (∑ R ∈ U.powersetCard s, F R) =
      ((U.powersetCard s).card : ℤ) * F S := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun R hR => hF R hR S hS
  have hc : ((U.powersetCard s).card : ℤ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr ⟨S, hS⟩)
  rw [hzero, eq_comm, mul_eq_zero] at e
  exact e.resolve_left hc

theorem uniOn_of_swap {U : Finset α} {s : ℕ} {F : Finset α → ℤ}
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ R ∈ ((U.erase x).erase y).powersetCard s,
      F (insert x R) = F (insert y R)) :
    uniOn U (s+1) F := by
  intro S hS Q hQ
  obtain ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS
  obtain ⟨hQU, hQc⟩ := Finset.mem_powersetCard.mp hQ
  suffices aux : ∀ m, ∀ R ⊆ U, R.card = s+1 → (R \ Q).card = m → F R = F Q by
    exact aux _ S hSU hSc rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro R hRU hRc hm
      by_cases e : R = Q
      · rw [e]
      have hn : ¬ R ⊆ Q := fun hsub => e (Finset.eq_of_subset_of_card_le hsub (by omega))
      have hn' : ¬ Q ⊆ R := fun hsub => e (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨x, hxR, hxQ⟩ := Finset.not_subset.mp hn
      obtain ⟨y, hyQ, hyR⟩ := Finset.not_subset.mp hn'
      have hxy : x ≠ y := fun he => hxQ (he.symm ▸ hyQ)
      have hyEr : y ∉ R.erase x := fun hy => hyR (Finset.mem_of_mem_erase hy)
      have hrc : (R.erase x).card = s := by rw [Finset.card_erase_of_mem hxR, hRc]; omega
      have hr : R.erase x ∈ ((U.erase x).erase y).powersetCard s := by
        refine Finset.mem_powersetCard.mpr ⟨?_, hrc⟩
        intro a ha
        have h₁ := Finset.mem_erase.mp ha
        exact Finset.mem_erase.mpr ⟨fun e => hyR (e ▸ h₁.2),
          Finset.mem_erase.mpr ⟨h₁.1, hRU h₁.2⟩⟩
      have hsub : insert y (R.erase x) ⊆ U := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hQU hyQ
        · exact hRU (Finset.mem_of_mem_erase ha)
      have hlow : ((insert y (R.erase x)) \ Q).card < m := by
        have ee : (insert y (R.erase x)) \ Q = (R \ Q).erase x := by
          ext a
          by_cases ha : a = y <;> simp [ha, hyQ, Finset.mem_erase, and_assoc, and_left_comm]
        rw [ee, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hxR, hxQ⟩), hm]
        have hp : 0 < (R \ Q).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxR, hxQ⟩⟩
        omega
      calc
        F R = F (insert y (R.erase x)) := by
          simpa only [Finset.insert_erase hxR] using h x (hRU hxR) y (hQU hyQ) hxy _ hr
        _ = F Q := ih _ hlow _ hsub (by rw [Finset.card_insert_of_notMem hyEr, hrc]) rfl

noncomputable def crossing (A : Finset β) (T : β → Finset α) (x y : α) : Finset β :=
  A.filter fun j => (x ∈ T j ∧ y ∉ T j) ∨ (x ∉ T j ∧ y ∈ T j)

def dropPair (T : β → Finset α) (x y : α) (j : β) := ((T j).erase x).erase y

def orient (T : β → Finset α) (w : β → ℤ) (x : α) (j : β) :=
  if x ∈ T j then w j else -w j

theorem crossing_card {U : Finset α} {A : Finset β} {T : β → Finset α} {x y : α} {k : ℕ}
    (hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k+1) :
    ∀ j ∈ crossing A T x y,
      dropPair T x y j ⊆ (U.erase x).erase y ∧ (dropPair T x y j).card = k := by
  intro j hj
  obtain ⟨hA, hc⟩ := Finset.mem_filter.mp hj
  obtain ⟨hu, hk⟩ := hT j hA
  refine ⟨Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hu), ?_⟩
  unfold dropPair
  rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [Finset.erase_eq_of_notMem (fun hh => hy (Finset.mem_of_mem_erase hh)),
      Finset.card_erase_of_mem hx, hk]
    omega
  · rw [Finset.erase_eq_of_notMem hx, Finset.card_erase_of_mem hy, hk]
    omega

theorem inter_insert_card (R V : Finset α) (x : α) (hx : x ∉ R) :
    ((insert x R) ∩ V).card = (R ∩ V).card + if x ∈ V then 1 else 0 := by
  split_ifs with h
  · rw [Finset.insert_inter_of_mem h, Finset.card_insert_of_notMem]
    exact fun hi => hx (Finset.mem_inter.mp hi).1
  · rw [Finset.insert_inter_of_notMem h, Nat.add_zero]

theorem diff_swap (A : Finset β) (T : β → Finset α) (w : β → ℤ) (f : ℕ → ℤ)
    (R : Finset α) {x y : α} (hx : x ∉ R) (hy : y ∉ R) :
    kz A T w f (insert x R) - kz A T w f (insert y R) =
      kz (crossing A T x y) (dropPair T x y) (orient T w x) (fun a => f (a+1) - f a) R := by
  unfold kz crossing
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  have e : R ∩ dropPair T x y j = R ∩ T j := by
    ext a
    simp only [Finset.mem_inter, dropPair, Finset.mem_erase]
    constructor
    · intro h; exact ⟨h.1, h.2.2.2⟩
    · rintro ⟨ha, ht⟩
      exact ⟨ha, fun eq => hy (eq ▸ ha), fun eq => hx (eq ▸ ha), ht⟩
  rw [inter_insert_card R _ x hx, inter_insert_card R _ y hy, e]
  by_cases h₁ : x ∈ T j <;> by_cases h₂ : y ∈ T j <;>
    simp [h₁, h₂, orient] <;> ring

theorem diff_hit_eq (r a : ℕ) (h : a ≤ r) :
    hit (r+1) (a+1) - hit (r+1) a = hit r a := by
  simp [hit, show a ≠ r+1 by omega]

theorem diff_swap_hit (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (R : Finset α) {x y : α} (hx : x ∉ R) (hy : y ∉ R) (hR : R.card = r) :
    kz A T w (hit (r+1)) (insert x R) - kz A T w (hit (r+1)) (insert y R) =
      kz (crossing A T x y) (dropPair T x y) (orient T w x) (hit r) R := by
  rw [diff_swap A T w _ R hx hy]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [diff_hit_eq]
  rw [← hR]
  exact Finset.card_le_card Finset.inter_subset_left

end Kernel
section Induction
variable {α β : Type*} [DecidableEq α]

theorem swap_in_layers {U R : Finset α} {x y : α} {s : ℕ}
    (hx : x ∈ U) (hy : y ∈ U) (hR : R ∈ ((U.erase x).erase y).powersetCard s) :
    x ∉ R ∧ y ∉ R ∧ insert x R ∈ U.powersetCard (s+1) ∧ insert y R ∈ U.powersetCard (s+1) := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hR
  have hp (a : α) (ha : a ∈ R) := (Finset.mem_erase.mp (hsub ha))
  have hxR : x ∉ R := fun h => (Finset.mem_erase.mp (hp x h).2).1 rfl
  have hyR : y ∉ R := fun h => (hp y h).1 rfl
  have huv : R ⊆ U := fun a ha => (Finset.mem_erase.mp (hp a ha).2).2
  exact ⟨hxR, hyR, Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hx huv, by simp [hxR, hcard]⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hy huv, by simp [hyR, hcard]⟩⟩

theorem erased_card {U : Finset α} {x y : α} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ((U.erase x).erase y).card = U.card - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), Finset.card_erase_of_mem hx]
  omega

theorem sliceDesignForward (U : Finset α) (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (f : ℕ → ℤ) (r s k : ℕ) (hU : U.card = 2*k+1)
    (hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k)
    (hrk : r ≤ k) (hrs : r ≤ s) (hrv : r+s ≤ U.card)
    (hcoef : ∀ i, 0 < i → i ≤ r → shell (fd f i) (k-i) (k+1-i) (s-i) ≠ 0)
    (hf : uniOn U s (kz A T w f)) :
    uniOn U r (kz A T w (hit r)) := by
  induction r generalizing U A T w f s k with
  | zero =>
      intro R hR Q hQ
      have he : R = Q := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hR).2 |>.trans
        (Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hQ).2).symm
      rw [he]
  | succ r ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      apply uniOn_of_swap
      intro x hx y hy hxy
      let V := (U.erase x).erase y
      let B := crossing A T x y
      let T' := dropPair T x y
      let w' := orient T w x
      let g := fun a => f (a+1) - f a
      have hV : V.card = 2*k+1 := by dsimp [V]; rw [erased_card hx hy hxy, hU]; omega
      have hT' : ∀ j ∈ B, T' j ⊆ V ∧ (T' j).card = k := crossing_card hT
      have hz : ∀ S ∈ V.powersetCard s, kz B T' w' g S = 0 := by
        intro S hS
        obtain ⟨hxn, hyn, hSx, hSy⟩ := swap_in_layers hx hy hS
        change _ = 0
        rw [← diff_swap A T w f S hxn hyn, hf _ hSx _ hSy, sub_self]
      have hm : (∑ j ∈ B, w' j) = 0 := by
        have e := shell_mean V B T' w' g s k hT'
        rw [Finset.sum_eq_zero hz] at e
        have h₁ := hcoef 1 (by omega) (by omega)
        have hc : shell g k (V.card-k) s ≠ 0 := by
          have hn : V.card-k = k+1 := by omega
          simpa [hn, fd, g] using h₁
        exact (mul_eq_zero.mp e.symm).resolve_right hc
      have hco : ∀ i, 0 < i → i ≤ r → shell (fd g i) (k-i) (k+1-i) (s-i) ≠ 0 := by
        intro i hip hir
        have h₁ := hcoef (i+1) (by omega) (by omega)
        have e₁ : k+1-(i+1) = k-i := by omega
        have e₂ : k+1+1-(i+1) = k+1-i := by omega
        have e₃ : s+1-(i+1) = s-i := by omega
        rw [e₁, e₂, e₃] at h₁
        simpa only [g, fd_first] using h₁
      have hu := ih V B T' w' g s k hV hT' (by omega) (by omega) (by omega) hco
        (fun S hS R hR => (hz S hS).trans (hz R hR).symm)
      have zmean : ∑ R ∈ V.powersetCard r, kz B T' w' (hit r) R = 0 := by
        rw [shell_mean V B T' w' _ r k hT', hm, zero_mul]
      intro R hR
      obtain ⟨hxn, hyn, _, _⟩ := swap_in_layers hx hy hR
      apply sub_eq_zero.mp
      rw [diff_swap_hit A T w R hxn hyn (Finset.mem_powersetCard.mp hR).2]
      exact zeroFromMean hu zmean R hR

theorem sliceDesignReverse (U : Finset α) (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (f : ℕ → ℤ) (r s k : ℕ) (hU : U.card = 2*k+1)
    (hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k)
    (hrk : r ≤ k) (hrs : r ≤ s) (hrv : r+s ≤ U.card)
    (hpoly : ∀ a, a ≤ s-r → fd f r a = fd f r 0)
    (hi : uniOn U r (kz A T w (hit r))) :
    uniOn U s (kz A T w f) := by
  induction r generalizing U A T w f s k with
  | zero =>
      intro R hR Q hQ
      unfold kz
      apply Finset.sum_congr rfl
      intro j _
      have ha : (R ∩ T j).card ≤ s := (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp hR).2.le
      have hb : (Q ∩ T j).card ≤ s := (Finset.card_le_card Finset.inter_subset_left).trans
        (Finset.mem_powersetCard.mp hQ).2.le
      congr 1
      exact (hpoly _ (by simpa using ha)).trans (hpoly _ (by simpa using hb)).symm
  | succ r ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      apply uniOn_of_swap
      intro x hx y hy hxy
      let V := (U.erase x).erase y
      let B := crossing A T x y
      let T' := dropPair T x y
      let w' := orient T w x
      let g := fun a => f (a+1) - f a
      have hV : V.card = 2*k+1 := by dsimp [V]; rw [erased_card hx hy hxy, hU]; omega
      have hT' : ∀ j ∈ B, T' j ⊆ V ∧ (T' j).card = k := crossing_card hT
      have hz : ∀ S ∈ V.powersetCard r, kz B T' w' (hit r) S = 0 := by
        intro S hS
        obtain ⟨hxn, hyn, hSx, hSy⟩ := swap_in_layers hx hy hS
        rw [← diff_swap_hit A T w S hxn hyn (Finset.mem_powersetCard.mp hS).2,
          hi _ hSx _ hSy, sub_self]
      have hm : (∑ j ∈ B, w' j) = 0 := by
        have e := shell_mean V B T' w' (hit r) r k hT'
        rw [Finset.sum_eq_zero hz, shell_hit] at e
        have hc : (Nat.choose k r : ℤ) ≠ 0 := by
          exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : r ≤ k)))
        exact (mul_eq_zero.mp e.symm).resolve_right hc
      have hpo : ∀ a, a ≤ s-r → fd g r a = fd g r 0 := by
        intro a ha
        simpa only [g, fd_first] using hpoly a (by omega)
      have hu := ih V B T' w' g s k hV hT' (by omega) (by omega) (by omega) hpo
        (fun S hS R hR => (hz S hS).trans (hz R hR).symm)
      have zmean : ∑ S ∈ V.powersetCard s, kz B T' w' g S = 0 := by
        rw [shell_mean V B T' w' _ s k hT', hm, zero_mul]
      intro S hS
      obtain ⟨hxn, hyn, _, _⟩ := swap_in_layers hx hy hS
      apply sub_eq_zero.mp
      rw [diff_swap A T w f S hxn hyn]
      exact zeroFromMean hu zmean S hS

end Induction
theorem fd_reflect (s r a : ℕ) (h : r+a ≤ s) :
    fd (tent s) r (s-r-a) = (-1 : ℤ)^r * fd (tent s) r a := by
  induction r generalizing a with
  | zero =>
      have ha : s-(s-a) = a := by omega
      simp [fd, tent, ha, min_comm]
  | succ r ih =>
      have e₁ : s-(r+1)-a+1 = s-r-a := by omega
      have e₂ : s-(r+1)-a = s-r-(a+1) := by omega
      change fd (tent s) r (s-(r+1)-a+1) - fd (tent s) r (s-(r+1)-a) =
        (-1 : ℤ)^(r+1) * (fd (tent s) r (a+1) - fd (tent s) r a)
      rw [e₁, e₂, ih a (by omega), ih (a+1) (by omega), pow_succ]
      ring

theorem shell_reflect (f : ℕ → ℤ) (u q : ℕ) :
    shell (fun a => f (q-a)) u u q = shell f u u q := by
  unfold shell
  rw [← Finset.sum_range_reflect (fun a => (Nat.choose u a : ℤ) * (Nat.choose u (q-a) : ℤ) * f a) (q+1)]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ q := by simpa [Finset.mem_range] using ha
  have e₁ : q+1-1-a = q-a := by omega
  have e₂ : q-(q-a) = a := by omega
  rw [e₁, e₂, mul_comm (Nat.choose u a : ℤ)]

theorem shell_extra_zero (f : ℕ → ℤ) (u : ℕ) : shell f u (u+1) 0 = shell f u u 0 := by
  simp [shell]

theorem shell_extra (f : ℕ → ℤ) (u q : ℕ) :
    shell f u (u+1) (q+1) = shell f u u (q+1) + shell f u u q := by
  unfold shell
  rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun a =>
    (Nat.choose u a : ℤ) * (Nat.choose u (q+1-a) : ℤ) * f a)]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ q := by simpa [Finset.mem_range] using ha
  have e : q+1-a = (q-a)+1 := by omega
  rw [e, Nat.choose_succ_succ', Nat.cast_add]
  ring

theorem shell_zero_above (f : ℕ → ℤ) (u q : ℕ) (h : 2*u < q) : shell f u u q = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  have ha' : a ≤ q := by simpa [Finset.mem_range] using ha
  by_cases hn : a ≤ u
  · rw [Nat.choose_eq_zero_of_lt (show u < q-a by omega)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (show u < a by omega)]
    simp

theorem shell_fd_odd_cancel (s r u q : ℕ) (he : r+q = s)
    (hp : (-1 : ℤ)^r = -1) : shell (fd (tent s) r) u u q = 0 := by
  have h := shell_reflect (fd (tent s) r) u q
  have e : shell (fun a => fd (tent s) r (q-a)) u u q = -shell (fd (tent s) r) u u q := by
    unfold shell
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ≤ q := by simpa [Finset.mem_range] using ha
    have ef : q-a = s-r-a := by omega
    dsimp only
    rw [ef, fd_reflect s r a (by omega), hp]
    ring
  omega

theorem shell_fd_odd_extra (s r u q : ℕ) (he : r+q+1 = s)
    (hp : (-1 : ℤ)^r = -1) :
    shell (fd (tent s) (r+1)) u u q = -2 * shell (fd (tent s) r) u u q := by
  have e (a : ℕ) (ha : a ≤ q) : fd (tent s) r (a+1) = -fd (tent s) r (q-a) := by
    have ee : a+1 = s-r-(q-a) := by omega
    conv_lhs => rw [ee, fd_reflect s r (q-a) (by omega), hp, neg_one_mul]
  have hstep : shell (fd (tent s) (r+1)) u u q =
      -shell (fun a => fd (tent s) r (q-a)) u u q - shell (fd (tent s) r) u u q := by
    unfold shell
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha' : a ≤ q := by simpa [Finset.mem_range] using ha
    simp only [fd, e a ha']
    ring
  rw [hstep, shell_reflect]
  ring

theorem coefficient_of_even
    (hbase : ∀ d u q, q ≤ 2*u → 0 < -((-1 : ℤ)^d) *
      shell (fd (tent (2*d+2+q)) (2*d+2)) u u q)
    (hextra : ∀ d u q, q ≤ 2*u → 0 < -((-1 : ℤ)^d) *
      shell (fd (tent (2*d+2+q+1)) (2*d+2)) u u q)
    (k s r : ℕ) (hr : 0 < r) (hrk : r ≤ k) (hs : r ≤ 2*(s/2)) (hu : r+s ≤ 2*k+1) :
    shell (fd (tent s) r) (k-r) (k+1-r) (s-r) ≠ 0 := by
  let u := k-r
  let q := s-r
  have eq₂ : k+1-r = u+1 := by dsimp [u]; omega
  have hs' : s = r+q := by dsimp [q]; omega
  have hq : q ≤ 2*u+1 := by dsimp [q, u]; omega
  change shell _ u _ q ≠ 0
  rw [eq₂]
  by_cases he : r % 2 = 0
  · let d := r/2-1
    have er : r = 2*d+2 := by dsimp [d]; omega
    have ho : 0 ≤ -((-1 : ℤ)^d) * shell (fd (tent s) r) u u q := by
      by_cases hc : q ≤ 2*u
      · have hb := hbase d u q hc
        have es : s = 2*d+2+q := by omega
        rw [← es, ← er] at hb
        exact hb.le
      · rw [shell_zero_above _ _ _ (by omega), mul_zero]
    cases hq' : q with
    | zero =>
        rw [shell_extra_zero]
        have hb := hbase d u 0 (Nat.zero_le _)
        have es : s = r := by omega
        rw [Nat.add_zero, ← er] at hb
        intro hz
        rw [es] at hz
        rw [hz, mul_zero] at hb
        omega
    | succ b =>
        rw [shell_extra]
        have hb := hextra d u b (by omega)
        have es : s = 2*d+2+b+1 := by omega
        rw [← es, ← er] at hb
        rw [hq'] at ho
        intro hz
        have hp := add_pos_of_nonneg_of_pos ho hb
        rw [← mul_add, hz, mul_zero] at hp
        omega
  · have er : r = 2*(r/2)+1 := by omega
    have hp : (-1 : ℤ)^r = -1 := by
      conv_lhs => rw [er, pow_add, pow_mul]
      norm_num
    have hqpos : 0 < q := by omega
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
    rw [hb, shell_extra, shell_fd_odd_cancel s r u (b+1) (by omega) hp, zero_add]
    have hnext := hbase (r/2) u b (by omega)
    have e₁ : 2*(r/2)+2 = r+1 := by omega
    have e₂ : r+1+b = s := by omega
    rw [e₁, e₂, shell_fd_odd_extra s r u b (by omega) hp] at hnext
    intro hz
    rw [hz, mul_zero, mul_zero] at hnext
    omega
private theorem centerSign_monic_natDegree (d v : ℕ) :
    let P := (Polynomial.X - 1 : Polynomial ℤ)^d * (Polynomial.X + 1)^v
    P.Monic ∧ P.natDegree = d + v := by
  dsimp only
  have hm : (Polynomial.X - 1 : Polynomial ℤ).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_sub_C (1 : ℤ)
  have hp : (Polynomial.X + 1 : Polynomial ℤ).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_add_C (1 : ℤ)
  have hdm : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ℤ)
  have hdp : (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℤ)
  refine ⟨(hm.pow d).mul (hp.pow v), ?_⟩
  rw [(hm.pow d).natDegree_mul (hp.pow v), hm.natDegree_pow, hp.natDegree_pow,
    hdm, hdp, mul_one, mul_one]

theorem centerSign_eq_sum_sq (d v : ℕ) :
    (-1 : ℤ)^d * (((Polynomial.X - 1 : Polynomial ℤ)^(2*d) *
      (Polynomial.X + 1)^(2*v)).coeff (d+v)) =
    ∑ i ∈ Finset.range (d+v+1),
      (((Polynomial.X - 1 : Polynomial ℤ)^d * (Polynomial.X + 1)^v).coeff i)^2 := by
  let A : Polynomial ℤ := Polynomial.X - 1
  let B : Polynomial ℤ := Polynomial.X + 1
  let P := A^d * B^v
  have hPdegree : P.natDegree = d + v := (centerSign_monic_natDegree d v).2
  have hAdegree : A.natDegree = 1 := by
    simpa only [A, Polynomial.C_1] using Polynomial.natDegree_X_sub_C (1 : ℤ)
  have hBdegree : B.natDegree = 1 := by
    simpa only [B, Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℤ)
  have hA : A.reverse = Polynomial.C (-1 : ℤ) * A := by
    rw [Polynomial.reverse, hAdegree]
    simp only [A, Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_one,
      pow_one, Polynomial.C_neg, Polynomial.C_1]
    ring
  have hB : B.reverse = B := by
    rw [Polynomial.reverse, hBdegree]
    simp only [B, Polynomial.reflect_add, Polynomial.reflect_one_X, Polynomial.reflect_one, pow_one]
    exact add_comm _ _
  have hReversePow (Q : Polynomial ℤ) (n : ℕ) : (Q^n).reverse = Q.reverse^n := by
    induction n with
    | zero => simpa only [pow_zero, Polynomial.C_1] using Polynomial.reverse_C (1 : ℤ)
    | succ n ih => simp only [pow_succ, Polynomial.reverse_mul_of_domain, ih]
  have hPReverse : P.reverse = Polynomial.C ((-1 : ℤ)^d) * P := by
    dsimp only [P]
    rw [Polynomial.reverse_mul_of_domain, hReversePow A d, hReversePow B v, hA, hB,
      mul_pow, ← Polynomial.C_pow, mul_assoc]
  have hProduct : P * P.reverse = Polynomial.C ((-1 : ℤ)^d) * (A^(2*d) * B^(2*v)) := by
    rw [hPReverse]
    simp only [P, two_mul, pow_add]
    ac_rfl
  change (-1 : ℤ)^d * (A^(2*d) * B^(2*v)).coeff (d+v) =
    ∑ i ∈ Finset.range (d+v+1), P.coeff i ^ 2
  rw [← Polynomial.coeff_C_mul, ← hProduct, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ d+v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : d+v - (d+v-i) = i := by omega
  rw [Polynomial.coeff_reverse, hPdegree, Polynomial.revAt_le (Nat.sub_le (d+v) i),
    hsub, pow_two]

theorem centerSign (d v : ℕ) :
    0 < (-1 : ℤ)^d * (((Polynomial.X - 1 : Polynomial ℤ)^(2*d) *
      (Polynomial.X + 1)^(2*v)).coeff (d+v)) := by
  let P := (Polynomial.X - 1 : Polynomial ℤ)^d * (Polynomial.X + 1)^v
  have hP := centerSign_monic_natDegree d v
  have hlead : P.coeff (d+v) = 1 := by
    have hdegree : P.natDegree = d+v := hP.2
    have hmonic : P.Monic := hP.1
    rw [← hdegree, hmonic.coeff_natDegree]
  rw [centerSign_eq_sum_sq]
  change 0 < ∑ i ∈ Finset.range (d+v+1), P.coeff i ^ 2
  rw [Finset.sum_range_succ, hlead, one_pow]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range (d+v), P.coeff i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (P.coeff i)
  omega
private theorem shellAsAntidiagonal (f : ℕ → ℤ) (u v q : ℕ) :
    shell f u v q = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal q,
      (Nat.choose u p.1 : ℤ) * (Nat.choose v p.2 : ℤ) * f p.1 := by
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => (Nat.choose u p.1 : ℤ) * (Nat.choose v p.2 : ℤ) * f p.1) q).symm

private theorem shellAtZero (f : ℕ → ℤ) (u v : ℕ) : shell f u v 0 = f 0 := by
  simp [shell]

private theorem shellOverCapacity (f : ℕ → ℤ) (u v q : ℕ) (h : u+v < q) :
    shell f u v q = 0 := by
  rw [shellAsAntidiagonal]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hu : u < p.1
  · simp [Nat.choose_eq_zero_of_lt hu]
  · have hv : v < p.2 := by omega
    simp [Nat.choose_eq_zero_of_lt hv]

private theorem shellFirstPascal (f : ℕ → ℤ) (u v q : ℕ) :
    shell f (u+1) v (q+1) = shell f u v (q+1) + shell (fun a => f (a+1)) u v q := by
  simp only [shellAsAntidiagonal, Finset.Nat.sum_antidiagonal_succ (n := q),
    Nat.choose_zero_right, Nat.choose_succ_succ', Nat.cast_add, Nat.cast_one, one_mul, add_mul,
    Finset.sum_add_distrib] <;> ring

private theorem shellSecondPascal (f : ℕ → ℤ) (u v q : ℕ) :
    shell f u (v+1) (q+1) = shell f u v (q+1) + shell f u v q := by
  simp only [shellAsAntidiagonal, Finset.Nat.sum_antidiagonal_succ' (n := q),
    Nat.choose_zero_right, Nat.choose_succ_succ', Nat.cast_add, Nat.cast_one, mul_one,
    mul_add, add_mul, Finset.sum_add_distrib] <;> ring

private theorem shellAdd (f g : ℕ → ℤ) (u v q : ℕ) :
    shell (fun a => f a + g a) u v q = shell f u v q + shell g u v q := by
  simp only [shell, mul_add, Finset.sum_add_distrib]

private theorem shellScale (c : ℤ) (f : ℕ → ℤ) (u v q : ℕ) :
    shell (fun a => c * f a) u v q = c * shell f u v q := by
  unfold shell
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem shellCongrRange (f g : ℕ → ℤ) (u v q : ℕ)
    (h : ∀ a ≤ q, f a = g a) : shell f u v q = shell g u v q := by
  unfold shell
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [h a ha']

private theorem shellPairOne (f : ℕ → ℤ) (u : ℕ) :
    shell f (u+1) (u+1) 1 = shell f u u 1 + shell (fun a => f a + f (a+1)) u u 0 := by
  rw [shellSecondPascal (q := 0), shellFirstPascal (q := 0), shellAdd f (fun a => f (a+1))]
  simp only [shellAtZero]
  ring

private theorem shellPairTwo (f : ℕ → ℤ) (u q : ℕ) :
    shell f (u+1) (u+1) (q+2) = shell f u u (q+2) +
      shell (fun a => f a + f (a+1)) u u (q+1) + shell (fun a => f (a+1)) u u q := by
  rw [shellSecondPascal (q := q+1), shellFirstPascal (q := q+1),
    shellFirstPascal (q := q), shellAdd f (fun a => f (a+1))]
  ring

-- Extend coefficients by zero to negative indices, so a shift never truncates an index.
private def shellICoeff (P : Polynomial ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i then P.coeff i.toNat else 0

private theorem shellICoeff_one (i : ℤ) :
    shellICoeff 1 i = if i = 0 then 1 else 0 := by
  by_cases hi : 0 ≤ i
  · simp only [shellICoeff, if_pos hi, Polynomial.coeff_one, show i.toNat = 0 ↔ i = 0 by omega]
  · simp [shellICoeff, hi, show i ≠ 0 by omega]

private theorem shellICoeff_add (P Q : Polynomial ℤ) (i : ℤ) :
    shellICoeff (P + Q) i = shellICoeff P i + shellICoeff Q i := by
  by_cases hi : 0 ≤ i <;> simp [shellICoeff, hi, Polynomial.coeff_add]

private theorem shellICoeff_sub (P Q : Polynomial ℤ) (i : ℤ) :
    shellICoeff (P - Q) i = shellICoeff P i - shellICoeff Q i := by
  by_cases hi : 0 ≤ i <;> simp [shellICoeff, hi, Polynomial.coeff_sub]

private theorem shellICoeff_mul_X (P : Polynomial ℤ) (i : ℤ) :
    shellICoeff (P * Polynomial.X) i = shellICoeff P (i-1) := by
  by_cases hi : 0 < i
  · have hi' : 0 ≤ i := le_of_lt hi
    have hprev : 0 ≤ i-1 := by omega
    have hnat : i.toNat = (i-1).toNat + 1 := by omega
    simp only [shellICoeff, if_pos hi', if_pos hprev, hnat, Polynomial.coeff_mul_X]
  · by_cases hz : i = 0
    · subst i
      simp [shellICoeff, Polynomial.coeff_mul_X_zero]
    · have hi' : ¬ 0 ≤ i := by omega
      have hprev : ¬ 0 ≤ i-1 := by omega
      simp only [shellICoeff, if_neg hi', if_neg hprev]

private theorem shellICoeff_mul_X_add_one (P : Polynomial ℤ) (i : ℤ) :
    shellICoeff (P * (Polynomial.X + 1)) i = shellICoeff P i + shellICoeff P (i-1) := by
  rw [mul_add, mul_one, shellICoeff_add, shellICoeff_mul_X, add_comm]

private theorem shellICoeff_mul_X_sub_one (P : Polynomial ℤ) (i : ℤ) :
    shellICoeff (P * (Polynomial.X - 1)) i = shellICoeff P (i-1) - shellICoeff P i := by
  rw [mul_sub, mul_one, shellICoeff_sub, shellICoeff_mul_X]

private noncomputable def shellCenterPoly (d e : ℕ) : Polynomial ℤ :=
  (Polynomial.X - 1)^ (2*d) * (Polynomial.X + 1)^e

private theorem shellCenterPoly_succ (d e : ℕ) :
    shellCenterPoly d (e+1) = shellCenterPoly d e * (Polynomial.X+1) := by
  simp only [shellCenterPoly, pow_succ, mul_assoc]

private noncomputable def shellCentered (d u q e : ℕ) (i : ℤ) : ℤ :=
  shell (fun a => shellICoeff (shellCenterPoly d e) (i-(a:ℤ))) u u q

private theorem shellPlusCenterPoly (d e : ℕ) (i : ℤ) :
    (fun a : ℕ => shellICoeff (shellCenterPoly d e) (i-(a:ℤ)) +
      shellICoeff (shellCenterPoly d e) (i-((a+1:ℕ):ℤ))) =
    (fun a : ℕ => shellICoeff (shellCenterPoly d (e+1)) (i-(a:ℤ))) := by
  funext a
  rw [shellCenterPoly_succ, shellICoeff_mul_X_add_one,
    show i-((a+1:ℕ):ℤ) = i-(a:ℤ)-1 by omega]

private theorem shellShiftCenterPoly (d e : ℕ) (i : ℤ) :
    (fun a : ℕ => shellICoeff (shellCenterPoly d e) (i-((a+1:ℕ):ℤ))) =
    (fun a : ℕ => shellICoeff (shellCenterPoly d e) (i-1-(a:ℤ))) := by
  funext a
  rw [show i-((a+1:ℕ):ℤ) = i-1-(a:ℤ) by omega]

private theorem shellCenteredOne (d u e : ℕ) (i : ℤ) :
    shellCentered d (u+1) 1 e i = shellCentered d u 1 e i + shellCentered d u 0 (e+1) i := by
  unfold shellCentered
  rw [shellPairOne, shellPlusCenterPoly d e i]

private theorem shellCenteredTwo (d u q e : ℕ) (i : ℤ) :
    shellCentered d (u+1) (q+2) e i = shellCentered d u (q+2) e i +
      shellCentered d u (q+1) (e+1) i + shellCentered d u q e (i-1) := by
  unfold shellCentered
  rw [shellPairTwo, shellPlusCenterPoly d e i, shellShiftCenterPoly d e i]

private theorem shellCenteredPos
    (hCenter : ∀ d v : ℕ, 0 < (-1 : ℤ)^d *
      (((Polynomial.X - 1 : Polynomial ℤ)^(2*d) * (Polynomial.X + 1)^(2*v)).coeff (d+v)))
    (d u : ℕ) : ∀ q e : ℕ, ∀ i : ℤ, 2*i = 2*(d:ℤ)+(e:ℤ)+(q:ℤ) → q ≤ 2*u →
      0 < (-1 : ℤ)^d * shellCentered d u q e i := by
  have hz (w e : ℕ) (i : ℤ) (hi : 2*i = 2*(d:ℤ)+(e:ℤ)) :
      0 < (-1 : ℤ)^d * shellCentered d w 0 e i := by
    have he : e = 2*(e/2) := by omega
    let v : ℕ := e/2
    have hv : e = 2*v := he
    have hi' : i = ((d+v:ℕ):ℤ) := by omega
    rw [hv, hi']
    simpa only [shellCentered, shellAtZero, Nat.cast_zero, sub_zero, shellICoeff,
      if_pos (Int.ofNat_nonneg (d+v)), show ((d+v : ℕ) : ℤ).toNat = d+v from rfl,
      shellCenterPoly] using hCenter d v
  induction u with
  | zero =>
      intro q e i hi hq
      have hq' : q = 0 := by omega
      subst q
      exact hz 0 e i (by omega)
  | succ u ih =>
      intro q e i hi hq
      have hn (p b : ℕ) (j : ℤ) (hj : 2*j = 2*(d:ℤ)+(b:ℤ)+(p:ℤ)) :
          0 ≤ (-1 : ℤ)^d * shellCentered d u p b j := by
        by_cases hp : p ≤ 2*u
        · exact le_of_lt (ih p b j hj hp)
        · have hu : u+u < p := by omega
          rw [shellCentered, shellOverCapacity _ u u p hu, mul_zero]
      cases q with
      | zero => exact hz (u+1) e i (by omega)
      | succ q =>
          cases q with
          | zero =>
              rw [shellCenteredOne, mul_add]
              exact add_pos_of_nonneg_of_pos (hn 1 e i hi) (ih 0 (e+1) i (by omega) (by omega))
          | succ q =>
              rw [shellCenteredTwo, mul_add, mul_add]
              exact add_pos_of_nonneg_of_pos
                (add_nonneg (hn (q+2) e i hi) (hn (q+1) (e+1) i (by omega)))
                (ih q e (i-1) (by omega) (by omega))

private theorem shellTentValue (s a : ℕ) (h : a ≤ s) :
    tent s a = if 2*a ≤ s then (a:ℤ) else (s:ℤ)-(a:ℤ) := by
  unfold tent
  split
  · have hs : a ≤ s-a := by omega
    rw [min_eq_left hs]
  · have hs : s-a ≤ a := by omega
    rw [min_eq_right hs, Nat.cast_sub h]

private theorem shellTentSecond (t e a : ℕ) (he : e ≤ 1) (ha : a+2 ≤ 2*t+2+e) :
    fd (tent (2*t+2+e)) 2 a = -(2-(e:ℤ)) *
      shellICoeff ((Polynomial.X+1)^e) ((t:ℤ)+(e:ℤ)-(a:ℤ)) := by
  simp only [fd]
  rw [shellTentValue (2*t+2+e) (a+1+1) (by omega),
    shellTentValue (2*t+2+e) (a+1) (by omega), shellTentValue (2*t+2+e) a (by omega)]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simp only [pow_zero, shellICoeff_one, Nat.cast_zero, sub_zero, add_zero]
    split_ifs <;> omega
  · have hp (i : ℤ) : shellICoeff ((Polynomial.X+1 : Polynomial ℤ)^1) i =
        shellICoeff 1 i + shellICoeff 1 (i-1) := by
      simpa only [pow_one, one_mul] using shellICoeff_mul_X_add_one 1 i
    simp only [hp, shellICoeff_one, Nat.cast_one]
    split_ifs <;> omega

private theorem shellFdCoeff (s : ℕ) (P : Polynomial ℤ) (i c : ℤ)
    (h : ∀ a : ℕ, a+2 ≤ s → fd (tent s) 2 a = c * shellICoeff P (i-(a:ℤ)))
    (n : ℕ) : ∀ a : ℕ, a+n+2 ≤ s →
      fd (tent s) (n+2) a = c * shellICoeff (P * (Polynomial.X-1)^n) (i-(a:ℤ)) := by
  induction n with
  | zero => simpa only [zero_add, add_zero, pow_zero, mul_one] using h
  | succ n ih =>
      intro a ha
      change fd (tent s) (n+2) (a+1) - fd (tent s) (n+2) a = _
      rw [ih (a+1) (by omega), ih a (by omega), pow_succ, ← mul_assoc,
        shellICoeff_mul_X_sub_one, show i-((a+1:ℕ):ℤ) = i-(a:ℤ)-1 by omega]
      ring

private theorem shellTentCoeff (d q a : ℕ) (ha : a ≤ q) :
    fd (tent (2*d+2+q)) (2*d+2) a = -(2-((q%2:ℕ):ℤ)) *
      shellICoeff (shellCenterPoly d (q%2)) ((d:ℤ)+((q/2:ℕ):ℤ)+((q%2:ℕ):ℤ)-(a:ℤ)) := by
  have hs : 2*d+2+q = 2*(d+q/2)+2+q%2 := by omega
  have hseed (b : ℕ) (hb : b+2 ≤ 2*d+2+q) :
      fd (tent (2*d+2+q)) 2 b = -(2-((q%2:ℕ):ℤ)) *
        shellICoeff ((Polynomial.X+1)^(q%2)) ((d:ℤ)+((q/2:ℕ):ℤ)+((q%2:ℕ):ℤ)-(b:ℤ)) := by
    simpa only [hs, Nat.cast_add] using shellTentSecond (d+q/2) (q%2) b (by omega) (by omega)
  unfold shellCenterPoly
  rw [mul_comm ((Polynomial.X-1 : Polynomial ℤ)^(2*d))]
  exact shellFdCoeff _ _ _ _ hseed (2*d) a (by omega)

theorem evenShellSign
    (hCenter : ∀ d v : ℕ, 0 < (-1 : ℤ)^d *
      (((Polynomial.X - 1 : Polynomial ℤ)^(2*d) * (Polynomial.X + 1)^(2*v)).coeff (d+v)))
    (d u q : ℕ) (hq : q ≤ 2*u) :
    0 < -((-1 : ℤ)^d) * shell (fd (tent (2*d+2+q)) (2*d+2)) u u q := by
  let e := q%2
  let i : ℤ := (d:ℤ)+((q/2:ℕ):ℤ)+(e:ℤ)
  let c : ℤ := 2-(e:ℤ)
  have hrep : shell (fd (tent (2*d+2+q)) (2*d+2)) u u q = -c * shellCentered d u q e i := by
    rw [shellCentered, ← shellScale]
    exact shellCongrRange _ _ _ _ _ (shellTentCoeff d q)
  have hi : 2*i = 2*(d:ℤ)+(e:ℤ)+(q:ℤ) := by dsimp [i, e]; omega
  have hc : 0 < c := by dsimp [c, e]; omega
  rw [hrep, show -((-1:ℤ)^d) * (-c * shellCentered d u q e i) =
    c * ((-1:ℤ)^d * shellCentered d u q e i) by ring]
  exact mul_pos hc (shellCenteredPos hCenter d u q e i hi hq)

theorem evenShellExtraSign
    (hCenter : ∀ d v : ℕ, 0 < (-1 : ℤ)^d *
      (((Polynomial.X - 1 : Polynomial ℤ)^(2*d) * (Polynomial.X + 1)^(2*v)).coeff (d+v)))
    (d u q : ℕ) (hq : q ≤ 2*u) :
    0 < -((-1 : ℤ)^d) * shell (fd (tent (2*d+2+q+1)) (2*d+2)) u u q := by
  let Q := q+1
  let e := Q%2
  let i : ℤ := (d:ℤ)+((Q/2:ℕ):ℤ)+(e:ℤ)
  let c : ℤ := 2-(e:ℤ)
  let f := fd (tent (2*d+2+Q)) (2*d+2)
  change 0 < -((-1:ℤ)^d) * shell f u u q
  have hf (a : ℕ) (ha : a ≤ Q) :
      f a = -c * shellICoeff (shellCenterPoly d e) (i-(a:ℤ)) := shellTentCoeff d Q a ha
  have hrep : shell (fun a => f a + f (a+1)) u u q =
      -c * shellCentered d u q (e+1) i := by
    rw [shellCentered, ← shellScale]
    apply shellCongrRange
    intro a ha
    rw [hf a (by dsimp [Q]; omega), hf (a+1) (by dsimp [Q]; omega), shellCenterPoly_succ,
      shellICoeff_mul_X_add_one, show i-((a+1:ℕ):ℤ) = i-(a:ℤ)-1 by omega]
    ring
  have hSym : shell (fun a => f (a+1)) u u q = shell f u u q := by
    rw [← shell_reflect f u q]
    apply shellCongrRange
    intro a ha
    have hr := fd_reflect (2*d+2+Q) (2*d+2) (a+1) (by dsimp [Q]; omega)
    have hp : (-1:ℤ)^(2*d+2) = 1 := by
      rw [show 2*d+2 = 2*(d+1) by omega, pow_mul]
      norm_num
    rw [show 2*d+2+Q-(2*d+2)-(a+1) = q-a by dsimp [Q]; omega, hp, one_mul] at hr
    exact hr.symm
  have hDouble : shell (fun a => f a + f (a+1)) u u q = 2 * shell f u u q := by
    rw [shellAdd, hSym]
    ring
  have hi : 2*i = 2*(d:ℤ)+((e+1:ℕ):ℤ)+(q:ℤ) := by dsimp [i, e, Q]; omega
  have hc : 0 < c := by dsimp [c, e, Q]; omega
  have hPos : 0 < -((-1:ℤ)^d) * shell (fun a => f a + f (a+1)) u u q := by
    rw [hrep, show -((-1:ℤ)^d) * (-c * shellCentered d u q (e+1) i) =
      c * ((-1:ℤ)^d * shellCentered d u q (e+1) i) by ring]
    exact mul_pos hc (shellCenteredPos hCenter d u q (e+1) i hi hq)
  rw [hDouble, show -((-1:ℤ)^d) * (2 * shell f u u q) =
    2 * (-((-1:ℤ)^d) * shell f u u q) by ring] at hPos
  omega
section Layer
variable {β : Type}

theorem kz_load {K : ℕ} (A : Finset β) (T : β → Finset (Fin K)) (S : Finset (Fin K))
    (hS : S.card = s) : kz A T (fun _ => 1) (tent s) S = (load T A S : ℤ) := by
  subst s
  simp [kz, tent, load]

theorem kz_inc {K : ℕ} (A : Finset β) (T : β → Finset (Fin K)) (R : Finset (Fin K))
    (hR : R.card = r) : kz A T (fun _ => 1) (hit r) R = ((A.filter (fun j => R ⊆ T j)).card : ℤ) := by
  unfold kz
  simp_rw [one_mul, hit_eq R _ hR]
  rw [← Finset.sum_filter]; simp

theorem complement_load {K : ℕ} (A : Finset β) (T : β → Finset (Fin K))
    {k s : ℕ} (hT : ∀ j ∈ A, (T j).card = k) (S : Finset (Fin K)) :
    kz A T (fun _ => 1) (tent s) S = kz A T (fun _ => 1) (fun a => tent s (k-a)) Sᶜ := by
  unfold kz
  apply Finset.sum_congr rfl
  intro j hj
  have e : Sᶜ ∩ T j = T j \ S := by ext x; simp; tauto
  have hc := Finset.card_sdiff_add_card_inter (T j) S
  rw [hT j hj, Finset.inter_comm (T j) S] at hc
  have eq : k-(T j \ S).card = (S ∩ T j).card := by omega
  simp only [e, eq]

theorem layerDesign
    (hcoef : ∀ k s r : ℕ, 0 < r → r ≤ k → r ≤ 2*(s/2) → r+s ≤ 2*k+1 →
      shell (fd (tent s) r) (k-r) (k+1-r) (s-r) ≠ 0)
    (k s : ℕ) (hs : s ≤ 2*k+1) (A : Finset β) (T : β → Finset (Fin (2*k+1)))
    (hTk : ∀ j ∈ A, (T j).card = k) :
    let t := min (2*(s/2)) (2*k+1-s)
    (∀ S R : Finset (Fin (2*k+1)), S.card = s → R.card = s → load T A S = load T A R) ↔
      ∀ S R : Finset (Fin (2*k+1)), S.card = t → R.card = t →
        (A.filter (fun j => S ⊆ T j)).card = (A.filter (fun j => R ⊆ T j)).card := by
  intro t
  let U : Finset (Fin (2*k+1)) := Finset.univ
  have hU : U.card = 2*k+1 := by simp [U]
  have hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k := fun j hj => ⟨Finset.subset_univ _, hTk j hj⟩
  have hmem {R : Finset (Fin (2*k+1))} {r : ℕ} : R ∈ U.powersetCard r ↔ R.card = r := by simp [U]
  have hta : t ≤ 2*(s/2) := min_le_left ..
  have htb : t ≤ 2*k+1-s := min_le_right ..
  have htk : t ≤ k := by omega
  have hts : t ≤ s := by omega
  have htv : t+s ≤ U.card := by omega
  constructor
  · intro h S R hS hR
    have h0 : uniOn U s (kz A T (fun _ => 1) (tent s)) := fun Q hQ V hV => by
      rw [kz_load A T Q (hmem.mp hQ), kz_load A T V (hmem.mp hV), h Q V (hmem.mp hQ) (hmem.mp hV)]
    have h1 := sliceDesignForward U A T (fun _ => 1) (tent s) t s k hU hT htk hts htv
      (fun i hp hi => hcoef k s i hp (by omega) (by omega) (by omega)) h0
    have h2 := h1 S (hmem.mpr hS) R (hmem.mpr hR)
    rw [kz_inc A T S hS, kz_inc A T R hR] at h2
    exact_mod_cast h2
  · intro h S R hS hR
    have hi : uniOn U t (kz A T (fun _ => 1) (hit t)) := fun Q hQ V hV => by
      rw [kz_inc A T Q (hmem.mp hQ), kz_inc A T V (hmem.mp hV),
        h Q V (hmem.mp hQ) (hmem.mp hV)]
    have h0 : kz A T (fun _ => 1) (tent s) S = kz A T (fun _ => 1) (tent s) R := by
      by_cases hb : 2*k+1-s ≤ 2*(s/2)
      · have ht : t = 2*k+1-s := min_eq_right hb
        have hc (Q : Finset (Fin (2*k+1))) (hQ : Q.card = s) : Qᶜ ∈ U.powersetCard t := by
          rw [hmem, Finset.card_compl, Fintype.card_fin, hQ, ht]
        have hpo : ∀ a, a ≤ t-t → fd (fun a => tent s (k-a)) t a = fd (fun a => tent s (k-a)) t 0 := by
          intro a ha
          have ea : a=0 := by omega
          rw [ea]
        have hu := sliceDesignReverse U A T (fun _ => 1) (fun a => tent s (k-a)) t t k hU hT
          htk le_rfl (by omega) hpo hi
        rw [complement_load A T hTk S, complement_load A T hTk R]
        exact hu _ (hc S hS) _ (hc R hR)
      · have he : t = 2*(s/2) := min_eq_left (by omega)
        have hpo : ∀ a, a ≤ s-t → fd (tent s) t a = fd (tent s) t 0 := by
          intro a ha
          by_cases ea : a=0
          · rw [ea]
          · have es : a = s-t-0 := by omega
            have hp : (-1 : ℤ)^t = 1 := by rw [he, pow_mul]; norm_num
            rw [es, fd_reflect s t 0 (by omega), hp, one_mul]
        exact sliceDesignReverse U A T (fun _ => 1) (tent s) t s k hU hT htk hts htv hpo hi
          S (hmem.mpr hS) R (hmem.mpr hR)
    rw [kz_load A T S hS, kz_load A T R hR] at h0
    exact_mod_cast h0

end Layer

theorem load_compl {β : Type} {K : ℕ} (A : Finset β) (T : β → Finset (Fin K))
    (T' : β → Finset (Fin K)) (hT : ∀ j ∈ A, T' j = T j ∨ T' j = (T j)ᶜ)
    (S : Finset (Fin K)) : load T' A S = load T A S := by
  unfold load
  apply Finset.sum_congr rfl
  intro j hj
  rcases hT j hj with h | h
  · rw [h]
  · rw [h]
    have e : S ∩ (T j)ᶜ = S \ T j := by ext x; simp
    rw [e]
    have hc := Finset.card_sdiff_add_card_inter S (T j)
    have e₁ : S.card-(S ∩ T j).card = (S \ T j).card := by omega
    have e₂ : S.card-(S \ T j).card = (S ∩ T j).card := by omega
    rw [e₁, e₂, min_comm]
private def avgMoment (a b s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (s+1), min t (s-t) * Nat.choose a t * Nat.choose b (s-t)

-- Pascal separates samples omitting the moved element from those containing it.
private theorem avgMoment_succ_left (a b r : ℕ) :
    avgMoment (a+1) b (r+1) = avgMoment a b (r+1) +
      ∑ t ∈ Finset.range (r+1), min (t+1) (r-t) * (a.choose t * b.choose (r-t)) := by
  unfold avgMoment
  rw [Finset.sum_range_succ' _ (r+1), Finset.sum_range_succ' _ (r+1)]
  simp only [Nat.zero_min, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [show r+1-(t+1) = r-t by omega, Nat.choose_succ_succ']
  ring

private theorem avgMoment_succ_right (a b r : ℕ) :
    avgMoment a (b+1) (r+1) = avgMoment a b (r+1) +
      ∑ t ∈ Finset.range (r+1), min t (r-t+1) * (a.choose t * b.choose (r-t)) := by
  unfold avgMoment
  rw [Finset.sum_range_succ _ (r+1), Finset.sum_range_succ _ (r+1)]
  simp only [Nat.sub_self, Nat.min_zero, zero_mul, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have htr := Finset.mem_range.mp ht
  rw [show r+1-t = r-t+1 by omega, Nat.choose_succ_succ']
  ring

-- Of the two reflected counts, the one with fewer minority elements is heavier.
private theorem avgChooseCross {a b t u : ℕ} (hab : a < b) (htu : t < u)
    (ht : t ≤ a) (hu : u ≤ b) :
    a.choose u * b.choose t < a.choose t * b.choose u := by
  have htu' : t ≤ u := htu.le
  have hd : u-t = (u-t-1)+1 := by omega
  have hb : b-t = (b-t-1)+1 := by omega
  have hchoose : (a-t).choose (u-t) < (b-t).choose (u-t) := by
    conv_rhs => rw [hb, hd, Nat.choose_succ_succ']
    have hp : 0 < (b-t-1).choose (u-t-1) := Nat.choose_pos (by omega)
    have hm := Nat.choose_le_choose (u-t) (show a-t ≤ b-t-1 by omega)
    rw [← hd]
    omega
  have hp : 0 < a.choose t * b.choose t :=
    Nat.mul_pos (Nat.choose_pos ht) (Nat.choose_pos (by omega))
  apply Nat.lt_of_mul_lt_mul_right (a := u.choose t)
  calc
    a.choose u * b.choose t * u.choose t =
        (a.choose u * u.choose t) * b.choose t := by ac_rfl
    _ = a.choose t * b.choose t * (a-t).choose (u-t) := by
      rw [Nat.choose_mul htu']; ac_rfl
    _ < a.choose t * b.choose t * (b-t).choose (u-t) :=
      Nat.mul_lt_mul_of_pos_left hchoose hp
    _ = a.choose t * (b.choose u * u.choose t) := by
      rw [Nat.choose_mul htu']; ac_rfl
    _ = a.choose t * b.choose u * u.choose t := by ac_rfl

private theorem avgMoment_step (a b r : ℕ) (hab : a < b) (hr : 0 < r)
    (hr' : r ≤ a+b) : avgMoment a (b+1) (r+1) < avgMoment (a+1) b (r+1) := by
  let w : ℕ → ℕ := fun t => a.choose t * b.choose (r-t)
  let f : ℕ → ℕ := fun t => min t (r-t+1) * w t
  let g : ℕ → ℕ := fun t => min (t+1) (r-t) * w t
  have pair (t : ℕ) (ht : t < r-t) :
      f t + f (r-t) + w t = (g t + g (r-t)) + w (r-t) := by
    let u := r-t
    have htu : t+1 ≤ u := by dsimp [u]; omega
    have hut : r-u = t := by dsimp [u]; omega
    have ht' : t ≤ u+1 := by omega
    change min t (u+1) * w t + min u (r-u+1) * w u + w t =
      min (t+1) u * w t + min (u+1) (r-u) * w u + w u
    rw [hut, min_eq_left ht', min_eq_right htu, min_eq_left htu, min_eq_right ht']
    simp only [Nat.add_mul, one_mul]
    ac_rfl
  have heavy (t : ℕ) (ht : t < r-t) (hta : t ≤ a) (htb : r-t ≤ b) :
      w (r-t) < w t := by
    dsimp [w]
    rw [Nat.sub_sub_self (show t ≤ r by omega)]
    exact avgChooseCross hab ht hta htb
  have low (t : ℕ) (ht : t ≤ r-t) : f t + f (r-t) ≤ g t + g (r-t) := by
    rcases eq_or_lt_of_le ht with he | hl
    · have hfg : f t = g t := by
        dsimp [f, g]
        rw [← he, min_eq_left (Nat.le_succ t), min_eq_right (Nat.le_succ t)]
      rw [← he, hfg]
    · have hw : w (r-t) ≤ w t := by
        by_cases hta : t ≤ a
        · by_cases htb : r-t ≤ b
          · exact (heavy t hl hta htb).le
          · simp only [w, Nat.choose_eq_zero_of_lt (show a < r-t by omega), zero_mul, zero_le]
        · simp only [w, Nat.choose_eq_zero_of_lt (show a < r-t by omega), zero_mul, zero_le]
      have hp := pair t hl
      omega
  have pointwise (t : ℕ) (ht : t ∈ Finset.range (r+1)) :
      f t + f (r-t) ≤ g t + g (r-t) := by
    by_cases hl : t ≤ r-t
    · exact low t hl
    · have htr := Finset.mem_range.mp ht
      have he := Nat.sub_sub_self (show t ≤ r by omega)
      have hm := low (r-t) (by rw [he]; omega)
      rw [he, add_comm (f (r-t)), add_comm (g (r-t))] at hm
      exact hm
  have strict : ∃ t ∈ Finset.range (r+1), f t + f (r-t) < g t + g (r-t) := by
    let t := r-b
    have ht : t < r-t := by dsimp [t]; omega
    refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    have hw := heavy t ht (by dsimp [t]; omega) (by dsimp [t]; omega)
    have hp := pair t ht
    omega
  have hsum := Finset.sum_lt_sum pointwise strict
  have href (p : ℕ → ℕ) :
      (∑ t ∈ Finset.range (r+1), p (r-t)) = ∑ t ∈ Finset.range (r+1), p t := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect p (r+1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, href f, href g] at hsum
  have hfg : (∑ t ∈ Finset.range (r+1), f t) < ∑ t ∈ Finset.range (r+1), g t := by
    omega
  rw [avgMoment_succ_right, avgMoment_succ_left]
  exact Nat.add_lt_add_left hfg _

private theorem avgMoment_bounds (k a s : ℕ) (ha : a ≤ k) (hs : 2 ≤ s)
    (hsk : s ≤ 2*k+1) :
    avgMoment a (2*k+1-a) s ≤ avgMoment k (k+1) s ∧
      (a < k → avgMoment a (2*k+1-a) s < avgMoment k (k+1) s) := by
  have step (c : ℕ) (hc : c < k) :
      avgMoment c (2*k+1-c) s < avgMoment (c+1) (2*k+1-(c+1)) s := by
    have h := avgMoment_step c (2*k-c) (s-1) (by omega) (by omega) (by omega)
    rwa [show 2*k-c+1 = 2*k+1-c by omega, show s-1+1 = s by omega,
      show 2*k-c = 2*k+1-(c+1) by omega] at h
  have go (d : ℕ) : ∀ c, c+d = k → avgMoment c (2*k+1-c) s ≤ avgMoment k (k+1) s := by
    induction d with
    | zero =>
        intro c hc
        have he : c = k := by omega
        rw [he, show 2*k+1-k = k+1 by omega]
    | succ d ih =>
        intro c hc
        exact (step c (by omega)).le.trans (ih (c+1) (by omega))
  exact ⟨go (k-a) a (by omega), fun h => (step a h).trans_le (go (k-(a+1)) (a+1) (by omega))⟩

private theorem avgLoadTotal (k : ℕ) {β : Type} (A : Finset β)
    (T : β → Finset (Fin (2*k+1))) (s : ℕ) :
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1))), load T A S =
      ∑ j ∈ A, avgMoment (T j).card (2*k+1-(T j).card) s := by
  classical
  unfold load
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have e : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1))),
      min (S ∩ T j).card (S.card - (S ∩ T j).card) =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1))),
        min (S ∩ T j).card (s - (S ∩ T j).card) :=
    Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
  have c : ((Finset.univ : Finset (Fin (2*k+1))) \ T j).card = 2*k+1-(T j).card := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  rw [e, sumCnt _ (T j) s (fun t => min t (s-t)), Finset.univ_inter, c, avgMoment]
  exact Finset.sum_congr rfl (fun t _ => by ring)

private theorem avgLoadComparison (k : ℕ) {β : Type} (A : Finset β)
    (T : β → Finset (Fin (2*k+1))) (hT : ∀ j ∈ A, (T j).card ≤ k) (s : ℕ)
    (hs : 2 ≤ s) (hsk : s ≤ 2*k+1) :
    let P := Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1)))
    (∑ S ∈ P, load T A S) ≤ num A.card k s ∧
      ((∑ S ∈ P, load T A S) = num A.card k s ↔ ∀ j ∈ A, (T j).card = k) := by
  dsimp only
  have hn : (∑ _j ∈ A, avgMoment k (k+1) s) = num A.card k s :=
    Finset.sum_const_nat (fun _ _ => rfl)
  rw [avgLoadTotal, ← hn]
  have hm (j : β) (hj : j ∈ A) := avgMoment_bounds k (T j).card s (hT j hj) hs hsk
  refine ⟨Finset.sum_le_sum (fun j hj => (hm j hj).1), ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun j hj => (hm j hj).1)]
  constructor
  · intro he j hj
    by_contra hne
    exact (Nat.ne_of_lt ((hm j hj).2 (by have := hT j hj; omega))) (he j hj)
  · intro he j hj
    rw [he j hj, show 2*k+1-k = k+1 by omega]

theorem averageUpper (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k+1)))
    (hT : ∀ j ∈ A, (T j).card ≤ k) (s D : ℕ) (hs : 2 ≤ s) (hsk : s ≤ 2*k+1)
    (hD : ∀ S : Finset (Fin (2*k+1)), S.card = s → D ≤ load T A S) :
    D * Nat.choose (2*k+1) s ≤ num A.card k s := by
  have h1 : (∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1))), D) ≤
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1))), load T A S :=
    Finset.sum_le_sum (fun S hS => hD S (Finset.mem_powersetCard.mp hS).2)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at h1
  exact h1.trans (avgLoadComparison k A T hT s hs hsk).1

theorem averageSharp (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k+1)))
    (hT : ∀ j ∈ A, (T j).card ≤ k) (s : ℕ) (hs : 2 ≤ s) (hsk : s ≤ 2*k+1) :
    (∃ D, (∀ S : Finset (Fin (2*k+1)), S.card = s → D ≤ load T A S) ∧
      D * Nat.choose (2*k+1) s = num A.card k s) ↔
    (∀ j ∈ A, (T j).card = k) ∧
      (∀ S U : Finset (Fin (2*k+1)), S.card = s → U.card = s → load T A S = load T A U) := by
  classical
  let P := Finset.powersetCard s (Finset.univ : Finset (Fin (2*k+1)))
  have cardP : P.card = Nat.choose (2*k+1) s := by
    simp [P, Finset.card_powersetCard]
  have tot : (∑ S ∈ P, load T A S) ≤ num A.card k s ∧
      ((∑ S ∈ P, load T A S) = num A.card k s ↔ ∀ j ∈ A, (T j).card = k) :=
    avgLoadComparison k A T hT s hs hsk
  constructor
  · rintro ⟨D, hD, eq⟩
    have hpt (S : Finset (Fin (2*k+1))) (hS : S ∈ P) : D ≤ load T A S :=
      hD S (Finset.mem_powersetCard.mp hS).2
    have hconst : (∑ _S ∈ P, D) = num A.card k s := by
      rw [Finset.sum_const, cardP, smul_eq_mul, mul_comm, eq]
    have hsum : (∑ _S ∈ P, D) = ∑ S ∈ P, load T A S :=
      le_antisymm (Finset.sum_le_sum hpt) (by rw [hconst]; exact tot.1)
    have key := (Finset.sum_eq_sum_iff_of_le hpt).mp hsum
    refine ⟨tot.2.mp (hsum.symm.trans hconst), ?_⟩
    intro S U hS hU
    rw [← key S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩),
      ← key U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩)]
  · rintro ⟨hbal, h⟩
    obtain ⟨S0, hS0⟩ : P.Nonempty := by
      apply Finset.powersetCard_nonempty.mpr
      rw [Finset.card_univ, Fintype.card_fin]; exact hsk
    have c0 := (Finset.mem_powersetCard.mp hS0).2
    refine ⟨load T A S0, fun S hS => (h S0 S c0 hS).le, ?_⟩
    rw [← tot.2.mpr hbal, ← cardP, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun S hS => h S0 S c0 (Finset.mem_powersetCard.mp hS).2)
-- Uniform fiber construction adapted from lean/PEqualNP/Outside/L_meta_60349.lean
-- at 31ee423395ed809627a9146acb8e935f58dfbf98.
theorem at_fibres {β γ : Type} [DecidableEq γ] (A : Finset β) (R : Finset γ) (m : ℕ)
    (hA : A.card = m * R.card) (d : γ) :
    ∃ f : β → γ, (∀ j ∈ A, f j ∈ R) ∧ ∀ r ∈ R, (A.filter (fun j => f j = r)).card = m := by
  let e : {x // x ∈ A} ≃ Fin m × {x // x ∈ R} :=
    Fintype.equivOfCardEq (by simp [hA])
  let f : β → γ := fun j => if h : j ∈ A then ((e ⟨j,h⟩).2 : γ) else d
  have hf : ∀ j (h : j ∈ A), f j = ((e ⟨j,h⟩).2 : γ) := fun j h => dif_pos h
  refine ⟨f, ?_, ?_⟩
  · intro j hj; rw [hf j hj]; exact (e ⟨j,hj⟩).2.2
  · intro r hr
    let slot : Fin m ↪ β := ⟨fun a => (e.symm (a,⟨r,hr⟩)).1, fun a b h => by
      have := e.symm.injective (Subtype.ext h); simpa using this⟩
    have eq : A.filter (fun j => f j = r) = Finset.univ.map slot := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj, h⟩
        rw [hf j hj] at h
        refine ⟨(e ⟨j,hj⟩).1, ?_⟩
        show (e.symm ((e ⟨j,hj⟩).1, ⟨r,hr⟩)).1 = j
        have e2 : ((e ⟨j,hj⟩).1, (⟨r,hr⟩ : {x // x ∈ R})) = e ⟨j,hj⟩ :=
          Prod.ext rfl (Subtype.ext h.symm)
        rw [e2]; simp
      · rintro ⟨a, rfl⟩
        refine ⟨(e.symm (a,⟨r,hr⟩)).2, ?_⟩
        show f (e.symm (a,⟨r,hr⟩)).1 = r
        rw [hf _ (e.symm (a,⟨r,hr⟩)).2]
        show ((e (e.symm (a,⟨r,hr⟩))).2 : γ) = r
        simp
    rw [eq]; simp
theorem periodDvd (k : ℕ) {β : Type} (A : Finset β)
    (T : β → Finset (Fin (2*k+1)))
    (hT : ∀ j ∈ A, (T j).card = k)
    (hEq : ∀ R Q : Finset (Fin (2*k+1)), R.card = k → Q.card = k →
      (A.filter (fun j => T j = R)).card = (A.filter (fun j => T j = Q)).card) :
    Nat.choose (2*k+1) k ∣ A.card := by
  classical
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin (2*k+1)))
  have hk : k ≤ (Finset.univ : Finset (Fin (2*k+1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨Q, _, hQ⟩ := Finset.exists_subset_card_eq hk
  have hm : ∀ j ∈ A, T j ∈ P := fun j hj =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT j hj⟩
  refine ⟨(A.filter (fun j => T j = Q)).card, ?_⟩
  calc
    A.card = ∑ R ∈ P, (A.filter (fun j => T j = R)).card :=
      Finset.card_eq_sum_card_fiberwise hm
    _ = ∑ _R ∈ P, (A.filter (fun j => T j = Q)).card :=
      Finset.sum_congr rfl (fun R hR => hEq R Q (Finset.mem_powersetCard.mp hR).2 hQ)
    _ = Nat.choose (2*k+1) k * (A.filter (fun j => T j = Q)).card := by
      simp [P, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

theorem periodConstruct (k : ℕ) {β : Type} (A : Finset β)
    (h : Nat.choose (2*k+1) k ∣ A.card) :
    ∃ T : β → Finset (Fin (2*k+1)), (∀ j ∈ A, (T j).card = k) ∧
      ∀ (s : ℕ) (S U : Finset (Fin (2*k+1))), S.card = s → U.card = s →
        load T A S = load T A U := by
  classical
  let W : Finset (Fin (2*k+1)) := Finset.univ
  let P := Finset.powersetCard k W
  obtain ⟨m, hm⟩ := h
  have hA : A.card = m * P.card := by
    simpa [P, W, Finset.card_powersetCard, Nat.mul_comm] using hm
  obtain ⟨T, hmap, hcount⟩ := at_fibres A P m hA ∅
  have hload (S : Finset (Fin (2*k+1))) : load T A S =
      m * ∑ R ∈ P, min (R ∩ S).card (S.card - (R ∩ S).card) := by
    unfold load
    rw [← Finset.sum_fiberwise_of_maps_to (g := T) (t := P) hmap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro R hR
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [(Finset.mem_filter.mp hj).2, Finset.inter_comm S R] :
      ∀ j ∈ A.filter (fun j => T j = R),
        min (S ∩ T j).card (S.card - (S ∩ T j).card) =
          min (R ∩ S).card (S.card - (R ∩ S).card))]
    rw [Finset.sum_const, hcount R hR, smul_eq_mul]
  have hformula (S : Finset (Fin (2*k+1))) : load T A S =
      m * ∑ t ∈ Finset.range (k+1),
        Nat.choose S.card t * Nat.choose (2*k+1-S.card) (k-t) * min t (S.card-t) := by
    rw [hload S, show P = Finset.powersetCard k W from rfl,
      sumCnt W S k (fun t => min t (S.card-t))]
    simp [W, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  refine ⟨T, fun j hj => (Finset.mem_powersetCard.mp (hmap j hj)).2, ?_⟩
  intro s S U hS hU
  rw [hformula S, hformula U, hS, hU]

theorem periodNotPower (k a : ℕ) (hk : 0 < k) :
    ¬ Nat.choose (2*k+1) k ∣ 2^a := by
  intro hd
  have hodd : Odd (2*k+1) := ⟨k, rfl⟩
  have hcop : Nat.Coprime (2*k+1) ((2*k+1).choose k) :=
    (hodd.coprime_two_right.pow_right a).of_dvd_right hd
  have hmul : (2*k+1) ∣ (2*k+1).choose k * (k+1) := by
    have he := Nat.choose_mul_succ_eq (2*k) k
    rw [show 2*k+1-k = k+1 by omega] at he
    exact ⟨(2*k).choose k, by rw [← he, Nat.mul_comm]⟩
  have hle := Nat.le_of_dvd (by omega : 0 < k+1) (hcop.dvd_of_dvd_mul_left hmul)
  omega
end PEqualNP.Outside.L_meta_60353
open PEqualNP.Outside.L_meta_60353 PEqualNP.GraphSeedSamples in
theorem PEqualNP.Outside.L_meta_60353 :
∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ (k : Nat) (A : Finset (Fin P)), 0 < k →
        let K := 2*k+1
        let allowed := fun C : Fin K → Finset (Fin P) => ∀ i, C i ⊆ A
        let low := fun (C : Fin K → Finset (Fin P)) (j : Fin P) =>
          Finset.univ.filter (fun i : Fin K => j ∈ C i)
        let small := fun (C : Fin K → Finset (Fin P)) (j : Fin P) =>
          if (low C j).card ≤ k then low C j else Finset.univ \ low C j
        let inc := fun (C : Fin K → Finset (Fin P)) (T : Finset (Fin K)) =>
          (A.filter (fun j => T ⊆ small C j)).card
        let works := fun (C : Fin K → Finset (Fin P)) (s D : Nat) =>
          ∀ S : Finset (Fin K), S.card = s → valid D (fun x => (S.filter (fun i => x ∈ block (C i))).card)
        let num := fun s : Nat => A.card * (Finset.range (s+1)).sum
          (fun j => min j (s-j) * Nat.choose k j * Nat.choose (k+1) (s-j))
        let sharp := fun (C : Fin K → Finset (Fin P)) (s : Nat) =>
          ∃ D : Nat, works C s D ∧ D * Nat.choose K s = num s
        let allSharp := fun C : Fin K → Finset (Fin P) =>
          allowed C ∧ ∀ s : Nat, 2 ≤ s → s ≤ K → sharp C s
        (∀ (C : Fin K → Finset (Fin P)) (s : Nat), allowed C → 2 ≤ s → s ≤ K →
          let t := min (2*(s/2)) (K-s)
          (∀ D : Nat, works C s D → D * Nat.choose K s ≤ num s) ∧
          (sharp C s ↔ (∀ j ∈ A, (small C j).card = k) ∧
            ∀ T U : Finset (Fin K), T.card = t → U.card = t → inc C T = inc C U)) ∧
        ((∃ C : Fin K → Finset (Fin P), allSharp C) ↔ Nat.choose K k ∣ A.card) ∧
        (A = Finset.univ → ¬ ∃ C : Fin K → Finset (Fin P), allSharp C)
:= by
  classical
  intro n
  intro W' bit' neg' raw' need' keeps' valid' b P row lo hi block' k A hk K allowed low small inc works num' sharp allSharp
  have hkeeps (A' : Finset (G.W n)) : keeps' A' ↔ ∀ S p, G.Has A' S p ↔ S = Finset.univ := by
    unfold keeps'
    apply forall_congr'; intro S
    apply forall_congr'; intro p
    refine iff_congr ?_ ?_
    · dsimp only [W', bit', neg', raw', need']
      generalize hl : Finset.toList _ = actual
      have eneg (i : Fin n) (x : G.W n) (h : Decidable (i∈x)) : (!(@decide (i∈x) h))=inv i x := by
        by_cases hit : i∈x <;> simp [hit,inv]
      have eb (i : Fin n) (h : ∀ x : G.W n,Decidable (i∈x)) : (fun x => @decide (i∈x) (h x))=bit i := by
        funext x; apply Bool.eq_iff_iff.mpr; simp [bit]
      have bt (i : Fin n) : bit i=(fun x : G.W n => G.truth (i∈x)) := by
        funext x; simp only [bit,G.sameTruth]
      have eq : actual=G.L S := by
        rw [←hl]
        unfold G.L
        congr 1
        ext f
        simp only [bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_image,Finset.image_empty,
          Finset.notMem_empty,or_false,Finset.mem_univ,true_and,eneg,eb]
        simp only [bt,G.sameTruth]
      rw [eq]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, eneg]
      rfl
    · constructor
      · rintro ⟨h, _⟩; exact Finset.eq_univ_iff_forall.mpr h
      · rintro rfl; exact ⟨fun i => Finset.mem_univ i, by simp⟩
  have hworks (C : Fin K → Finset (Fin P)) (hCA : ∀ i, C i ⊆ A) (T : Fin P → Finset (Fin K))
      (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (s D : ℕ) :
      works C s D ↔ ∀ S : Finset (Fin K), S.card = s → D ≤ load T A S := by
    unfold works
    apply forall_congr'; intro S
    apply imp_congr_right; intro _
    rw [← G.validWt b row C A hCA T hT S D]
    unfold valid'
    apply forall_congr'; intro lost
    apply imp_congr_right; intro _
    rw [hkeeps]
    have hw : ∀ x : G.W n, (G.chooseF (fun i => x ∈ block' (C i)) S).card = G.wt b row C S x := by
      intro x
      unfold G.wt
      apply congrArg Finset.card
      apply congrArg (fun Q => G.chooseF Q S)
      funext i
      apply propext
      simp only [W', block', lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ,
        true_and, G.sameInsert]
      exact G.memBlock b row (C i) x
    simp only [G.normFilter, hw]
    exact Iff.rfl
  have hlows (C : Fin K → Finset (Fin P)) (j : Fin P) (i : Fin K) :
      i ∈ low C j ↔ j ∈ C i := by simp [low]
  have hsmallCompl (C : Fin K → Finset (Fin P)) (j : Fin P) (h : ¬ (low C j).card ≤ k) :
      small C j = (low C j)ᶜ := by
    ext i
    simp [small, h, Finset.mem_sdiff]
  have hsmall (C : Fin K → Finset (Fin P)) (j : Fin P) :
      small C j = low C j ∨ small C j = (low C j)ᶜ := by
    by_cases h : (low C j).card ≤ k
    · left; simp [small, h]
    · exact Or.inr (hsmallCompl C j h)
  have hbound (C : Fin K → Finset (Fin P)) (j : Fin P) : (small C j).card ≤ k := by
    by_cases h : (low C j).card ≤ k
    · simpa [small, h] using h
    · have e := hsmallCompl C j h
      rw [e, Finset.card_compl, Fintype.card_fin]
      change 2*k+1-(low C j).card ≤ k
      omega
  have hworks' (C : Fin K → Finset (Fin P)) (hCA : allowed C) (s D : ℕ) :
      works C s D ↔ ∀ S : Finset (Fin K), S.card = s → D ≤ load (small C) A S := by
    rw [hworks C hCA (low C) (fun j _ i => hlows C j i)]
    simp only [load_compl A (low C) (small C) (fun j _ => hsmall C j)]
  have hsharp (C : Fin K → Finset (Fin P)) (s : ℕ) (hCA : allowed C) (hs : 2 ≤ s) (hsK : s ≤ K) :
      sharp C s ↔ (∀ j ∈ A, (small C j).card = k) ∧
        ∀ S U : Finset (Fin K), S.card = min (2*(s/2)) (K-s) →
          U.card = min (2*(s/2)) (K-s) → inc C S = inc C U := by
    unfold sharp
    simp only [hworks' C hCA]
    change _ ↔ _
    rw [show num' s = num A.card k s from rfl, averageSharp k A (small C) (fun j _ => hbound C j) s hs hsK]
    refine and_congr_right fun hb => ?_
    have hc := layerDesign (coefficient_of_even (evenShellSign centerSign)
      (evenShellExtraSign centerSign)) k s hsK A (small C) hb
    simpa only [inc, G.normFilter] using hc
  have hperiod : (∃ C : Fin K → Finset (Fin P), allSharp C) ↔ Nat.choose K k ∣ A.card := by
    constructor
    · rintro ⟨C, hCA, hall⟩
      let s := k + k % 2
      have hs : 2 ≤ s := by dsimp [s]; omega
      have hsK : s ≤ K := by dsimp [s, K]; omega
      have ht : min (2*(s/2)) (K-s) = k := by
        have he : 2*(s/2) = s := by dsimp [s]; omega
        rw [he]
        change min s (2*k+1-s) = k
        dsimp [s]
        have hm : k % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h : k % 2 = 0
        · rw [h, Nat.add_zero, min_eq_left (by omega)]
        · have h1 : k % 2 = 1 := by omega
          rw [h1, show 2*k+1-(k+1)=k by omega, min_eq_right (by omega)]
      obtain ⟨hb, hi⟩ := (hsharp C s hCA hs hsK).mp (hall s hs hsK)
      rw [ht] at hi
      apply periodDvd k A (small C) hb
      intro R Q hR hQ
      have ident (B : Finset (Fin K)) (hB : B.card = k) :
          inc C B = (A.filter (fun j => small C j = B)).card := by
        unfold inc
        apply congrArg Finset.card
        ext j
        simp only [Finset.mem_filter]
        refine and_congr_right fun hj => ⟨?_, ?_⟩
        · intro hh
          exact (Finset.eq_of_subset_of_card_le hh (by rw [hb j hj, hB])).symm
        · rintro rfl
          exact Finset.Subset.rfl
      rw [← ident R hR, ← ident Q hQ]
      exact hi R Q hR hQ
    · intro hp
      obtain ⟨T, ht, const⟩ := periodConstruct k A hp
      let C : Fin K → Finset (Fin P) := fun i => G.chooseF (fun j => i ∈ T j) A
      have hCA : allowed C := by
        intro i j hj
        simp only [C, G.chooseF, Finset.mem_filter] at hj
        exact hj.1
      have eLow (j : Fin P) (hj : j ∈ A) : low C j = T j := by
        ext i
        rw [hlows]
        simp [C, G.chooseF, hj]
      have eSmall (j : Fin P) (hj : j ∈ A) : small C j = T j := by
        have h : (low C j).card ≤ k := by rw [eLow j hj, ht j hj]
        unfold small
        rw [if_pos h, eLow j hj]
      refine ⟨C, hCA, ?_⟩
      intro s hs hsK
      have eLoad (S : Finset (Fin K)) : load (small C) A S = load T A S := by
        unfold load
        exact Finset.sum_congr rfl fun j hj => by rw [eSmall j hj]
      unfold sharp
      simp only [hworks' C hCA]
      rw [show num' s = num A.card k s from rfl, averageSharp k A (small C) (fun j _ => hbound C j) s hs hsK]
      refine ⟨fun j hj => by rw [eSmall j hj, ht j hj], ?_⟩
      intro S U hS hU
      rw [eLoad S, eLoad U]
      exact const s S U hS hU
  refine ⟨?_, hperiod, ?_⟩
  · intro C s hCA hs hsK
    refine ⟨?_, hsharp C s hCA hs hsK⟩
    intro D hD
    exact averageUpper k A (small C) (fun j _ => hbound C j) s D hs hsK ((hworks' C hCA s D).mp hD)
  · intro hA h
    have hd := hperiod.mp h
    rw [hA, Finset.card_univ, Fintype.card_fin] at hd
    exact periodNotPower k (n-1) hk hd
