import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60348
open scoped BigOperators Classical

noncomputable def load {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  ∑ j ∈ A, min (S ∩ T j).card (S.card - (S ∩ T j).card)

def num (a k s : ℕ) : ℕ :=
  a * (Finset.range (s+1)).sum (fun j => min j (s-j) * Nat.choose k j * Nat.choose k (s-j))

noncomputable def agr {β : Type} {K : ℕ} (T : β → Finset (Fin K)) (A : Finset β) (S : Finset (Fin K)) : ℕ :=
  (A.filter (fun j => S ⊆ T j ∨ Disjoint S (T j))).card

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

theorem total (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (s : ℕ) :
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), load T A S = num A.card k s := by
  unfold load num
  rw [Finset.sum_comm]
  apply Finset.sum_const_nat
  intro j hj
  have e1 : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))),
      min (S ∩ T j).card (S.card - (S ∩ T j).card) =
      ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))),
        min (S ∩ T j).card (s - (S ∩ T j).card) :=
    Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2])
  have c1 : ((Finset.univ : Finset (Fin (2*k))) ∩ T j).card = k := by rw [Finset.univ_inter, hT j hj]
  have c2 : ((Finset.univ : Finset (Fin (2*k))) \ T j).card = k := by
    rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hT j hj]; omega
  rw [e1, sumCnt _ (T j) s (fun t => min t (s - t)), c1, c2]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem sharpIff (k : ℕ) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (s : ℕ) (hs : s ≤ 2*k) :
    (∃ D, (∀ S : Finset (Fin (2*k)), S.card = s → D ≤ load T A S) ∧
      D * Nat.choose (2*k) s = num A.card k s) ↔
    ∀ S U : Finset (Fin (2*k)), S.card = s → U.card = s → load T A S = load T A U := by
  have tot := total k A T hT s
  have cardP : (Finset.powersetCard s (Finset.univ : Finset (Fin (2*k)))).card = Nat.choose (2*k) s := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨D, hD, eq⟩
    have key : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin (2*k))), D = load T A S := by
      apply (Finset.sum_eq_sum_iff_of_le (fun S hS => hD S (Finset.mem_powersetCard.mp hS).2)).mp
      rw [tot, Finset.sum_const, cardP, smul_eq_mul, ← eq, mul_comm]
    intro S U hS hU
    rw [← key S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩),
      ← key U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩)]
  · intro h
    obtain ⟨S0, hS0⟩ : (Finset.powersetCard s (Finset.univ : Finset (Fin (2*k)))).Nonempty := by
      apply Finset.powersetCard_nonempty.mpr
      rw [Finset.card_univ, Fintype.card_fin]; exact hs
    have c0 := (Finset.mem_powersetCard.mp hS0).2
    refine ⟨load T A S0, fun S hS => (h S0 S c0 hS).le, ?_⟩
    rw [← tot, ← cardP, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun S hS => h S0 S c0 (Finset.mem_powersetCard.mp hS).2)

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
theorem agreeEq (C : Fin K → Finset (Fin P)) (A : Finset (Fin P)) (T : Fin P → Finset (Fin K))
    (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) :
    (chooseF (fun j => (∀ i ∈ S, j ∈ C i) ∨ (∀ i ∈ S, j ∉ C i)) A).card = agr T A S := by
  unfold agr chooseF
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter]
  refine and_congr_right fun hj => ?_
  rw [Finset.subset_iff, Finset.disjoint_left]
  simp only [hT j hj]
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

open scoped BigOperators Classical
variable {α β : Type} [DecidableEq α]

theorem balancedSliceForward (U : Finset α) (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (f : ℕ → ℤ) (r s k : ℕ) (hU : U.card = 2*k)
    (hT : ∀ j ∈ A, T j ⊆ U ∧ (T j).card = k)
    (hrk : r ≤ k) (hrs : r ≤ s) (hrv : r+s ≤ U.card)
    (hcoef : ∀ i, 0 < i → i ≤ r → shell (fd f i) (k-i) (k-i) (s-i) ≠ 0)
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
      have hV : V.card = 2*k := by dsimp [V]; rw [erased_card hx hy hxy, hU]; omega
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
          have hn : V.card-k = k := by omega
          simpa [hn, fd, g] using h₁
        exact (mul_eq_zero.mp e.symm).resolve_right hc
      have hco : ∀ i, 0 < i → i ≤ r → shell (fd g i) (k-i) (k-i) (s-i) ≠ 0 := by
        intro i hip hir
        have h₁ := hcoef (i+1) (by omega) (by omega)
        have e₁ : k+1-(i+1) = k-i := by omega
        have e₃ : s+1-(i+1) = s-i := by omega
        rw [e₁, e₃] at h₁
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

theorem balancedSliceReverse (U : Finset α) (A : Finset β) (T : β → Finset α) (w : β → ℤ)
    (f : ℕ → ℤ) (r s k : ℕ) (hU : U.card = 2*k)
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
      have hV : V.card = 2*k := by dsimp [V]; rw [erased_card hx hy hxy, hU]; omega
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

def boosted (s a : ℕ) : ℤ := tent s a + hit s a - hit 0 a

theorem fdBoost (s i a : ℕ) :
    fd (boosted s) i a = fd (tent s) i a + fd (hit s) i a - fd (hit 0) i a := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih => simp only [fd, ih]; ring

theorem fdUpper (s i a : ℕ) (h : a+i ≤ s) :
    fd (hit s) i a = hit (s-i) a := by
  induction i generalizing a with
  | zero => simp [fd]
  | succ i ih =>
    change fd (hit s) i (a+1) - fd (hit s) i a = _
    rw [ih (a+1) (by omega), ih a (by omega)]
    have hn : a ≠ s-i := by omega
    have he : a+1 = s-i ↔ a = s-(i+1) := by omega
    simp [hit, hn, he]

theorem fdLower (i a : ℕ) :
    fd (hit 0) i a = (-1:ℤ)^i * hit 0 a := by
  induction i generalizing a with
  | zero => simp [fd]
  | succ i ih =>
    change fd (hit 0) i (a+1) - fd (hit 0) i a = _
    rw [ih, ih, pow_succ]
    simp only [hit, Nat.succ_ne_zero, if_false, mul_zero]
    ring

theorem shellBoost (s i u q : ℕ) (he : i+q=s) :
    shell (fd (boosted s) i) u u q =
      shell (fd (tent s) i) u u q + (1-(-1:ℤ)^i)*(u.choose q : ℤ) := by
  have hlo : shell (hit 0) u u q = (u.choose q : ℤ) := by
    unfold shell
    simp [hit, mul_ite]
  have hup := shell_hit u u q
  rw [← hup, show (1-(-1:ℤ)^i) * shell (hit q) u u q =
    shell (hit q) u u q - (-1:ℤ)^i * shell (hit 0) u u q by rw [hlo, hup]; ring]
  unfold shell
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ≤ q := by simpa using (Finset.mem_range.mp ha)
  rw [fdBoost, fdUpper _ _ _ (by omega), fdLower, show s-i=q by omega]
  ring

theorem coefficients (k s i : ℕ) (hs : s ≤ k) (hi : 0 < i) (his : i ≤ s) :
    shell (fd (boosted s) i) (k-i) (k-i) (s-i) ≠ 0 := by
  let q := s-i
  let u := k-i
  change shell _ u u q ≠ 0
  have he : i+q=s := by dsimp [q]; omega
  have hqu : q ≤ u := Nat.sub_le_sub_right hs i
  rw [shellBoost _ _ _ _ he]
  rcases Nat.even_or_odd i with ⟨d, hd⟩ | ⟨d, hd⟩
  · have hd' : i = 2*(d-1)+2 := by omega
    have hp : (-1:ℤ)^i=1 := by rw [show i=2*d by omega, pow_mul]; norm_num
    simp only [hp, sub_self, zero_mul, add_zero]
    have h := evenShellSign centerSign (d-1) u q (by omega)
    rw [← hd', he] at h
    intro hz
    rw [hz, mul_zero] at h
    omega
  · have hp : (-1:ℤ)^i = -1 := by
      rw [show i=2*d+1 by omega, pow_succ, pow_mul]; norm_num
    rw [shell_fd_odd_cancel _ _ _ _ he hp, hp]
    have hc : (0:ℤ) < u.choose q := by exact_mod_cast Nat.choose_pos hqu
    omega

section Pairs
variable {K : ℕ} {β : Type}

def doubled (A : Finset β) := A ×ˢ (Finset.univ : Finset Bool)
def side (T : β → Finset (Fin K)) (p : β × Bool) := if p.2 then (T p.1)ᶜ else T p.1

theorem pairedSum (A : Finset β) (T : β → Finset (Fin K)) (S : Finset (Fin K)) (f : ℕ → ℤ) :
    kz (doubled A) (side T) (fun _ => 1) f S =
      ∑ j ∈ A, (f (S ∩ T j).card + f (S ∩ (T j)ᶜ).card) := by
  classical
  simp [kz, doubled, side, Finset.sum_product, add_comm]

theorem pairLoads (A : Finset β) (T : β → Finset (Fin K)) (S : Finset (Fin K))
    (hS : S.card=s) :
    kz (doubled A) (side T) (fun _ => 1) (boosted s) S =
      2*(load T A S : ℤ) ∧
    kz (doubled A) (side T) (fun _ => 1) (tent s) S =
      2*(load T A S : ℤ) := by
  subst s
  rw [pairedSum, pairedSum]
  simp only [load, Nat.cast_sum, Finset.mul_sum]
  have hc (j : β) : (S ∩ (T j)ᶜ).card + (S ∩ T j).card = S.card := by
    rw [← Finset.sdiff_eq_inter_compl]
    exact Finset.card_sdiff_add_card_inter _ _
  constructor <;> apply Finset.sum_congr rfl <;> intro j hj <;>
    have h := hc j
  · unfold boosted tent hit
    split_ifs <;> omega
  · unfold tent
    omega

theorem pairAgreement (A : Finset β) (T : β → Finset (Fin K)) (R : Finset (Fin K))
    (hR : R.card=r) (hr : r ≠ 0) :
    kz (doubled A) (side T) (fun _ => 1) (hit r) R = (agr T A R : ℤ) := by
  classical
  rw [pairedSum]
  unfold agr
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hit_eq R _ hR, Finset.subset_compl_iff_disjoint_right]
  have hnot : ¬(R ⊆ T j ∧ Disjoint R (T j)) := by
    rintro ⟨hsub, hdis⟩
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    exact Finset.disjoint_left.mp hdis hx (hsub hx)
  split_ifs <;> simp_all

theorem incidenceUniform (A : Finset β) (T : β → Finset (Fin K)) (r : ℕ) :
    uniOn Finset.univ r (kz (doubled A) (side T) (fun _ => 1) (hit r)) ↔
    ∀ S R : Finset (Fin K), S.card = r → R.card = r → agr T A S = agr T A R := by
  by_cases hr : r=0
  · subst r
    constructor
    · intro _ S R hS hR
      rw [Finset.card_eq_zero.mp hS, Finset.card_eq_zero.mp hR]
    · intro _ S hS R hR
      rw [Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hS).2,
        Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hR).2]
  · constructor
    · intro h S R hS hR
      have e := h S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩) R
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hR⟩)
      rw [pairAgreement A T S hS hr, pairAgreement A T R hR hr] at e
      exact_mod_cast e
    · intro h S hS R hR
      have cs := (Finset.mem_powersetCard.mp hS).2
      have cr := (Finset.mem_powersetCard.mp hR).2
      rw [pairAgreement A T S cs hr, pairAgreement A T R cr hr, h S R cs cr]

end Pairs

section Complement
theorem loadComplement (k d : ℕ) (hk : d ≤ k) {β : Type} (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) (S : Finset (Fin (2*k))) (hS : S.card = d) :
    load T A Sᶜ = A.card * (k-d) + load T A S := by
  unfold load
  rw [show A.card * (k-d) = ∑ _j ∈ A, (k-d) by rw [Finset.sum_const, smul_eq_mul], ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have c1 : Sᶜ.card = 2*k - d := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have c2 : (Sᶜ ∩ T j).card + (S ∩ T j).card = k := by
    have h := Finset.card_sdiff_add_card_inter (T j) S
    rw [Finset.sdiff_eq_inter_compl, Finset.inter_comm (T j) Sᶜ, Finset.inter_comm (T j) S, hT j hj] at h
    exact h
  have c3 : (S ∩ T j).card ≤ d := hS ▸ Finset.card_le_card Finset.inter_subset_left
  rw [c1, hS]; omega

theorem smallLayer (k s : ℕ) (hs : s ≤ k) (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) :
    let r := 2*(s/2)
    (∀ S R, S.card=s → R.card=s → load T A S = load T A R) ↔
    ∀ S R, S.card=r → R.card=r → agr T A S = agr T A R := by
  intro r
  rw [← incidenceUniform]
  have hU : (Finset.univ : Finset (Fin (2*k))).card = 2*k := by simp
  have hB : ∀ j ∈ doubled A, side T j ⊆ Finset.univ ∧ (side T j).card = k := by
    rintro ⟨j,b⟩ hj
    have h := hT j (Finset.mem_product.mp hj).1
    refine ⟨Finset.subset_univ _, ?_⟩
    cases b <;> simp [side, h, Finset.card_compl] <;> omega
  have hrs : r ≤ s := by dsimp [r]; omega
  constructor
  · intro h
    apply balancedSliceForward _ _ _ _ (boosted s) r s k hU hB (by omega) hrs (by omega)
    · intro i hi hir
      exact coefficients k s i hs hi (by omega)
    · intro S hS R hR
      have cs := (Finset.mem_powersetCard.mp hS).2
      have cr := (Finset.mem_powersetCard.mp hR).2
      rw [(pairLoads A T S cs).1, (pairLoads A T R cr).1, h S R cs cr]
  · intro hi S R cs cr
    have hp : ∀ a, a ≤ s-r → fd (tent s) r a = fd (tent s) r 0 := by
      intro a ha
      by_cases hz : a=0
      · rw [hz]
      · have e : a=s-r-0 := by dsimp [r] at *; omega
        have hp : (-1:ℤ)^r = 1 := by dsimp [r]; rw [pow_mul]; norm_num
        rw [e, fd_reflect s r 0 (by omega), hp, one_mul]
    have u := balancedSliceReverse _ _ _ _ (tent s) r s k hU hB (by omega) hrs (by omega) hp hi
    have e := u S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cs⟩) R
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cr⟩)
    rw [(pairLoads A T S cs).2, (pairLoads A T R cr).2] at e
    omega

theorem allLayers (k s : ℕ) (hs : s ≤ 2*k) (A : Finset β) (T : β → Finset (Fin (2*k)))
    (hT : ∀ j ∈ A, (T j).card = k) :
    let r := 2*(min s (2*k-s)/2)
    (∀ S R, S.card=s → R.card=s → load T A S = load T A R) ↔
    ∀ S R, S.card=r → R.card=r → agr T A S = agr T A R := by
  dsimp only
  by_cases hsk : s ≤ k
  · rw [min_eq_left (by omega : s ≤ 2*k-s)]
    exact smallLayer k s hsk A T hT
  · let d := 2*k-s
    have hd : d ≤ k := by dsimp [d]; omega
    have small := smallLayer k d hd A T hT
    dsimp only at small
    rw [min_eq_right (by omega : 2*k-s ≤ s), ← small]
    have comp (S : Finset (Fin (2*k))) : Sᶜ.card = 2*k-S.card := by simp [Finset.card_compl]
    constructor
    · intro h S R cs cr
      have e := h Sᶜ Rᶜ (by rw [comp,cs]; dsimp [d]; omega) (by rw [comp,cr]; dsimp [d]; omega)
      rw [loadComplement k d hd A T hT S cs, loadComplement k d hd A T hT R cr] at e
      omega
    · intro h S R cs cr
      have ds : Sᶜ.card = d := by rw [comp, cs]
      have dr : Rᶜ.card = d := by rw [comp, cr]
      have e := h Sᶜ Rᶜ ds dr
      have es := loadComplement k d hd A T hT Sᶜ ds
      have er := loadComplement k d hd A T hT Rᶜ dr
      rw [compl_compl] at es er
      omega

end Complement
end PEqualNP.Outside.L_meta_60348
open PEqualNP.Outside.L_meta_60348 PEqualNP.GraphSeedSamples in
theorem PEqualNP.Outside.L_meta_60348 : (∀ n : Nat,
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
        let K := 2*k
        let balanced := fun C : Fin K → Finset (Fin P) =>
          (∀ i, C i ⊆ A) ∧ ∀ j ∈ A, (Finset.univ.filter (fun i : Fin K => j ∈ C i)).card = k
        let works := fun (C : Fin K → Finset (Fin P)) (s D : Nat) =>
          ∀ S : Finset (Fin K), S.card = s → valid D (fun x => (S.filter (fun i => x ∈ block (C i))).card)
        let num := fun s : Nat => A.card * (Finset.range (s+1)).sum
          (fun j => min j (s-j) * Nat.choose k j * Nat.choose k (s-j))
        let sharp := fun (C : Fin K → Finset (Fin P)) (s : Nat) =>
          ∃ D : Nat, works C s D ∧ D * Nat.choose K s = num s
        let agree := fun (C : Fin K → Finset (Fin P)) (T : Finset (Fin K)) =>
          (A.filter (fun j => (∀ i ∈ T, j ∈ C i) ∨ (∀ i ∈ T, j ∉ C i))).card
        ∀ (C : Fin K → Finset (Fin P)) (s : Nat), balanced C → s ≤ K →
          let t := 2*(min s (K-s)/2)
          sharp C s ↔ ∀ T U : Finset (Fin K), T.card = t → U.card = t → agree C T = agree C U) := by
  classical
  intro n
  intro W' bit' neg' raw' need' keeps' valid' b P row lo hi block' k A hk K balanced works num' sharp agree C s hbal hs t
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
  have hagree (C : Fin K → Finset (Fin P)) (T : Fin P → Finset (Fin K))
      (hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i) (S : Finset (Fin K)) : agree C S = agr T A S := by
    rw [← G.agreeEq C A T hT S]
    simp only [agree, G.normFilter]
  obtain ⟨hCA, hcnt⟩ := hbal
  let T : Fin P → Finset (Fin K) := fun j => G.chooseF (fun i : Fin K => j ∈ C i) Finset.univ
  have hT : ∀ j ∈ A, ∀ i, i ∈ T j ↔ j ∈ C i := by
    intro j _ i; simp [T, G.chooseF]
  have hTk : ∀ j ∈ A, (T j).card = k := by
    intro j hj; have := hcnt j hj; simpa only [G.normFilter] using this
  simp only [hagree C T hT]
  exact (exists_congr fun D => and_congr (hworks C hCA T hT s D) Iff.rfl).trans
    ((sharpIff k A T hTk s hs).trans (allLayers k s hs A T hTk))
