import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60464.Aux
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GraphSeedSamples
open Classical
noncomputable section
variable {n : Nat}
abbrev Wd (n : Nat) := Finset (Fin n)
def needs (n : Nat) : Finset (Test n) := Finset.univ.image inv
def wiresIn (S : Wd n) := (bank ∅ S).toList
def fits0 (A : Finset (Wd n)) (S : Wd n) (p : Nat) :=
  let L := wiresIn S
  ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧ C.output < L.length+C.size ∧
    C.size ≤ p ∧ ∀ f ∈ needs n, ∃ t < L.length+C.size, ∀ x ∈ A,
      (C.wires (L.map (fun g => g x))).getD t false = f x
def keeps0 (A : Finset (Wd n)) := ∀ S p, fits0 A S p ↔ (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
def pairs (A : Finset (Wd n)) := ∀ i : Fin n, ∃ x ∈ A, i ∉ x ∧ insert i x ∈ A

theorem unbounded (A : Finset (Wd n)) (S : Wd n) :
    (∃ p, fits0 A S p) ↔ fits A (wiresIn S) (needs n) := by
  constructor
  · rintro ⟨p,C,hm,hr,ho,_,w⟩; exact ⟨C,hm,hr,ho,w⟩
  · rintro ⟨C,hm,hr,ho,w⟩;exact ⟨C.size,C,hm,hr,ho,le_rfl,w⟩

theorem noCost (A : Finset (Wd n)) (p : Nat) : fits0 A Finset.univ p := by
  let S : Wd n := Finset.univ
  let L := wiresIn S
  have known : needs n ⊆ bank ∅ S := fun f hf => Finset.mem_union_right _ hf
  have pos : 0 < L.length := by
    apply List.length_pos_of_mem (a := (fun _ : Wd n => false))
    simp [L,wiresIn,bank]
  let C : Circuit := ⟨[],0⟩
  refine ⟨C,by simp [C,Monotone2],by simp [C,NestedCover.ReadsBack],?_,by simp [C,Circuit.size],?_⟩
  · change 0 < L.length+0;omega
  · intro f hf
    have mem : f ∈ L := Finset.mem_toList.mpr (known hf)
    obtain ⟨j,lt,ej⟩ := List.mem_iff_getElem.mp mem
    refine ⟨j,by change j < L.length+0;omega,?_⟩
    intro x _
    change (L.map (fun g => g x)).getD j false = f x
    rw [List.getD_eq_getElem _ _ (by simpa using lt : j < (L.map (fun g => g x)).length)]
    simp [ej]

theorem keep_unbounded (A : Finset (Wd n)) : keeps0 A ↔
    ∀ S, fits A (wiresIn S) (needs n) ↔ ∀ i : Fin n, ∃ j∈S, id j=i := by
  constructor
  · intro K S
    rw [← unbounded]
    constructor
    · rintro ⟨p,h⟩; exact fun i => ⟨i,((K S p).mp h).1 i,rfl⟩
    · intro cover
      have full : S=Finset.univ := Finset.eq_univ_of_forall (fun i => by
        obtain ⟨j,h,e⟩ := cover i;exact e ▸ h)
      subst S;exact ⟨0,noCost A 0⟩
  · intro K S p
    constructor
    · intro fit
      have cv := (K S).mp ((unbounded _ _).mp ⟨p,fit⟩)
      have full : S=Finset.univ := Finset.eq_univ_of_forall (fun i => by
        obtain ⟨j,h,e⟩ := cv i;exact e ▸ h)
      subst S;simp
    · rintro ⟨all,_⟩
      rw [Finset.eq_univ_of_forall all]
      exact noCost A p

theorem keep_pairs (A : Finset (Wd n)) : keeps0 A ↔ pairs A := by
  have cls : ∀ V : Wd n, (∀ e ∈ (∅ : Finset (Fin n × Fin n)), e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i j : Fin n, id i=id j → (i∈V ↔ j∈V) := by simp
  have h := (GraphSeedSamples.criterion n n ∅ id Function.surjective_id cls (needs n)
    (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i))).1 A
  change preserves A ∅ id (needs n) ↔ tested A id at h
  rw [keep_unbounded]
  change preserves A ∅ id (needs n) ↔ _
  have block (j : Fin n) : (Finset.univ.filter fun i => id i=j) = {j} := by ext i; simp
  simpa only [tested,GraphSeedSamples.block,block,Finset.disjoint_singleton_right,Finset.union_singleton,pairs] using h

end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n : Nat}

def lows0 (i : Fin n) := Finset.univ.filter fun x : Wd n => i ∉ x
def overlap0 (i : Fin n) (w : Wd n → Nat) :=
  (lows0 i).sum fun x => min (w x) (w (insert i x))
def valid0 (D : Nat) (w : Wd n → Nat) := ∀ l : Wd n → Nat, (∑ x,l x)<D →
  keeps0 (Finset.univ.filter fun x => l x < w x)

theorem low_mem {i : Fin n} {x : Wd n} : x ∈ lows0 i ↔ i ∉ x := by simp [lows0]

def pick (i : Fin n) (f : Wd n → Bool) (x : Wd n) := if f x then x else insert i x

theorem erase_pick (i : Fin n) (f) (x : Wd n) (hx : x ∈ lows0 i) : (pick i f x).erase i = x := by
  have h := low_mem.mp hx
  by_cases e : f x <;> simp [pick,e,h,Finset.erase_eq_of_notMem]

theorem pick_inj (i : Fin n) (f) : Set.InjOn (pick i f) ↑(lows0 i) := by
  intro x hx y hy eq
  exact (erase_pick i f x hx).symm.trans ((congrArg (fun z : Wd n => z.erase i) eq).trans (erase_pick i f y hy))

theorem lossCriterion (D : Nat) (w : Wd n → Nat) : valid0 D w ↔ ∀ i, D ≤ overlap0 i w := by
  constructor
  · intro valid i
    by_contra! cheap
    let sel := fun x : Wd n => decide (w x ≤ w (insert i x))
    let Z := (lows0 i).image (pick i sel)
    let l := fun x : Wd n => if x ∈ Z then w x else 0
    have bill : (∑ x,l x) = overlap0 i w := by
      calc
        _ = Z.sum w := by simp [l,← Finset.sum_filter]
        _ = (lows0 i).sum (fun x => w (pick i sel x)) := Finset.sum_image (pick_inj i sel)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : w x ≤ w (insert i x) <;> simp [pick,sel,h,Nat.min_def]
    obtain ⟨x,hx,lo,hp⟩ := (keep_pairs _).mp (valid l (bill.trans_lt cheap)) i
    have picked : pick i sel x ∈ Z := Finset.mem_image_of_mem _ (low_mem.mpr lo)
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hp).2
    by_cases q : sel x
    · have inZ : x ∈ Z := by simpa [pick,q] using picked
      simp [l,inZ] at a
    · have inZ : insert i x ∈ Z := by simpa [pick,q] using picked
      simp [l,inZ] at b
  · intro bound l small
    apply (keep_pairs _).mpr
    intro i
    by_contra! none
    let sel := fun x : Wd n => decide (w x ≤ l x)
    have pay (x) (hx : x ∈ lows0 i) : min (w x) (w (insert i x)) ≤ l (pick i sel x) := by
      by_cases h : w x ≤ l x
      · simpa [pick,sel,h] using (min_le_left (w x) (w (insert i x))).trans h
      · have live : x ∈ Finset.univ.filter (fun x => l x < w x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_of_not_ge h⟩
        have dead := none x live (low_mem.mp hx)
        have hp : w (insert i x) ≤ l (insert i x) := by simpa using dead
        simpa [pick,sel,h] using (min_le_right (w x) (w (insert i x))).trans hp
    have b : overlap0 i w ≤ ∑ x,l x := by
      calc
        _ ≤ (lows0 i).sum (fun x => l (pick i sel x)) := Finset.sum_le_sum pay
        _ = ((lows0 i).image (pick i sel)).sum l := (Finset.sum_image (pick_inj i sel)).symm
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    exact (Nat.not_le_of_gt small) ((bound i).trans b)

end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n : Nat}
def flip (i : Fin n) (x : Wd n) := if i ∈ x then x.erase i else insert i x

theorem flip_mem (i j : Fin n) (x : Wd n) : j ∈ flip i x ↔ if j=i then j ∉ x else j ∈ x := by
  by_cases h : i ∈ x <;> by_cases e : j=i <;> simp [flip,h,e,Finset.mem_erase] <;> subst j <;> simp_all

theorem flip_twice (i : Fin n) (x : Wd n) : flip i (flip i x) = x := by
  ext j;by_cases e : j=i <;> simp [flip_mem,e]

theorem flip_comm (i j : Fin n) (x : Wd n) : flip i (flip j x) = flip j (flip i x) := by
  by_cases h : i = j
  · subst j; rfl
  ext k
  by_cases p : k=i
  · subst k; simp [flip_mem,h,Ne.symm h]
  by_cases q : k=j
  · subst k; simp [flip_mem,h,Ne.symm h]
  · simp [flip_mem,p,q]

def flipEquiv (i : Fin n) : Wd n ≃ Wd n := ⟨flip i,flip i,flip_twice i,flip_twice i⟩

theorem sumFlip (i : Fin n) (f : Wd n → Nat) : (∑ x, f (flip i x)) = ∑ x, f x :=
  (flipEquiv i).sum_comp f

def edgePay (i : Fin n) (w : Wd n → Nat) (x : Wd n) := min (w x) (w (flip i x))

theorem double_overlap (i : Fin n) (w : Wd n → Nat) : (∑ x,edgePay i w x) = 2*overlap0 i w := by
  let f := fun x : Wd n => if i ∉ x then edgePay i w x else 0
  have low : (∑ x,f x) = overlap0 i w := by
    unfold overlap0 lows0
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : i ∈ x <;> simp [f,edgePay,flip,h]
  have split (x : Wd n) : edgePay i w x = f x + f (flip i x) := by
    have one : i ∈ flip i x ↔ i ∉ x := by simp [flip_mem]
    by_cases h : i∈x
    · simp [f,one,h,edgePay,flip_twice,min_comm]
    · simp [f,one,h]
  simp_rw [split]
  rw [Finset.sum_add_distrib,sumFlip,low]
  omega

theorem num4 (a b c d K : Nat) (h : a+b=K) (j : c+d=K) :
    min a b + min c d ≤ min a c + min b d := by omega

theorem anchor_le (b i : Fin n) (w : Wd n → Nat) (K : Nat)
    (balanced : ∀ x, w x + w (flip b x) = K) : overlap0 b w ≤ overlap0 i w := by
  have step (x : Wd n) : edgePay b w x + edgePay b w (flip i x) ≤
      edgePay i w x + edgePay i w (flip b x) := by
    simpa only [edgePay,flip_comm i b x] using num4 _ _ _ _ K (balanced x) (balanced (flip i x))
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => step x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sumFlip,sumFlip,
    double_overlap,double_overlap] at sum
  omega

theorem valid_anchor (b : Fin n) (w : Wd n → Nat) (K D : Nat)
    (balanced : ∀ x, w x + w (flip b x) = K) :
    valid0 D w ↔ D ≤ overlap0 b w := by
  rw [lossCriterion]
  exact ⟨fun h => h b,fun h i => h.trans (anchor_le b i w K balanced)⟩

end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n P : Nat}
variable {b : Fin n}
abbrev Rows (P : Nat) (b : Fin n) := Fin P ≃ {x : Wd n // b ∉ x}
def low (r : Rows P b) (i : Fin P) := (r i).val
def high (r : Rows P b) (i : Fin P) := insert b (low r i)
def block0 (r : Rows P b) (s : Finset (Fin P)) := s.image (low r) ∪ (Finset.univ \ s).image (high r)

theorem low_inj (r : Rows P b) : Function.Injective (low r) :=
  fun _ _ h => r.injective (Subtype.ext h)
theorem low_not (r : Rows P b) (i) : b ∉ low r i := (r i).prop
theorem high_erase (r : Rows P b) (i) : (high r i).erase b = low r i := by simp [high,low_not]
theorem high_inj (r : Rows P b) : Function.Injective (high r) := by
  intro i j h;apply low_inj r
  simpa only [high_erase] using congrArg (fun x : Wd n => x.erase b) h
theorem diff_halves (r : Rows P b) (i j) : low r i ≠ high r j := by
  intro e
  have mem : b ∈ high r j := Finset.mem_insert_self _ _
  exact low_not r i (e ▸ mem)

theorem mem_low (r : Rows P b) (s) (i) : low r i ∈ block0 r s ↔ i∈s := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h;exact (low_inj r e) ▸ hj
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp h;exact (diff_halves r i j e.symm).elim
  · intro h;exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem mem_high (r : Rows P b) (s) (i) : high r i ∈ block0 r s ↔ i∉s := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨j,_,e⟩ := Finset.mem_image.mp h;exact (diff_halves r j i e).elim
    · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h;exact (high_inj r e) ▸ (Finset.mem_sdiff.mp hj).2
  · intro h;exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩))

theorem all_rows (r : Rows P b) (x : Wd n) : ∃ i, x=low r i ∨ x=high r i := by
  by_cases h : b ∈ x
  · obtain ⟨i,eq⟩ := r.surjective ⟨x.erase b,Finset.notMem_erase _ _⟩
    refine ⟨i,Or.inr ?_⟩
    have e : low r i = x.erase b := congrArg Subtype.val eq
    simp [high,e,Finset.insert_erase h]
  · obtain ⟨i,eq⟩ := r.surjective ⟨x,h⟩
    exact ⟨i,Or.inl (congrArg Subtype.val eq).symm⟩

end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n P K : Nat} {b : Fin n}
abbrev Fam (P K : Nat) := Fin P → Finset (Fin K)
def column (F : Fam P K) (i : Fin K) := Finset.univ.filter fun j => i ∈ F j
def amount (r : Rows P b) (F : Fam P K) (H : Finset (Fin K)) (x : Wd n) :=
  (Finset.univ.filter fun i => i ∉ H ∧ x ∈ block0 r (column F i)).card
def margin (r : Rows P b) (F : Fam P K) (H : Finset (Fin K)) :=
  ((Finset.Icc 1 (K*P)).filter fun d => valid0 d (amount r F H)).card
lemma amt_lo (r : Rows P b) (F : Fam P K) H j :
    amount r F H (low r j) = (F j \ H).card := by
  unfold amount
  congr 1
  ext i
  simp [mem_low,column,and_comm]
lemma pair_amt (r : Rows P b) (F : Fam P K) H j :
    amount r F H (low r j) + amount r F H (high r j) = K - H.card := by
  have eq : (Finset.univ.filter fun i : Fin K => i ∉ H ∧ high r j ∈ block0 r (column F i)) =
      (Finset.univ \ H) \ (F j \ H) := by
    ext i
    simp [mem_high,column]
    tauto
  have sub : F j \ H ⊆ Finset.univ \ H := by intro i hi; simpa using (Finset.mem_sdiff.mp hi).2
  rw [amt_lo]
  unfold amount
  rw [eq,add_comm,Finset.card_sdiff_add_card_eq_card sub,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
def contribution (F : Fam P K) (H : Finset (Fin K)) (j : Fin P) :=
  min (F j \ H).card (K-H.card-(F j \ H).card)
theorem margin_sum (r : Rows P b) (F : Fam P K) H :
    margin r F H = ∑ j, contribution F H j := by
  let w := amount r F H
  have bal (x : Wd n) : w x + w (flip b x) = K-H.card := by
    obtain ⟨j,e|e⟩ := all_rows r x
    · subst x; simpa [w,flip,low_not,high] using pair_amt r F H j
    · subst x; simpa [w,flip,low_not,high,add_comm] using pair_amt r F H j
  have lowset : lows0 b = Finset.univ.image (low r) := by
    ext x; rw [low_mem]
    constructor
    · intro h;obtain ⟨i,eq⟩ := r.surjective ⟨x,h⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val eq⟩
    · intro h;obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h;exact low_not r i
  have overlap : overlap0 b w = ∑ j, contribution F H j := by
    unfold overlap0
    rw [lowset,Finset.sum_image (low_inj r).injOn]
    apply Finset.sum_congr rfl
    intro j _
    change min (amount r F H (low r j)) (amount r F H (high r j)) = _
    have hh := pair_amt r F H j
    rw [amt_lo] at *
    unfold contribution
    omega
  have cap : (∑ j, contribution F H j) ≤ K*P := by
    calc
      _ ≤ ∑ _ : Fin P, K := Finset.sum_le_sum fun j _ => by
        unfold contribution
        exact (min_le_right _ _).trans (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have eq : (Finset.Icc 1 (K*P)).filter (fun d => valid0 d w) =
      Finset.Icc 1 (∑ j, contribution F H j) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc,valid_anchor b w _ _ bal,overlap]
    omega
  change _ = _
  unfold margin
  change ((Finset.Icc 1 (K*P)).filter (fun d => valid0 d w)).card = _
  rw [eq,Nat.card_Icc]
  omega
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n P K k : Nat} {b : Fin n}
def rowsOK (A : Finset (Fin P)) (F : Fam P K) (k : Nat) := (∀ j ∈ A, (F j).card=k) ∧ ∀ j, j ∉ A → F j=∅
def indic (p : Prop) : Nat := if p then 1 else 0
lemma eraseN {V : Type*} [DecidableEq V] (s : Finset V) (v : V) :
    (s.erase v).card + indic (v∈s) = s.card := by
  by_cases h : v ∈ s
  · have hpos := Finset.card_pos.mpr ⟨v,h⟩
    simp [Finset.card_erase_of_mem h,indic,h]; omega
  · simp [Finset.erase_eq_of_notMem h,indic,h]
lemma contrib_one (F : Fam P K) (i : Fin K) (j : Fin P) (hk : K=2*k+1) (hj : (F j).card=k) :
    contribution F {i} j + indic (i∈F j) = k := by
  have h := eraseN (F j) i
  rw [hj] at h
  unfold contribution
  simp only [Finset.card_singleton,Finset.sdiff_singleton_eq_erase]
  by_cases e : i∈ F j <;> simp [indic,e] at * <;> omega
lemma contrib_two (F : Fam P K) (i v : Fin K) (iv : i≠v) (j : Fin P) (hk : K=2*k+1)
    (hk2 : 2≤k) (hj : (F j).card=k) :
    contribution F {i,v} j + indic (i∈F j ∧ v∈F j) = k-1 := by
  have eq : F j \ {i,v} = ((F j).erase i).erase v := by ext u; simp; tauto
  have hv := eraseN ((F j).erase i) v
  have hi := eraseN (F j) i
  unfold contribution
  rw [eq]
  have cardpair : ({i,v} : Finset (Fin K)).card = 2 := by simp [iv]
  rw [cardpair]
  have vi := Ne.symm iv
  by_cases ei : i∈F j <;> by_cases ev : v∈F j <;> simp [indic,ei,ev,vi,hj] at * <;> omega
lemma contrib_nil (F : Fam P K) (j : Fin P) (h : F j = ∅) (H : Finset (Fin K)) :
    contribution F H j = 0 := by simp [contribution,h]
def activeCount (A : Finset (Fin P)) (F : Fam P K) (H : Finset (Fin K)) :=
  ∑ j ∈ A, indic (H ⊆ F j)
theorem margin_one (r : Rows P b) (A : Finset (Fin P)) (F : Fam P K) (h : rowsOK A F k)
    (hk : K=2*k+1) (i : Fin K) : margin r F {i} + activeCount A F {i} = A.card*k := by
  rw [margin_sum]
  have ha : (∑ j, contribution F {i} j) = ∑ j ∈ A, contribution F {i} j :=
    Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun j hj => contrib_nil F j (h.2 j (Finset.mem_sdiff.mp hj).2) _) (fun _ _ => rfl) |>.symm
  rw [ha,activeCount,← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ A, k := by
      apply Finset.sum_congr rfl; intro j hj
      simpa using contrib_one F i j hk (h.1 j hj)
    _ = _ := by simp
theorem margin_two (r : Rows P b) (A : Finset (Fin P)) (F : Fam P K) (h : rowsOK A F k)
    (hk : K=2*k+1) (hk2 : 2≤k) (i v : Fin K) (iv : i≠v) :
    margin r F {i,v} + activeCount A F {i,v} = A.card*(k-1) := by
  rw [margin_sum]
  have ha : (∑ j, contribution F {i,v} j) = ∑ j ∈ A, contribution F {i,v} j :=
    Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun j hj => contrib_nil F j (h.2 j (Finset.mem_sdiff.mp hj).2) _) (fun _ _ => rfl) |>.symm
  rw [ha,activeCount,← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ A, (k-1) := by
      apply Finset.sum_congr rfl; intro j hj
      simpa [Finset.insert_subset_iff] using contrib_two F i v iv j hk hk2 (h.1 j hj)
    _ = _ := by simp
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {K g : Nat}
def rootAt (hg : 0<g) (hgK : g≤K) (v : Fin K) : Fin K :=
 ⟨v.val % g, (Nat.mod_lt _ hg).trans_le hgK⟩
lemma root_lt (hg : 0<g) (hgK : g≤K) (v : Fin K) : (rootAt hg hgK v).val < g := Nat.mod_lt _ hg
lemma root_fixed (hg : 0<g) (hgK : g≤K) (v : Fin K) : rootAt hg hgK v = v ↔ v.val < g := by
  constructor
  · intro e; simpa [e] using root_lt hg hgK v
  · intro h;apply Fin.ext; exact Nat.mod_eq_of_lt h
lemma root_twice (hg : 0<g) (hgK : g≤K) (v : Fin K) : rootAt hg hgK (rootAt hg hgK v) = rootAt hg hgK v :=
 (root_fixed _ _ _).2 (root_lt _ _ _)
def leafs (hg : 0<g) (hgK : g≤K) := Finset.univ.filter fun v : Fin K => rootAt hg hgK v ≠ v
def spoke (hg : 0<g) (hgK : g≤K) (v : Fin K) : Finset (Fin K) := {v,rootAt hg hgK v}
def omitted (hg : 0<g) (hgK : g≤K) := (leafs hg hgK).image (spoke hg hgK)
def pairsOf (K : Nat) := (Finset.univ : Finset (Fin K)).powersetCard 2
lemma spoke_inj (hg : 0<g) (hgK : g≤K) : Set.InjOn (spoke hg hgK) ↑(leafs hg hgK) := by
  intro u hu v hv eq
  have h : u∈spoke hg hgK v := eq ▸ (by simp [spoke] : u∈spoke hg hgK u)
  simp only [spoke,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h
  · exact h
  · subst u
    simp [leafs,root_twice] at hu
lemma omit_sub (hg : 0<g) (hgK : g≤K) : omitted hg hgK ⊆ pairsOf K := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
  have h : rootAt hg hgK v ≠ v := (Finset.mem_filter.mp hv).2
  simp [pairsOf,spoke,Ne.symm h]
lemma omit_card (hg : 0<g) (hgK : g≤K) : (omitted hg hgK).card=K-g := by
  rw [omitted,Finset.card_image_of_injOn (spoke_inj hg hgK)]
  let emb : Fin g ↪ Fin K := Fin.castLEEmb hgK
  have eq : leafs hg hgK = Finset.univ \ Finset.univ.map emb := by
    ext v
    simp only [leafs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_map,root_fixed]
    constructor
    · rintro h ⟨x,_,rfl⟩;exact h ((root_fixed _ _ _).2 x.isLt)
    · rintro h hv;exact h ⟨⟨v.val,(root_fixed _ _ _).1 hv⟩,rfl⟩
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
def cluster (hg : 0<g) (hgK : g≤K) (c : Fin K) := (leafs hg hgK).filter fun v => rootAt hg hgK v = c
lemma cluster_bound (hg : 0<g) (hgK : g≤K) (c : Fin K) :
    (cluster hg hgK c).card ≤ (K+g-1)/g - 1 := by
  let M := (K+g-1)/g
  have bound (v : Fin K) : v.val/g < M := by
    change v.val/g < (K+g-1)/g
    have h1 := Nat.mod_lt v.val hg
    have h2 := Nat.div_add_mod v.val g
    apply Nat.le_div_iff_mul_le hg |>.2
    rw [Nat.succ_mul,Nat.mul_comm (v.val/g) g]
    have := v.isLt
    omega
  have one (v : Fin K) (hv : v∈cluster hg hgK c) : 0<v.val/g := by
    have hx : rootAt hg hgK v ≠ v := (Finset.mem_filter.mp ((Finset.mem_filter.mp hv).1)).2
    have ge : g≤v.val := by by_contra! h;exact hx ((root_fixed _ _ _).2 h)
    exact Nat.div_pos ge hg
  calc
    _ ≤ (Finset.range (M-1)).card := Finset.card_le_card_of_injOn (fun v : Fin K => v.val/g-1) (by
      intro v hv;apply Finset.mem_range.mpr; change v.val/g-1 < M-1; have := one v hv; have := bound v; omega) (by
      intro u hu v hv he
      have h1 := one u hu
      have h2 := one v hv
      have a := (Finset.mem_filter.mp hu).2
      have b := (Finset.mem_filter.mp hv).2
      have hmod : u.val % g=v.val % g := congrArg Fin.val (a.trans b.symm)
      change u.val/g-1=v.val/g-1 at he
      have hdiv : u.val/g=v.val/g := by omega
      apply Fin.ext
      have ha := Nat.div_add_mod u.val g
      have hb := Nat.div_add_mod v.val g
      rw [hdiv,hmod] at ha
      omega)
    _ = _ := Finset.card_range _
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n P K k : Nat} {b : Fin n}
def incident (K : Nat) (i : Fin K) := (pairsOf K).filter (fun e => i∈e)
def degree (f : Finset (Fin K) → Nat) (i : Fin K) : ℤ := ∑ e ∈ incident K i, (f e : ℤ)
lemma incident_set (i : Fin K) : incident K i = (Finset.univ.erase i).image (fun v : Fin K => {i,v}) := by
  ext e
  simp only [incident,pairsOf,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,Finset.mem_image,
    Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨he,hi⟩
    obtain ⟨u,v,uv,rfl⟩ := Finset.card_eq_two.mp he
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨v,Ne.symm uv,rfl⟩
    · exact ⟨u,uv,Finset.pair_comm _ _⟩
  · rintro ⟨v,vi,rfl⟩
    simp [Ne.symm vi]
lemma pairInjective (i : Fin K) : Set.InjOn (fun v : Fin K => ({i,v} : Finset (Fin K))) ↑(Finset.univ.erase i) := by
  intro u hu v hv e
  change ({i,u} : Finset (Fin K)) = {i,v} at e
  have h : u ∈ ({i,v}: Finset (Fin K)) := e ▸ (by simp : u∈({i,u}:Finset (Fin K)))
  simpa [(Finset.mem_erase.mp hu).1] using h
lemma count_incident (i : Fin K) (A : Finset (Fin P)) (F : Fam P K) (h : rowsOK A F k) :
    (∑ v ∈ Finset.univ.erase i, activeCount A F {i,v}) = (k-1) * activeCount A F {i} := by
  unfold activeCount
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hs := h.1 j hj
  by_cases hi : i∈F j
  · have eq : ((Finset.univ.erase i).filter fun v => v∈F j) = (F j).erase i := by ext u; simp
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,hi,true_and,indic,ite_true,mul_one]
    rw [← Finset.sum_filter,eq]
    simp [Finset.card_erase_of_mem hi,hs]
  · simp [Finset.insert_subset_iff,hi,indic]
theorem degree_fixed (r : Rows P b) (A : Finset (Fin P)) (F G : Fam P K) (hF : rowsOK A F k)
    (hG : rowsOK A G k) (hk : K=2*k+1) (hk2 : 2≤k)
    (hs : ∀ i, margin r F {i}=margin r G {i}) (i : Fin K) : degree (margin r F) i=degree (margin r G) i := by
  have oneF := margin_one r A F hF hk i
  have oneG := margin_one r A G hG hk i
  rw [hs] at oneF
  have same : activeCount A F {i}=activeCount A G {i} := by omega
  let U := Finset.univ.erase i
  have spec (T : Fam P K) (ht : rowsOK A T k) :
      (∑ v ∈ U, margin r T {i,v}) + (∑ v ∈ U, activeCount A T {i,v}) = ∑ _v ∈ U, A.card*(k-1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v hv => margin_two r A T ht hk hk2 i v (Ne.symm (Finset.mem_erase.mp hv).1))
  have sf := spec F hF
  have sg := spec G hG
  have eqcounts : (∑ v ∈ U, activeCount A F {i,v}) = ∑ v ∈ U, activeCount A G {i,v} := by
    rw [show U = Finset.univ.erase i from rfl,count_incident _ _ _ hF,count_incident _ _ _ hG,same]
  have sm : (∑ v ∈ U, margin r F {i,v}) = ∑ v ∈ U, margin r G {i,v} := by omega
  simp only [degree,incident_set,Finset.sum_image (pairInjective i)]
  exact_mod_cast sm
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {V X : Type*} [Fintype V] [DecidableEq V] [DecidableEq X]
def mistakes (S : Finset X) (y f : X → Nat) := S.filter fun e => y e ≠ f e
lemma mist_sub {S T : Finset X} (h : S⊆T) (y f : X → Nat) : mistakes S y f ⊆ mistakes T y f := by
  exact Finset.filter_subset_filter _ h
lemma only_error {Q : Finset X} {y f : X → Nat} {e : X} (h : (mistakes Q y f).card≤1)
    (he : e∈Q) (bad : y e≠f e) : ∀ z∈Q, z≠e → y z=f z := by
  intro z hz hne
  by_contra wrong
  have h1 : e∈mistakes Q y f := Finset.mem_filter.mpr ⟨he,bad⟩
  have h2 : z∈mistakes Q y f := Finset.mem_filter.mpr ⟨hz,wrong⟩
  exact hne (Finset.card_le_one.mp h _ h2 _ h1)
lemma sum_except {Q : Finset X} {e : X} (he : e∈Q) (u v : X→ℤ)
    (h : ∀ z∈Q, z≠e → u z=v z) :
    Q.sum u-Q.sum v=u e-v e := by
  have H : (Q.erase e).sum u=(Q.erase e).sum v := Finset.sum_congr rfl (fun z hz =>
    h z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz))
  rw [← Finset.sum_erase_add Q u he, ← Finset.sum_erase_add Q v he,H]
  ring
def weightSum (Q : Finset X) (coef : V → X → ℤ) (z : V) (y : X → Nat) :=
  ∑ e ∈ Q, coef z e * (y e : ℤ)
def suspects (Q : Finset X) (coef : V → X → ℤ) (t : V→ℤ) (y : X→Nat) :=
  Finset.univ.filter fun z => weightSum Q coef z y ≠ t z
lemma suspect_exact (Q : Finset X) (a : V → X → ℤ) (t : V→ℤ) (y f : X→Nat)
    (ht : ∀ z, weightSum Q a z f=t z) (h : (mistakes Q y f).card≤1) :
    ∀ z, z ∈ suspects Q a t y ↔ ∃ e∈Q, y e≠f e ∧ a z e≠0 := by
  intro z
  simp only [suspects,Finset.mem_filter,Finset.mem_univ,true_and,←ht]
  by_cases hbad : ∃ e∈Q, y e≠f e
  · obtain ⟨e,he,eb⟩ := hbad
    have others := only_error h he eb
    have H : weightSum Q a z y-weightSum Q a z f = a z e*((y e:ℤ)-f e) := by
      rw [mul_sub]
      exact sum_except he _ _ (fun v hv hn => by rw [others v hv hn])
    have diff : (y e:ℤ)-f e ≠ 0 := by omega
    constructor
    · intro wrong
      exact ⟨e,he,eb,fun zero => by rw [zero,zero_mul] at H; omega⟩
    · rintro ⟨v,hv,vb,nz⟩ eq
      have ve : v=e := by by_contra hn;exact vb (others v hv hn)
      subst v
      have nz' := mul_ne_zero nz diff
      omega
  · have allmatch : ∀ e∈Q, y e=f e := by simpa using hbad
    have eq : weightSum Q a z y=weightSum Q a z f := Finset.sum_congr rfl
      (fun v hv => by rw [allmatch v hv])
    simp only [eq,ne_self_iff_false,false_iff,not_exists]
    intro e he
    exact he.2.1 (allmatch e he.1)
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {K g : Nat} (hg : 0<g) (hgK : g≤K)
def firstQ := pairsOf K \ omitted hg hgK
def polarity (z v : Fin K) : ℤ := if rootAt hg hgK v = z then (if v=z then -1 else 1) else 0
def coeff (z : Fin K) (e : Finset (Fin K)) := e.sum (polarity hg hgK z)
lemma omitted_zero (z : Fin K) {e} (he : e∈omitted hg hgK) : coeff hg hgK z e=0 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
  have ne := (Finset.mem_filter.mp hv).2
  change rootAt hg hgK v ≠ v at ne
  by_cases h : rootAt hg hgK v=z
  · subst z;simp [coeff,spoke,polarity,root_twice,Ne.symm ne]
  · simp [coeff,spoke,polarity,root_twice,h,Ne.symm ne]
lemma coeff_support (z : Fin K) {e} (he : e∈firstQ hg hgK) :
    coeff hg hgK z e ≠ 0 ↔ ∃ v∈e, rootAt hg hgK v=z := by
  have e2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  have no := (Finset.mem_sdiff.mp he).2
  obtain ⟨u,v,uv,rfl⟩ := Finset.card_eq_two.mp e2
  have nvu : rootAt hg hgK v ≠ u := by
    intro eq
    apply no
    exact Finset.mem_image.mpr ⟨v, by simp [leafs,eq,uv], by simp [spoke,eq,Finset.pair_comm]⟩
  have nuv : rootAt hg hgK u ≠ v := by
    intro eq
    apply no
    exact Finset.mem_image.mpr ⟨u, by simp [leafs,eq,Ne.symm uv], by simp [spoke,eq]⟩
  simp only [coeff,Finset.sum_insert (by simpa using uv : u∉({v}:Finset (Fin K))), Finset.sum_singleton,
    Finset.exists_mem_insert,Finset.mem_singleton,exists_eq_left,polarity]
  split_ifs <;> simp_all
def coveredWeight (f : Finset (Fin K)→Nat) (z : Fin K) := ∑ v, polarity hg hgK z v * degree f v
lemma aggregate (f : Finset (Fin K)→Nat) (z : Fin K) :
    weightSum (firstQ hg hgK) (coeff hg hgK) z f = coveredWeight hg hgK f z := by
  have restrict : weightSum (firstQ hg hgK) (coeff hg hgK) z f =
      weightSum (pairsOf K) (coeff hg hgK) z f := by
    apply Finset.sum_subset_zero_on_sdiff Finset.sdiff_subset
    · intro e he
      have hE := (Finset.mem_sdiff.mp he).1
      have hn := (Finset.mem_sdiff.mp he).2
      have ho : e∈omitted hg hgK := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hE,h⟩)
      simp [omitted_zero hg hgK z ho]
    · intro _ _;rfl
  rw [restrict]
  unfold coveredWeight weightSum degree incident
  simp_rw [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold coeff
  rw [Finset.sum_mul]
  calc
    _ = ∑ v ∈ Finset.univ.filter (fun v => v∈e), polarity hg hgK z v * (f e : ℤ) := by simp
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : v∈e <;> simp [h]
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {K g : Nat} (hg : 0<g) (hgK : g≤K)
def extraFor (S : Finset (Fin K)) := S.biUnion fun z => (cluster hg hgK z).image (spoke hg hgK)
def second (S : Finset (Fin K)) := if S.card≤2 then extraFor hg hgK S else ∅
abbrev alarms := suspects (firstQ hg hgK) (coeff hg hgK)
lemma reports (t : Fin K→ℤ) (y f : Finset (Fin K)→Nat) (ht : ∀ z, coveredWeight hg hgK f z=t z)
    (h : (mistakes (firstQ hg hgK) y f).card≤1) (z : Fin K) :
    z∈alarms hg hgK t y ↔ ∃ e∈firstQ hg hgK, y e≠f e ∧ ∃ v∈e, rootAt hg hgK v=z := by
  rw [suspect_exact _ _ _ _ _ (fun z => (aggregate hg hgK f z).trans (ht z)) h]
  apply exists_congr; intro e
  constructor <;> rintro ⟨he,hb,hz⟩
  · exact ⟨he,hb,(coeff_support hg hgK z he).1 hz⟩
  · exact ⟨he,hb,(coeff_support hg hgK z he).2 hz⟩
lemma alarms_small (t : Fin K→ℤ) (y f : Finset (Fin K)→Nat) (ht : ∀ z, coveredWeight hg hgK f z=t z)
    (h : (mistakes (firstQ hg hgK) y f).card≤1) : (alarms hg hgK t y).card≤2 := by
  by_cases hx : ∃ e∈firstQ hg hgK, y e≠f e
  · obtain ⟨e,he,hbad⟩ := hx
    calc
      _ ≤ (e.image (rootAt hg hgK)).card := Finset.card_le_card (by
        intro z hz
        obtain ⟨w,hw,wb,v,hv,eq⟩ := (reports hg hgK t y f ht h z).1 hz
        have same : w=e := by by_contra ne; exact wb (only_error h he hbad w hw ne)
        subst w
        exact Finset.mem_image.mpr ⟨v,hv,eq⟩)
      _ ≤ e.card := Finset.card_image_le
      _ = 2 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
  · have emp : alarms hg hgK t y=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      obtain ⟨e,he,hm,-⟩ := (reports hg hgK t y f ht h z).1 hz
      exact hx ⟨e,he,hm⟩)
    simp [emp]
lemma second_sub (S : Finset (Fin K)) : second hg hgK S ⊆ pairsOf K \ firstQ hg hgK := by
  unfold second
  split
  · intro e he
    obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have ho : spoke hg hgK v∈omitted hg hgK := Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,rfl⟩
    exact Finset.mem_sdiff.mpr ⟨omit_sub _ _ ho,fun h => (Finset.mem_sdiff.mp h).2 ho⟩
  · exact Finset.empty_subset _
lemma second_bound (S : Finset (Fin K)) : (second hg hgK S).card ≤ 2*((K+g-1)/g-1) := by
  unfold second
  split
  next hs =>
    calc
      _ ≤ S.card * ((K+g-1)/g-1) := Finset.card_biUnion_le_card_mul _ _ _ (fun z _ =>
        Finset.card_image_le.trans (cluster_bound hg hgK z))
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  next => simp
lemma second_spoke (S : Finset (Fin K)) (hs : S.card≤2) (v : Fin K) (hv : v∈leafs hg hgK)
    (hz : rootAt hg hgK v∈S) : spoke hg hgK v∈second hg hgK S := by
  rw [second,if_pos hs]
  exact Finset.mem_biUnion.mpr ⟨_,hz,Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩,rfl⟩⟩
lemma other_incident {v : Fin K} (hv : v∈leafs hg hgK) {e} (he : e∈incident K v) (ne : e≠spoke hg hgK v) :
    e∈firstQ hg hgK := by
  refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp he).1,?_⟩
  rintro ho
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ho
  have mem := (Finset.mem_filter.mp he).2
  simp only [spoke,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ne rfl
  · simpa [leafs,root_twice] using hv
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {K : Nat}
lemma incident_forces {f h : Finset (Fin K)→Nat} {i : Fin K} {e : Finset (Fin K)}
    (he : e∈incident K i) (deg : degree f i=degree h i) (hother : ∀ z∈incident K i, z≠e → f z=h z) :
    f e=h e := by
  have id : degree f i-degree h i=(f e:ℤ)-h e := sum_except he _ _ (fun z hz hn => by rw [hother z hz hn])
  omega
theorem distance_three (f h : Finset (Fin K)→Nat) (hd : ∀ i, degree f i=degree h i)
    (hs : (mistakes (pairsOf K) f h).card ≤ 2) : ∀ e∈pairsOf K, f e=h e := by
  intro e he
  by_contra bad
  let D := mistakes (pairsOf K) f h
  have em : e∈D := Finset.mem_filter.mpr ⟨he,bad⟩
  have small : (D.erase e).card ≤ 1 := by rw [Finset.card_erase_of_mem em]; change (mistakes _ _ _).card-1≤1; omega
  have sep : ∃ i∈e, ∀ z∈D.erase e, i∉z := by
    by_cases hex : ∃ z, z∈D.erase e
    · obtain ⟨z,hz⟩ := hex
      have zD := Finset.mem_of_mem_erase hz
      have hzE := (Finset.mem_filter.mp zD).1
      have nc : ¬e⊆z := by
        intro sub
        have eq := Finset.eq_of_subset_of_card_le sub (by
          have a := (Finset.mem_powersetCard.mp he).2
          have b := (Finset.mem_powersetCard.mp hzE).2
          omega)
        exact (Finset.ne_of_mem_erase hz) eq.symm
      obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp nc
      exact ⟨i,hi,fun w hw => (Finset.card_le_one.mp small w hw z hz) ▸ hn⟩
    · have hp : e.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp he).2];decide)
      obtain ⟨i,hi⟩ := hp
      exact ⟨i,hi, fun z hz => (hex ⟨z,hz⟩).elim⟩
  obtain ⟨i,hi,sep⟩ := sep
  apply bad
  apply incident_forces (Finset.mem_filter.mpr ⟨he,hi⟩) (hd i)
  intro z hz zn
  by_contra bz
  apply sep z (Finset.mem_erase.mpr ⟨zn,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,bz⟩⟩)
  exact (Finset.mem_filter.mp hz).2
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {K g : Nat} (hg : 0<g) (hgK : g≤K)
theorem decode (t : Fin K→ℤ) (y f h : Finset (Fin K)→Nat)
    (tf : ∀ z, coveredWeight hg hgK f z=t z) (th : ∀ z, coveredWeight hg hgK h z=t z)
    (deg : ∀ i, degree f i=degree h i) :
    let S := alarms hg hgK t y
    let asked := firstQ hg hgK ∪ second hg hgK S
    (mistakes asked y f).card ≤ 1 → (mistakes asked y h).card ≤ 1 → ∀ e∈pairsOf K, f e=h e := by
  let Q := firstQ hg hgK
  let S := alarms hg hgK t y
  let T := Q ∪ second hg hgK S
  change (mistakes T y f).card≤1 → (mistakes T y h).card≤1 → _
  intro mf mh
  have qt : Q⊆T := Finset.subset_union_left
  have mq (u : Finset (Fin K)→Nat) (m : (mistakes T y u).card≤1) : (mistakes Q y u).card≤1 :=
    (Finset.card_le_card (mist_sub qt y u)).trans m
  have small : S.card≤2 := alarms_small hg hgK t y f tf (mq f mf)
  have agree_spoke (v : Fin K) (hv : v∈leafs hg hgK) : f (spoke hg hgK v)=h (spoke hg hgK v) := by
    let e := spoke hg hgK v
    have ho : e∈omitted hg hgK := Finset.mem_image.mpr ⟨v,hv,rfl⟩
    by_cases hz : rootAt hg hgK v∈S
    · have hm := second_spoke hg hgK S small v hv hz
      have et : e∈T := Finset.mem_union_right _ hm
      have applyOne (u : Finset (Fin K)→Nat) (tu : ∀ z, coveredWeight hg hgK u z=t z) (m : (mistakes T y u).card≤1) : y e=u e := by
        obtain ⟨w,hw,hbad,-⟩ := (reports hg hgK t y u tu (mq u m) _).1 hz
        apply only_error m (qt hw) hbad e et
        rintro rfl
        exact (Finset.mem_sdiff.mp hw).2 ho
      exact (applyOne f tf mf).symm.trans (applyOne h th mh)
    · have ev : e∈incident K v := Finset.mem_filter.mpr ⟨omit_sub _ _ ho,by simp [e,spoke]⟩
      apply incident_forces ev (deg v)
      intro w hw ne
      have wq := other_incident hg hgK hv hw ne
      have applyOne (u : Finset (Fin K)→Nat) (tu : ∀ z, coveredWeight hg hgK u z=t z) (m : (mistakes T y u).card≤1) : y w=u w := by
        by_contra wrong
        exact hz ((reports hg hgK t y u tu (mq u m) _).2 ⟨w,wq,wrong,v,(Finset.mem_filter.mp hw).2,rfl⟩)
      exact (applyOne f tf mf).symm.trans (applyOne h th mh)
  apply distance_three f h deg
  have sub : mistakes (pairsOf K) f h ⊆ mistakes T y f ∪ mistakes T y h := by
    intro e he
    obtain ⟨eE,bad⟩ := Finset.mem_filter.mp he
    have eq : e∈Q := by
      apply Finset.mem_sdiff.mpr
      refine ⟨eE,?_⟩
      rintro ho
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ho
      exact bad (agree_spoke v hv)
    have et := qt eq
    by_cases hf : y e=f e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨et,fun hh => bad (hf.symm.trans hh)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨et,hf⟩)
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega
end
end PEqualNP.Outside.L_meta_60464.Aux

namespace PEqualNP.Outside.L_meta_60464.Aux
open Classical
noncomputable section
variable {n P K k g : Nat} {b : Fin n}
def extendAns {Q : Finset (Finset (Fin K))} (a : {e // e∈Q}→Nat) (e : Finset (Fin K)) := if h : e∈Q then a ⟨e,h⟩ else 0
lemma alarms_ext (hg : 0<g) (hgK : g≤K) (t : Fin K→ℤ) (y : Finset (Fin K)→Nat) :
    alarms hg hgK t (extendAns (Q:=firstQ hg hgK) (fun h => y h.val)) = alarms hg hgK t y := by
  have eq (z : Fin K) : weightSum (firstQ hg hgK) (coeff hg hgK) z (extendAns (fun h => y h.val) (Q:=firstQ hg hgK)) =
      weightSum (firstQ hg hgK) (coeff hg hgK) z y := by
    exact Finset.sum_congr rfl (fun e he => by simp [extendAns,he])
  simp only [alarms,suspects,eq]
lemma q_card (hk : 3≤K) (hg : 0<g) (hgK : g≤K) : (firstQ hg hgK).card = (pairsOf K).card-K+g := by
  have cap : K≤(pairsOf K).card := by
    simp only [pairsOf,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,Nat.choose_two_right]
    have h := Nat.mul_le_mul_left K (show 2≤K-1 by omega)
    omega
  rw [firstQ,Finset.card_sdiff_of_subset (omit_sub _ _),omit_card]
  omega
def fitsBank (A : Finset (Fin P)) (r : Rows P b) (k : Nat) (s : Fin K→Nat) (F : Fam P K) :=
  rowsOK A F k ∧ ∀ i, margin r F {i}=s i
theorem protocol (r : Rows P b) (hk : K=2*k+1) (hk2 : 2≤k) (hg : 0<g) (hgK : g≤K)
    (A : Finset (Fin P)) (s : Fin K→Nat) :
    let Q := firstQ hg hgK
    ∃ more : ({e // e∈Q}→Nat) → Finset (Finset (Fin K)),
      (∀ a, more a ⊆ pairsOf K \ Q ∧ (more a).card ≤ 2*((K+g-1)/g-1)) ∧
      (∀ F, fitsBank A r k s F → more (fun h => margin r F h.val)=∅) ∧
      ∀ (y : Finset (Fin K)→Nat) F G, fitsBank A r k s F → fitsBank A r k s G →
        let T := Q ∪ more (fun h => y h.val)
        (mistakes T y (margin r F)).card≤1 → (mistakes T y (margin r G)).card≤1 →
        ∀ e∈pairsOf K, margin r F e=margin r G e := by
  dsimp only
  by_cases ex : ∃ F, fitsBank A r k s F
  · obtain ⟨B,hB⟩ := ex
    let t := coveredWeight hg hgK (margin r B)
    have d (F) (hF : fitsBank A r k s F) := degree_fixed r A F B hF.1 hB.1 hk hk2 (fun i => (hF.2 i).trans (hB.2 i).symm)
    have totals (F) (hF : fitsBank A r k s F) (z) : coveredWeight hg hgK (margin r F) z=t z := by
      simp only [t,coveredWeight,d F hF]
    refine ⟨fun a => second hg hgK (alarms hg hgK t (extendAns a)),
      (fun a => ⟨second_sub _ _ _,second_bound _ _ _⟩),?_,?_⟩
    · intro F hF
      dsimp only
      rw [alarms_ext hg hgK t (margin r F)]
      have emp : alarms hg hgK t (margin r F)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact (Finset.mem_filter.mp hz).2 ((aggregate _ _ _ _).trans (totals F hF z))
      simp [emp,second,extraFor]
    · intro y F G hf hh
      dsimp only
      rw [alarms_ext hg hgK t y]
      exact decode hg hgK t y (margin r F) (margin r G) (totals F hf) (totals G hh)
        (fun i => (d F hf i).trans (d G hh i).symm)
  · refine ⟨fun _ => ∅,fun _ => ⟨Finset.empty_subset _,by simp⟩,fun _ _ => rfl,?_⟩
    intro _ F _ hf; exact (ex ⟨F,hf⟩).elim
end
end PEqualNP.Outside.L_meta_60464.Aux

open PEqualNP.Outside.L_meta_60464.Aux in
theorem PEqualNP.Outside.L_meta_60464 : (∀ n : Nat,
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
      ∀ k : Nat, 2 ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard 2
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        ∀ g : Nat, 1 ≤ g → g ≤ K →
          ∃ Q ⊆ E, Q.card = E.card-K+g ∧
          ∀ (A : Finset (Fin P)) (singles : Fin K → Nat),
            let fits := fun F => bank A F ∧ ∀ i : Fin K, score F {i} = singles i
            ∃ more : ({H : Finset (Fin K) // H ∈ Q} → Nat) → Finset (Finset (Fin K)),
              (∀ answers, more answers ⊆ E \ Q ∧
                (more answers).card ≤ 2*((K+g-1)/g-1)) ∧
              (∀ F, fits F → more (fun H => score F H.val) = ∅) ∧
              ∀ (y : Finset (Fin K) → Nat) F G, fits F → fits G →
                let asked := Q ∪ more (fun H => y H.val)
                (asked.filter (fun H => y H ≠ score F H)).card ≤ 1 →
                (asked.filter (fun H => y H ≠ score G H)).card ≤ 1 →
                ∀ H ∈ E, score F H = score G H) := by
  intro n
  classical
  dsimp only
  intro b row k hk g hg hgK
  refine ⟨firstQ hg hgK, Finset.sdiff_subset, q_card (by omega) hg hgK, ?_⟩
  intro A singles
  have result := protocol row rfl hk hg hgK A singles
  unfold fitsBank rowsOK margin amount column pairsOf mistakes block0 high low valid0 keeps0 fits0 wiresIn needs at result
  simp only [PEqualNP.GraphSeedSamples.bank,Finset.image_empty,Finset.union_empty] at result
  have neg_eq : (@PEqualNP.GraphSeedSamples.inv n) = (fun (i : Fin n) (x : Finset (Fin n)) => !(decide (i∈x))) := by
    funext i x
    by_cases h : i∈x <;> simp [PEqualNP.GraphSeedSamples.inv,h]
  rw [neg_eq] at result
  unfold PEqualNP.GraphSeedSamples.bit at result
  convert! result using 0 <;> congr! 100
