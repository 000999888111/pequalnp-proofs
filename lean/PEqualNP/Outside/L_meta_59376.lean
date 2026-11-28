import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59376.Sample
open Finset
variable {n c : ℕ}
def fiber (a : Fin n → Fin c) (j : Fin c) : Finset (Fin n) :=
  univ.filter (fun i => a i = j)

@[simp] theorem mem_fiber {a : Fin n → Fin c} {j i} :
    i ∈ fiber a j ↔ a i = j := by simp [fiber]

def full (a : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin c) :=
  univ.filter fun j => fiber a j ⊆ x

@[simp] theorem mem_full {a : Fin n → Fin c} {j x} :
    j ∈ full a x ↔ fiber a j ⊆ x := by simp [full]

def normal (a : Fin n → Fin c) (x : Finset (Fin n)) : Finset (Fin n) :=
  x.filter fun i => ¬ fiber a (a i) ⊆ x

@[simp] theorem mem_normal {a : Fin n → Fin c} {i x} :
    i ∈ normal a x ↔ i ∈ x ∧ ¬ fiber a (a i) ⊆ x := by simp [normal]

theorem no_full_normal {a : Fin n → Fin c} (ha : Function.Surjective a)
    (x : Finset (Fin n)) (j : Fin c) : ¬ fiber a j ⊆ normal a x := by
  intro h
  obtain ⟨i, hi⟩ := ha j
  obtain ⟨_, hn⟩ := mem_normal.mp (h (mem_fiber.mpr hi))
  rw [hi] at hn
  exact hn (h.trans (filter_subset _ _))

@[simp] theorem normal_normal {a : Fin n → Fin c} (ha : Function.Surjective a)
    (x : Finset (Fin n)) : normal a (normal a x) = normal a x := by
  ext i
  rw [mem_normal]
  simp only [no_full_normal ha, not_false_eq_true, and_true]

theorem full_union {a : Fin n → Fin c} (x : Finset (Fin n)) (j : Fin c) :
    full a (x ∪ fiber a j) = insert j (full a x) := by
  ext k
  simp only [mem_full, mem_insert]
  by_cases hk : k = j
  · subst k
    simp
  · simp only [hk, false_or]
    constructor
    · intro h i hi
      rcases mem_union.mp (h hi) with hh | hh
      · exact hh
      · exact (hk ((mem_fiber.mp hi).symm.trans (mem_fiber.mp hh))).elim
    · exact fun h => h.trans subset_union_left

theorem normal_union {a : Fin n → Fin c} {x : Finset (Fin n)} {j : Fin c}
    (hd : Disjoint x (fiber a j)) : normal a (x ∪ fiber a j) = normal a x := by
  ext i
  simp only [mem_normal, ← mem_full, full_union, mem_insert, mem_union, mem_fiber]
  by_cases hi : a i = j
  · simp [hi, show i ∉ x from fun h => disjoint_left.mp hd h (mem_fiber.mpr hi)]
  · simp [hi]

abbrev Row (n : ℕ) := Finset (Fin n)
abbrev Col (n : ℕ) := Row n → Bool

def val (f : Col n) (x : Row n) : ℤ := (f x).toNat

def changeAt (a : Fin n → Fin c) (f : Col n) (j : Fin c) : ℤ :=
  val f (fiber a j) - val f ∅

def regular (a : Fin n → Fin c) (f : Col n) : Prop :=
  ∀ x, val f x - val f (normal a x) = ∑ j ∈ full a x, changeAt a f j

theorem reg_const (a : Fin n → Fin c) (b : Bool) :
    regular a (fun _ => b) := by
  intro x
  simp [changeAt, val]

theorem reg_two (a : Fin n → Fin c) (i k : Fin n) (h : a k = a i)
    (F : Bool → Bool → Bool) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    regular a (fun x => F (decide (i ∈ x)) (decide (k ∈ x))) := by
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let f : Col n := fun x => F (decide (i ∈ x)) (decide (k ∈ x))
  let d : ℤ := ((F true true).toNat : ℤ) - ((F false false).toNat : ℤ)
  have delta (j) : changeAt a f j = if j = a i then d else 0 := by
    by_cases hj : j = a i
    · subst j
      simp [changeAt, val, f, d, h]
    · simp [changeAt, val, f, h, Ne.symm hj, hj]
  intro x
  change val f x - val f (normal a x) = ∑ j ∈ full a x, changeAt a f j
  simp_rw [delta]
  rw [Finset.sum_ite_eq']
  by_cases hi : fiber a (a i) ⊆ x
  · have hix := hi (mem_fiber.mpr (rfl : a i = a i))
    have hkx := hi (mem_fiber.mpr h)
    simp [val, f, d, h, hix, hkx, hi]
  · simp [val, f, h, hi]

theorem reg_step {a : Fin n → Fin c} (ha : Function.Surjective a)
    {f : Col n} (hr : regular a f) {x j} (hd : Disjoint x (fiber a j)) :
    val f (x ∪ fiber a j) - val f x = changeAt a f j := by
  have hj : j ∉ full a x := by
    obtain ⟨i, hi⟩ := ha j
    have hm := mem_fiber.mpr hi
    exact fun h => disjoint_left.mp hd (mem_full.mp h hm) hm
  have h := hr (x ∪ fiber a j)
  rw [normal_union hd, full_union, sum_insert hj] at h
  have l := hr x
  omega

theorem value_eq_iff {f g : Col n} {x y} :
    val f x = val g y ↔ f x = g y := by
  cases h : f x <;> cases k : g y <;> simp [val, h, k]

theorem transport {a : Fin n → Fin c} {f g : Col n}
    (hf : regular a f) (hg : regular a g) (he : changeAt a f = changeAt a g) (x : Row n) :
    f (normal a x) = g (normal a x) ↔ f x = g x := by
  have h := hf x
  have k := hg x
  simp only [he] at h
  rw [← value_eq_iff, ← value_eq_iff]
  omega

theorem graph_regular (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c)
    (conn : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, a i = a j → (i ∈ Z ↔ j ∈ Z)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let bit := fun (i : Fin n) (x : Row n) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : Row n) => !(bit i x)
    let same := fun (e : Fin n × Fin n) (x : Row n) => bit e.1 x == bit e.2 x
    let raw : Finset (Col n) := {fun _ => false,fun _ => true} ∪ univ.image bit ∪
      E.image same ∪ E.image (fun e x => !(same e x))
    let need := univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
      E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
    ∀ f ∈ raw ∪ need, regular a f := by
  classical
  intro bit neg same raw need f hf
  have edge (e) (he : e ∈ E) : a e.2 = a e.1 := by
    have h := (conn (fiber a (a e.1))).mpr (fun i k h => by simp only [mem_fiber]; rw [h])
    exact mem_fiber.mp ((h e he).mp (mem_fiber.mpr rfl))
  simp only [raw, need, mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hf
  rcases hf with (((((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) |
    (((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩))
  · exact reg_const a false
  · exact reg_const a true
  · exact reg_two a i i rfl (fun b _ => b)
  · convert reg_two a e.1 e.2 (edge e he) (fun b d => b == d) using 1
    funext x
    dsimp only [same, bit]
    congr!
  · convert reg_two a e.1 e.2 (edge e he) (fun b d => !(b == d)) using 1
    funext x
    dsimp only [same, bit]
    congr!
  · exact reg_two a i i rfl (fun b _ => !b)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => !b && !d)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => b && !d)
  · exact reg_two a e.1 e.2 (edge e he) (fun b d => !b && d)


open Classical
noncomputable section
def canon (a : Fin n → Fin c) (w : Row n → ℕ) (z : Row n) :=
  (univ.filter (fun x => normal a x = z)).sum w
def flipMass (a : Fin n → Fin c) (w : Row n → ℕ) (j : Fin c) :=
  ∑ x, if Disjoint x (fiber a j) then min (w x) (w (x ∪ fiber a j)) else 0
def distance (w : Row n → ℕ) (f g : Col n) :=
  (univ.filter (fun x => f x ≠ g x)).sum w
def compared (raw need : Finset (Col n)) (f g : Col n) :=
  f ∈ need ∧ (g ∈ raw ∨ (g ∈ need ∧ f ≠ g))
end
end PEqualNP.Outside.L_meta_59376.Sample

namespace PEqualNP.Outside.L_meta_59376.Sample
open Finset Classical
noncomputable section
variable {n c : ℕ}

theorem endpointCharge (S L : Finset (Row n)) (F : Row n) (non : F.Nonempty)
    (low : ∀ x∈L, Disjoint x F) (inside : ∀ x∈L, x∈S ∧ x∪F∈S)
    (w bill : Row n → ℕ) (bounds : ∀ x∈L, bill x ≤ w x + w (x∪F)) :
    L.sum bill ≤ S.sum w := by
  let top := fun x : Row n => x∪F
  have inj : Set.InjOn top (L : Set (Row n)) := (disjoint_injOn_union_left F).mono (by intro x hx; exact (low x hx).symm)
  have dis : Disjoint L (L.image top) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
    obtain ⟨v,hv⟩ := non
    exact disjoint_left.mp (low _ hx) (mem_union_right _ hv) hv
  have sub : L ∪ L.image top ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with u|v
    · exact (inside _ u).1
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp v; exact (inside _ hz).2
  calc
    _ ≤ ∑ x ∈ L, (w x + w (top x)) := sum_le_sum bounds
    _ = (L ∪ L.image top).sum w := by rw [sum_union dis,sum_image inj,sum_add_distrib]
    _ ≤ _ := sum_le_sum_of_subset sub

theorem distanceTransport (a : Fin n → Fin c) (w : Row n → ℕ) {f g : Col n}
    (rf : regular a f) (rg : regular a g) (same : changeAt a f = changeAt a g) :
    distance (canon a w) f g = distance w f g := by
  let A := univ.filter (fun x => f x ≠ g x)
  change (∑ z∈A, canon a w z) = A.sum w
  have e (z : Row n) : canon a w z = ∑ x, if normal a x=z then w x else 0 := by rw [canon,sum_filter]
  simp_rw [e]
  rw [sum_comm]
  change _ = (univ.filter _).sum w
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases eq : f x = g x
  · have v := (transport rf rg same x).mpr eq
    simp [A,eq,v]
  · have v := mt (transport rf rg same x).mp eq
    simp [A,eq,v]

theorem distanceOfDelta (a : Fin n → Fin c) (onto : Function.Surjective a) (w : Row n → ℕ)
    {f g : Col n} (rf : regular a f) (rg : regular a g) (j : Fin c) (diff : changeAt a f j ≠ changeAt a g j) :
    flipMass a w j ≤ distance w f g := by
  let F := fiber a j
  let L := univ.filter (fun x : Row n => Disjoint x F)
  let bill := fun x : Row n => min (w x) (w (x∪F))
  let paid := fun x : Row n => if f x≠g x then w x else 0
  have non : F.Nonempty := by obtain ⟨i,hi⟩ := onto j; exact ⟨i,mem_fiber.mpr hi⟩
  have h := endpointCharge univ L F non (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ => ⟨mem_univ _,mem_univ _⟩) paid bill
  have fl : flipMass a w j = L.sum bill := by simp only [flipMass,L,bill,F,sum_filter]
  have ds : distance w f g = univ.sum paid := by simp only [distance,paid,sum_filter]
  rw [fl,ds]
  apply h
  intro x hx
  have hd := (mem_filter.mp hx).2
  by_cases e : f x=g x
  · have top : f (x∪F) ≠ g (x∪F) := by
      intro same
      apply diff
      rw [←reg_step onto rf hd,←reg_step onto rg hd,value_eq_iff.mpr e,value_eq_iff.mpr same]
    simp [paid,bill,e,top]
  · simp [paid,bill,e]
end
end PEqualNP.Outside.L_meta_59376.Sample

namespace PEqualNP.Outside.L_meta_59376.Sample
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable section
open Classical
open PEqualNP

variable {n c : Nat}

def postedBit (i : Fin n) (x : Row n) : Bool := decide (i ∈ x)
def postedNeg (i : Fin n) (x : Row n) : Bool := !(postedBit i x)
def postedSame (e : Fin n × Fin n) (x : Row n) : Bool := postedBit e.1 x == postedBit e.2 x

def postedRaw (E : Finset (Fin n × Fin n)) : Finset (Col n) :=
  {fun _ => false, fun _ => true} ∪ univ.image postedBit ∪
    E.image postedSame ∪ E.image (fun e x => !(postedSame e x))

def postedNeed (E : Finset (Fin n × Fin n)) : Finset (Col n) :=
  univ.image postedNeg ∪ E.image (fun e x => postedNeg e.1 x && postedNeg e.2 x) ∪
    E.image (fun e x => postedBit e.1 x && postedNeg e.2 x) ∪
    E.image (fun e x => postedNeg e.1 x && postedBit e.2 x)

def postedBank (E : Finset (Fin n × Fin n)) (S : Row n) : Finset (Col n) :=
  postedRaw E ∪ S.image postedNeg

def postedKeeps (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (A : Finset (Row n)) : Prop :=
  ∀ (S : Row n) (p : Nat),
    let L := (postedBank E S).toList
    (∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ postedNeed E, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, a i = j) ∧ n+3*E.card-S.card ≤ p

def postedValid (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (D : Nat) (w : Row n → Nat) : Prop :=
  ∀ lost : Row n → Nat, (∑ x, lost x) < D →
    postedKeeps E a (univ.filter (fun x => lost x < w x))

private theorem asWord_injective : Function.Injective (GraphSampleDistance.asWord : GraphInversionSeeds.F n → Col n) := by
  intro f g eq
  funext t
  let x : Row n := univ.filter (fun i => t i = true)
  have xVal : (fun i => decide (i ∈ x)) = t := by
    funext i
    cases h : t i <;> simp [x, h]
  have point := congrFun eq x
  change f (fun i => decide (i ∈ x)) = g (fun i => decide (i ∈ x)) at point
  simpa only [xVal] using point

private theorem needImage (E : Finset (Fin n × Fin n)) :
    (GraphInversionSeeds.target E).image GraphSampleDistance.asWord = postedNeed E := by
  simp only [GraphInversionSeeds.target, postedNeed, image_union, image_image, Function.comp_def]
  rfl

private theorem rawImage (E : Finset (Fin n × Fin n)) :
    (GraphInversionSeeds.raw E).image GraphSampleDistance.asWord = postedRaw E := by
  have cross (e : Fin n × Fin n) : GraphSampleDistance.asWord (GraphInversionSeeds.xorBit e) = fun x => !(postedSame e x) := by
    funext x
    by_cases h : e.1 ∈ x <;> by_cases k : e.2 ∈ x <;>
      simp [GraphSampleDistance.asWord, GraphInversionSeeds.xorBit, postedSame, postedBit, h, k]
  simp only [GraphInversionSeeds.raw, postedRaw, image_union, image_insert, image_singleton, image_image,
    Function.comp_def, cross]
  rfl

private theorem bankEq (E : Finset (Fin n × Fin n)) (S : Row n) :
    GraphSeedSamples.bank E S = postedBank E S := by
  simp only [GraphSeedSamples.bank, postedBank, postedRaw]
  rfl

private theorem keepsEq (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c) (A : Finset (Row n)) :
    GraphSampleDistance.keeps A E a ↔ postedKeeps E a A := by
  simp only [GraphSampleDistance.keeps, GraphSampleDistance.fitsAt, GraphSampleDistance.wire, GraphSampleDistance.req, postedKeeps, GraphSeedSamples.cover, bankEq, needImage]

private def support (w : Row n → Nat) : Finset (Row n) := univ.filter (fun x => 0 < w x)

private theorem support_mem {w : Row n → Nat} {x : Row n} :
    x ∈ support w ↔ 0 < w x := by simp [support]

private theorem support_zero {w : Row n → Nat} {x : Row n} (h : x ∉ support w) : w x = 0 := by
  have hn := mt support_mem.mpr h
  omega

private theorem survivors (w lost : Row n → Nat) :
    (support w).filter (fun x => lost x < w x) = univ.filter (fun x => lost x < w x) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, support_mem]
  exact ⟨And.right, fun h => ⟨Nat.zero_lt_of_lt h, h⟩⟩

private theorem losses_iff (w : Row n → Nat) (d : Nat) (P : Finset (Row n) → Prop) :
    (∀ lost : Row n → Nat, (∑ x, lost x) ≤ d → P (univ.filter (fun x => lost x < w x))) ↔
    ∀ lost : Row n → Nat, (support w).sum lost ≤ d → P ((support w).filter (fun x => lost x < w x)) := by
  constructor
  · intro h lost budget
    let trim (x : Row n) := if x ∈ support w then lost x else 0
    have cost : (∑ x, trim x) = (support w).sum lost := by
      change (∑ x ∈ (univ : Finset (Row n)), if x ∈ support w then lost x else 0) = _
      rw [← Finset.sum_filter]
      simp
    have keep : univ.filter (fun x => trim x < w x) =
        (support w).filter (fun x => lost x < w x) := by
      ext x
      by_cases hx : x ∈ support w
      · simp [trim, hx]
      · simp [trim, hx, support_zero hx]
    exact keep ▸ h trim (cost.trans_le budget)
  · intro h lost budget
    rw [← survivors w lost]
    exact h lost ((sum_le_sum_of_subset (subset_univ _)).trans budget)

private theorem marginEq (w : Row n → Nat) (f g : GraphInversionSeeds.F n) :
    GraphSampleDistance.margin (support w) w f g = distance w (GraphSampleDistance.asWord f) (GraphSampleDistance.asWord g) := by
  unfold GraphSampleDistance.margin distance
  apply Finset.sum_subset
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x hx missed
    exact support_zero (fun h => missed (mem_filter.mpr ⟨h, (mem_filter.mp hx).2⟩))

private theorem flipsEq (a : Fin n → Fin c) (w : Row n → Nat) (j : Fin c) :
    ((support w).filter (fun x => Disjoint x (fiber a j) ∧ x ∪ fiber a j ∈ support w)).sum
      (fun x => min (w x) (w (x ∪ fiber a j))) = flipMass a w j := by
  calc
    _ = (univ.filter (fun x => Disjoint x (fiber a j))).sum
        (fun x => min (w x) (w (x ∪ fiber a j))) := by
      apply Finset.sum_subset
      · intro x hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
      · intro x hx missed
        by_cases h : x ∈ support w
        · have h' : x ∪ fiber a j ∉ support w :=
            fun y => missed (mem_filter.mpr ⟨h, (mem_filter.mp hx).2, y⟩)
          simp [support_zero h']
        · simp [support_zero h]
    _ = _ := by rw [Finset.sum_filter]; rfl

theorem postedValid_iff_distanceBounds (E : Finset (Fin n × Fin n)) (a : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective a)
    (conn : ∀ Z : Row n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, a i = a j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (w : Row n → Nat) :
    postedValid E a D w ↔ (∀ j, D ≤ flipMass a w j) ∧
      ∀ f g, compared (postedRaw E) (postedNeed E) f g → D ≤ distance w f g := by
  cases D with
  | zero => simp [postedValid]
  | succ d =>
    have crit := GraphSampleDistance.criterion n c E a onto sorted conn (support w) w d (fun _ h => support_mem.mp h)
    change (∀ lost : Row n → Nat, (support w).sum lost ≤ d →
        GraphSampleDistance.keeps ((support w).filter (fun x => lost x < w x)) E a) ↔
      (∀ j, d < ((support w).filter (fun x => Disjoint x (fiber a j) ∧
        x ∪ fiber a j ∈ support w)).sum (fun x => min (w x) (w (x ∪ fiber a j)))) ∧
      (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.target E, f ≠ g → d < GraphSampleDistance.margin (support w) w f g) ∧
      (∀ f ∈ GraphInversionSeeds.target E, ∀ g ∈ GraphInversionSeeds.raw E, d < GraphSampleDistance.margin (support w) w f g) at crit
    simp only [keepsEq, flipsEq, marginEq] at crit
    have loss := losses_iff w d (postedKeeps E a)
    rw [postedValid]
    simp only [Nat.lt_succ_iff]
    rw [loss, crit]
    constructor
    · rintro ⟨flips, targetPairs, rawPairs⟩
      refine ⟨flips, ?_⟩
      intro F G h
      simp only [compared, ← needImage E, ← rawImage E] at h
      obtain ⟨hf, hg | ⟨hg, ne⟩⟩ := h
      · obtain ⟨f, hfBase, rfl⟩ := mem_image.mp hf
        obtain ⟨g, hgBase, rfl⟩ := mem_image.mp hg
        exact rawPairs _ hfBase _ hgBase
      · obtain ⟨f, hfBase, rfl⟩ := mem_image.mp hf
        obtain ⟨g, hgBase, rfl⟩ := mem_image.mp hg
        exact targetPairs _ hfBase _ hgBase (fun eq => ne (congrArg GraphSampleDistance.asWord eq))
    · rintro ⟨flips, pairs⟩
      refine ⟨flips, ?_, ?_⟩
      · intro f hf g hg ne
        apply pairs
        simp only [compared, ← needImage E, ← rawImage E]
        exact ⟨mem_image_of_mem _ hf,
          Or.inr ⟨mem_image_of_mem _ hg, fun eq => ne (asWord_injective eq)⟩⟩
      · intro f hf g hg
        apply pairs
        simp only [compared, ← needImage E, ← rawImage E]
        exact ⟨mem_image_of_mem _ hf, Or.inl (mem_image_of_mem _ hg)⟩

theorem valid_iff_distanceBounds (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (sorted : ∀ e ∈ E, e.1 < e.2) (onto : Function.Surjective color)
    (conn : ∀ Z : Row n, (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (w : Row n → Nat) :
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
  valid D w ↔ (∀ j, D ≤ flipMass color w j) ∧
    ∀ f g, compared raw need f g → D ≤ distance w f g := by
  intro W bit neg same raw need keeps valid
  let : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have hBit : bit = (postedBit : Fin n → Row n → Bool) := by
    funext i x
    by_cases h : i ∈ x <;> simp [bit, postedBit, h]
  have hNeg : neg = (postedNeg : Fin n → Row n → Bool) := by
    funext i x
    simp [neg, hBit, postedNeg]
  have hSame : same = (postedSame : (Fin n × Fin n) → Row n → Bool) := by
    funext e x
    simp [same, hBit, postedSame]
  have hRaw : raw = postedRaw E := by
    ext f
    simp only [raw, postedRaw, mem_union, mem_insert, mem_singleton, mem_image, hBit, hSame]
    rfl
  have hNeed : need = postedNeed E := by
    ext f
    simp only [need, postedNeed, mem_union, mem_image, hBit, hNeg]
    rfl
  have hBank (S : Row n) : raw ∪ S.image neg = postedBank E S := by
    ext f
    simp only [postedBank, mem_union, mem_image, hRaw, hNeg]
  have hKeeps (A : Finset (Row n)) : keeps A ↔ postedKeeps E color A := by
    dsimp only [keeps, postedKeeps]
    apply forall_congr'
    intro S
    rw [hBank S, hNeed]
  have hValid : valid D w ↔ postedValid E color D w := by
    simp only [valid, postedValid, hKeeps]
    apply forall_congr'
    intro lost
    apply imp_congr_right
    intro _
    apply Iff.of_eq
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
  rw [hValid, hRaw, hNeed]
  exact postedValid_iff_distanceBounds E color sorted onto conn D w

end
end PEqualNP.Outside.L_meta_59376.Sample

namespace PEqualNP.Outside.L_meta_59376.Cube
open Finset
def profile : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => profile d (m/2) + profile d ((m+1)/2) + m%2

@[simp] lemma prof_even (d m : ℕ) : profile (d+1) (2*m) = 2*profile d m := by
  have e : (2*m+1)/2=m := by omega
  rw [profile,show (2*m)/2=m by omega,e,show (2*m)%2=0 by omega]
  omega

@[simp] lemma prof_odd (d m : ℕ) : profile (d+1) (2*m+1) = profile d m + profile d (m+1)+1 := by
  have e : (2*m+1)/2=m := by omega
  have f : (2*m+1+1)/2=m+1 := by omega
  have g : (2*m+1)%2 = 1 := by omega
  simp [profile,e,f,g]

lemma profile_split (d a b : ℕ) :
    profile (d+1) (a+b) ≤ profile d a + profile d b + Nat.dist a b := by
  induction d generalizing a b with
  | zero =>
    simp only [profile,Nat.zero_add]
    unfold Nat.dist
    omega
  | succ d ih =>
    obtain ⟨p,hp|hp⟩ : ∃ p, a=2*p ∨ a=2*p+1 := ⟨a/2,by omega⟩ <;>
      obtain ⟨q,hq|hq⟩ : ∃ q, b=2*q ∨ b=2*q+1 := ⟨b/2,by omega⟩ <;> subst a b
    · rw [show 2*p+2*q=2*(p+q) by omega, prof_even, prof_even, prof_even]
      have h := ih p q
      simp only [Nat.dist] at *
      omega
    · rw [show 2*p+(2*q+1)=2*(p+q)+1 by omega, prof_odd, prof_even, prof_odd]
      have h := ih p q
      have h' := ih p (q+1)
      rw [←Nat.add_assoc] at h'
      simp only [Nat.dist] at *
      omega
    · rw [show 2*p+1+2*q=2*(p+q)+1 by omega, prof_odd, prof_odd, prof_even]
      have h := ih p q
      have h' := ih (p+1) q
      rw [show p+1+q=p+q+1 by omega] at h'
      simp only [Nat.dist] at *
      omega
    · rw [show 2*p+1+(2*q+1)=2*(p+q+1) by omega, prof_even, prof_odd, prof_odd]
      have h := ih (p+1) q
      have h' := ih p (q+1)
      rw [show p+1+q=p+q+1 by omega] at h
      rw [←Nat.add_assoc] at h'
      simp only [Nat.dist] at *
      omega

end PEqualNP.Outside.L_meta_59376.Cube

namespace PEqualNP.Outside.L_meta_59376.Cube

lemma profile_period (d m : ℕ) : profile d (m+2^d) = profile d m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ]
    have a : (m+2^d*2)/2=m/2+2^d := by omega
    have b : (m+2^d*2+1)/2=(m+1)/2+2^d := by omega
    have r : (m+2^d*2)%2 = m%2 := by omega
    simp only [profile,a,b,r,ih]

lemma profile_mul_period (d m q : ℕ) : profile d (m+q*2^d) = profile d m := by
  induction q with
  | zero => simp
  | succ q ih => simpa [Nat.succ_mul,←Nat.add_assoc,profile_period] using ih

lemma profile_residue (d m : ℕ) : profile d m = profile d (m%2^d) := by
  conv_lhs => rw [←Nat.mod_add_div m (2^d),Nat.mul_comm (2^d)]
  exact profile_mul_period ..

lemma profile_reflect (d m : ℕ) (hm : m ≤ 2^d) :
    profile d (2^d-m) = profile d m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ] at *
    obtain ⟨p,hp|hp⟩ : ∃ p, m=2*p ∨ m=2*p+1 := ⟨m/2,by omega⟩ <;> subst m
    · rw [show 2^d*2-2*p = 2*(2^d-p) by omega,prof_even,prof_even,ih _ (by omega)]
    · rw [show 2^d*2-(2*p+1) = 2*(2^d-(p+1))+1 by omega,prof_odd,prof_odd,
        show 2^d-(p+1)+1=2^d-p by omega,ih _ (by omega),ih _ (by omega),Nat.add_comm (profile d (p+1))]

lemma profile_step (d m : ℕ) (hm : m ≤ 2^d) : profile (d+1) m = profile d m + m := by
  induction d generalizing m with
  | zero => norm_num at hm; interval_cases m <;> decide
  | succ d ih =>
    rw [pow_succ] at hm
    obtain ⟨p,hp|hp⟩ : ∃ p, m=2*p ∨ m=2*p+1 := ⟨m/2,by omega⟩ <;> subst m
    · simp only [prof_even,ih p (by omega)]; omega
    · simp only [prof_odd,ih p (by omega),ih (p+1) (by omega)]; omega

end PEqualNP.Outside.L_meta_59376.Cube

namespace PEqualNP.Outside.L_meta_59376.Cube
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Weight (I : Type) := Finset I → ℕ
def total (w : Weight I) := ∑ x, w x
def jump (w : Weight I) (i : I) (x : Finset I) := if i ∈ x then 0 else Nat.dist (w x) (w (insert i x))
def variation (w : Weight I) (i : I) := ∑ x, jump w i x
def half (w : Weight I) (i : I) (hi : Bool) (x : Finset I) :=
  if i ∈ x then 0 else if hi then max (w x) (w (insert i x)) else min (w x) (w (insert i x))

private lemma splitCube (i : I) (f : Weight I) :
    ∑ x, f x = ∑ x ∈ (univ.erase i).powerset, (f x + f (insert i x)) := by
  have eq : (univ : Finset (Finset I)) = (insert i (univ.erase i)).powerset := by simp
  rw [eq, sum_powerset_insert (by simp),sum_add_distrib]

private lemma absent {i : I} {x : Finset I} (hx : x ∈ (univ.erase i).powerset) : i ∉ x :=
  fun h => notMem_erase _ _ (mem_powerset.mp hx h)

lemma half_total (w : Weight I) (i : I) :
    total (half w i true) + total (half w i false) = total w := by
  unfold total
  rw [←sum_add_distrib, splitCube i, splitCube i w]
  apply sum_congr rfl
  intro x hx
  simp [half,absent hx]

lemma half_difference (w : Weight I) (i : I) :
    total (half w i true) = total (half w i false) + variation w i := by
  unfold total variation
  rw [←sum_add_distrib, splitCube i, splitCube i (fun x => half w i false x + jump w i x)]
  apply sum_congr rfl
  intro x hx
  simp [half,jump,absent hx,Nat.dist]
  omega

lemma half_other (w : Weight I) {i j : I} (ne : j ≠ i) :
    variation (half w i true) j + variation (half w i false) j ≤ variation w j := by
  unfold variation
  rw [←sum_add_distrib,splitCube i,splitCube i (jump w j)]
  apply sum_le_sum
  intro x hx
  have hi := absent hx
  by_cases hj : j ∈ x
  · simp [jump,hj]
  have hj' : j ∉ insert i x := by simp [ne,hj]
  have hi' : i ∉ insert j x := by simp [ne.symm,hi]
  simp only [jump,hj,hj',ite_false,half,hi,hi',Bool.false_eq_true,ite_true]
  rw [Finset.insert_comm j i]
  simp [hi,hi',Nat.dist]
  omega

lemma cut_profile (w : Weight I) (J : Finset I) : profile J.card (total w) ≤ ∑ j ∈ J, variation w j := by
  induction J using Finset.induction_on generalizing w with
  | empty => simp [profile]
  | @insert i J h ih =>
    rw [card_insert_of_notMem h,sum_insert h]
    have p := profile_split J.card (total (half w i true)) (total (half w i false))
    rw [half_total, Nat.dist_eq_sub_of_le_right (by have hh := half_difference w i; omega),
      show total (half w i true)-total (half w i false) = variation w i by rw [half_difference]; omega] at p
    have a := ih (half w i true)
    have b := ih (half w i false)
    have v := sum_le_sum (s:=J) (fun j hj => half_other w (i:=i) (j:=j) (fun e => h (e ▸ hj)))
    rw [sum_add_distrib] at v
    omega

end
end PEqualNP.Outside.L_meta_59376.Cube

namespace PEqualNP.Outside.L_meta_59376.Cube
open Finset PEqualNP.Outside.L_meta_59376.Sample

noncomputable section
open Classical

variable {n c : ℕ}

def axes (a : Fin n → Fin c) (z : Row n) : Finset (Fin c) :=
  univ.filter (fun j => Disjoint z (fiber a j))

@[simp] theorem mem_axes {a : Fin n → Fin c} {z : Row n} {j : Fin c} :
    j ∈ axes a z ↔ Disjoint z (fiber a j) := by simp [axes]

def restore (a : Fin n → Fin c) (z : Row n) (S : Finset (Fin c)) : Row n :=
  z ∪ S.biUnion (fiber a)

@[simp] theorem restore_empty (a : Fin n → Fin c) (z : Row n) :
    restore a z ∅ = z := by simp [restore]

theorem restore_insert (a : Fin n → Fin c) (z : Row n) (S : Finset (Fin c)) (j : Fin c) :
    restore a z (insert j S) = restore a z S ∪ fiber a j := by
  simp [restore, union_assoc, union_comm]

theorem full_subset_axes_normal (a : Fin n → Fin c) (x : Row n) :
    full a x ⊆ axes a (normal a x) := by
  intro j hj
  exact mem_axes.mpr (disjoint_left.mpr fun _ hi hf =>
    (mem_normal.mp hi).2 (by rw [mem_fiber.mp hf]; exact mem_full.mp hj))

theorem restore_normal_full (a : Fin n → Fin c) (x : Row n) :
    restore a (normal a x) (full a x) = x := by
  ext i
  simp only [restore, mem_union, mem_biUnion]
  constructor
  · rintro (hn | ⟨j, hj, hi⟩)
    · exact (mem_normal.mp hn).1
    · exact mem_full.mp hj hi
  · intro hi
    by_cases hf : fiber a (a i) ⊆ x
    · exact Or.inr ⟨a i, mem_full.mpr hf, mem_fiber.mpr rfl⟩
    · exact Or.inl (mem_normal.mpr ⟨hi,hf⟩)

theorem restore_disjoint_iff {a : Fin n → Fin c} (onto : Function.Surjective a)
    (z : Row n) (S : Finset (Fin c)) (j : Fin c) :
    Disjoint (restore a z S) (fiber a j) ↔ Disjoint z (fiber a j) ∧ j ∉ S := by
  constructor
  · intro dis
    refine ⟨dis.mono_left subset_union_left, ?_⟩
    intro hj
    obtain ⟨i, hi⟩ := onto j
    exact disjoint_left.mp dis (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_fiber.mpr hi⟩))
      (mem_fiber.mpr hi)
  · rintro ⟨hz,hj⟩
    apply disjoint_left.mpr
    intro i hi hf
    rcases mem_union.mp hi with hm|hm
    · exact disjoint_left.mp hz hm hf
    · obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hm
      exact hj ((mem_fiber.mp hm).symm.trans (mem_fiber.mp hf) ▸ hk)

theorem restore_faces {a : Fin n → Fin c} (onto : Function.Surjective a)
    {z : Row n} (fixed : normal a z = z) {S : Finset (Fin c)} (ok : S ⊆ axes a z) :
    normal a (restore a z S) = z ∧ full a (restore a z S) = S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [restore_empty]
    refine ⟨fixed, ?_⟩
    ext j
    simp only [mem_full, notMem_empty, iff_false]
    rw [←fixed]
    exact no_full_normal onto z j
  | @insert j S hj ih =>
    obtain ⟨hn,hf⟩ := ih (fun _ hk => ok (mem_insert_of_mem hk))
    have hz : Disjoint z (fiber a j) := mem_axes.mp (ok (mem_insert_self _ _))
    have hd := (restore_disjoint_iff onto z S j).2 ⟨hz,hj⟩
    rw [restore_insert, normal_union hd, full_union, hn, hf]
    exact ⟨rfl,rfl⟩

def fiberWeight (a : Fin n → Fin c) (w : Row n → ℕ) (z : Row n) : Weight (Fin c) :=
  fun S => if normal a z = z ∧ S ⊆ axes a z then w (restore a z S) else 0

def localOverlap (w : Weight (Fin c)) (j : Fin c) : ℕ :=
  ∑ S, if j ∈ S then 0 else min (w S) (w (insert j S))

theorem fiberWeight_total {a : Fin n → Fin c} (onto : Function.Surjective a)
    (w : Row n → ℕ) (z : Row n) :
    total (fiberWeight a w z) = canon a w z := by
  by_cases fixed : normal a z = z
  · unfold total fiberWeight canon
    simp only [fixed, true_and]
    rw [← sum_filter]
    refine Finset.sum_bij (fun S _ => restore a z S) ?_ ?_ ?_ ?_
    · intro S h
      exact mem_filter.mpr ⟨mem_univ _,(restore_faces onto fixed (mem_filter.mp h).2).1⟩
    · intro S hS T hT eq
      have aS := (restore_faces onto fixed (mem_filter.mp hS).2).2
      have aT := (restore_faces onto fixed (mem_filter.mp hT).2).2
      rw [eq, aT] at aS
      exact aS.symm
    · intro x hx
      have h := (mem_filter.mp hx).2
      refine ⟨full a x, ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,h ▸ full_subset_axes_normal a x⟩
      · rw [← h, restore_normal_full]
    · intros
      rfl
  · have empty : univ.filter (fun x => normal a x = z) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro x _ h
      rw [← h] at fixed
      exact fixed (normal_normal onto x)
    simp [total, fiberWeight, fixed, canon, empty]

theorem flipMass_split {a : Fin n → Fin c} (onto : Function.Surjective a)
    (w : Row n → ℕ) (j : Fin c) :
    flipMass a w j = ∑ z, localOverlap (fiberWeight a w z) j := by
  let v (x : Row n) := if Disjoint x (fiber a j) then min (w x) (w (x ∪ fiber a j)) else 0
  have localEq (z : Row n) (S : Finset (Fin c)) :
      fiberWeight a v z S =
        if j ∈ S then 0 else min (fiberWeight a w z S) (fiberWeight a w z (insert j S)) := by
    by_cases hz : normal a z = z
    · by_cases hs : S ⊆ axes a z
      · by_cases hj : j ∈ S
        · have hn : ¬ Disjoint (restore a z S) (fiber a j) :=
            fun e => (restore_disjoint_iff onto z S j).mp e |>.2 hj
          simp [fiberWeight, hz, hs, hj, v, hn]
        · by_cases ha : j ∈ axes a z
          · have hd := (restore_disjoint_iff onto z S j).mpr ⟨mem_axes.mp ha,hj⟩
            simp [fiberWeight, hz, hs, hj, v, hd, insert_subset_iff.mpr ⟨ha,hs⟩,restore_insert]
          · have hn : ¬ Disjoint (restore a z S) (fiber a j) :=
              fun e => ha (mem_axes.mpr ((restore_disjoint_iff onto z S j).mp e).1)
            have hp : ¬ insert j S ⊆ axes a z := fun h => ha (h (mem_insert_self _ _))
            simp [fiberWeight, hz, hs, hj, v, hn, hp]
      · simp [fiberWeight, hz, hs]
    · simp [fiberWeight, hz]
  calc
    flipMass a w j = ∑ x, v x := rfl
    _ = ∑ z, canon a v z := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
        (g := normal a) (fun _ _ => mem_univ _) v
    _ = ∑ z, localOverlap (fiberWeight a w z) j := by
      apply sum_congr rfl
      intro z _
      rw [← fiberWeight_total onto]
      exact sum_congr rfl (fun S _ => localEq z S)

end
end PEqualNP.Outside.L_meta_59376.Cube

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset
variable {c : ℕ}
def rank (ord : Fin c ≃ Fin c) (A : Finset (Fin c)) (j : Fin c) :=
  (A.filter fun i => ord i < ord j).card
def code (ord : Fin c ≃ Fin c) (A S : Finset (Fin c)) :=
  ∑ j∈S, 2^(rank ord A j)
def quota (m N k : ℕ) := m/N + if k < m%N then 1 else 0

lemma rankStrict (o : Fin c ≃ Fin c) (A : Finset (Fin c)) {i j} (hi : i∈A) (lt : o i < o j) :
    rank o A i < rank o A j := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun k h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans lt⟩,?_⟩
  intro eq
  have mem : i∈A.filter (fun k => o k<o j) := mem_filter.mpr ⟨hi,lt⟩
  rw [←eq] at mem
  exact (lt_irrefl _ (mem_filter.mp mem).2)

lemma rankInj (o : Fin c ≃ Fin c) (A : Finset (Fin c)) : Set.InjOn (rank o A) A := by
  intro i hi j hj eq
  rcases lt_trichotomy (o i) (o j) with h|h|h
  · exact ((rankStrict o A hi h).ne eq).elim
  · exact o.injective h
  · exact ((rankStrict o A hj h).ne eq.symm).elim

lemma rankBound (o : Fin c ≃ Fin c) (A : Finset (Fin c)) {j} (hj : j∈A) : rank o A j < A.card := by
  apply card_lt_card
  exact filter_ssubset.mpr ⟨j,hj,lt_irrefl _⟩

lemma codeBits (o : Fin c ≃ Fin c) {A S : Finset (Fin c)} (ss : S⊆A) :
    (code o A S).bitIndices.toFinset = S.image (rank o A) := by
  rw [←Finset.toFinset_bitIndices_sum_two_pow (S.image (rank o A)),sum_image ((rankInj o A).mono ss)]
  rfl

lemma codeBit (o : Fin c ≃ Fin c) {A S : Finset (Fin c)} (ss : S⊆A) {j} (hj : j∈A) :
    (code o A S).testBit (rank o A j) = true ↔ j∈S := by
  rw [←Nat.mem_bitIndices,←List.mem_toFinset,codeBits o ss]
  constructor
  · rintro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact (rankInj o A (ss hi) hj eq) ▸ hi
  · exact mem_image_of_mem _

lemma codeInj (o : Fin c ≃ Fin c) (A : Finset (Fin c)) : Set.InjOn (code o A) A.powerset := by
  intro s hs t ht eq
  have ss := mem_powerset.mp hs
  have st := mem_powerset.mp ht
  ext j
  by_cases hj : j∈A
  · rw [←codeBit o ss hj,←codeBit o st hj,eq]
  · exact ⟨fun h => (hj (ss h)).elim,fun h => (hj (st h)).elim⟩

lemma codeRange (o : Fin c ≃ Fin c) (A : Finset (Fin c)) :
    A.powerset.image (code o A) = range (2^A.card) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hk
    apply mem_range.mpr
    have ss := mem_powerset.mp hS
    have bd := Finset.sum_le_sum_of_subset (f:=fun j : ℕ => 2^j)
      (show S.image (rank o A) ⊆ range A.card from fun t ht => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
        exact mem_range.mpr (rankBound o A (ss hj)))
    rw [sum_image ((rankInj o A).mono ss)] at bd
    have hh : (∑ j∈range A.card, 2^j) + 1 = 2^A.card := by
      induction A.card with
      | zero => simp
      | succ q ih => rw [sum_range_succ,pow_succ]; omega
    unfold code; omega
  · simp [card_image_of_injOn (codeInj o A)]

lemma quotaSum (M N : ℕ) (pos : 0<N) : ∑ k∈range N, quota M N k = M := by
  have ml := Nat.mod_lt M pos
  have eq : (range N).filter (fun k => k < M%N) = range (M%N) := by
    ext k; simp only [mem_filter,mem_range]; omega
  have dm := Nat.div_add_mod M N
  simp [quota,sum_add_distrib,eq]
  omega

lemma totalCode (o : Fin c ≃ Fin c) (M : ℕ) (A : Finset (Fin c)) :
    ∑ S∈A.powerset, quota M (2^A.card) (code o A S) = M := by
  have hh := quotaSum M (2^A.card) (Nat.two_pow_pos _)
  rw [←codeRange o A,sum_image (codeInj o A)] at hh
  exact hh
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

def bank (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c) (x : Row n) :=
  let z := normal a x
  let A := axes a z
  quota (M z) (2^A.card) (code o A (A.filter (fun j => fiber a j ⊆ x)))

def localBank (o : Fin c ≃ Fin c) (A : Finset (Fin c)) (m : ℕ) (S : Finset (Fin c)) :=
  if S⊆A then quota m (2^A.card) (code o A S) else 0

theorem bankAsFull (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c) (x : Row n) :
    bank a M o x = quota (M (normal a x)) (2^(axes a (normal a x)).card)
      (code o (axes a (normal a x)) (full a x)) := by
  have h : (axes a (normal a x)).filter (fun j => fiber a j ⊆ x) = full a x := by
    ext j
    constructor
    · exact fun hh => mem_full.mpr (mem_filter.mp hh).2
    · exact fun hh => mem_filter.mpr ⟨full_subset_axes_normal a x hh,mem_full.mp hh⟩
  simp [bank,h]

theorem bankFibers (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Fin c ≃ Fin c) (z : Row n) :
    fiberWeight a (bank a M o) z = localBank o (axes a z) (M z) := by
  funext S
  by_cases h : normal a z=z
  · by_cases ss : S⊆axes a z
    · obtain ⟨hn,hf⟩ := restore_faces onto h ss
      simp [fiberWeight,h,ss,bankAsFull,hn,hf,localBank]
    · simp [fiberWeight,h,ss,localBank]
  · simp [fiberWeight,h,localBank,supp z h,quota]

theorem bankCanon (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Fin c ≃ Fin c) :
    canon a (bank a M o) = M := by
  funext z
  rw [←fiberWeight_total onto,bankFibers a onto M supp]
  unfold total localBank
  rw [←sum_filter]
  have h : univ.filter (fun S => S ⊆ axes a z) = (axes a z).powerset := by ext; simp
  rw [h]
  exact totalCode o (M z) (axes a z)

lemma quotaDecreasing (m N x y : ℕ) (xy : x≤y) : quota m N y ≤ quota m N x := by
  unfold quota
  split_ifs <;> omega

theorem bankDecreasing (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c) (x : Row n)
    (j : Fin c) (dis : Disjoint x (fiber a j)) :
    bank a M o (x∪fiber a j) ≤ bank a M o x := by
  rw [bankAsFull,bankAsFull,normal_union dis,full_union]
  apply quotaDecreasing
  exact sum_le_sum_of_subset (subset_insert j _)

theorem localDecreasing (o : Fin c ≃ Fin c) (A : Finset (Fin c)) (m : ℕ) (S : Finset (Fin c)) (j : Fin c) :
    localBank o A m (insert j S) ≤ localBank o A m S := by
  by_cases ss : insert j S⊆A
  · have hh := (insert_subset_iff.mp ss).2
    simp only [localBank,ss,hh,ite_true]
    exact quotaDecreasing _ _ _ _ (sum_le_sum_of_subset (subset_insert j _))
  · simp [localBank,ss]
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Cube
def pairs (m i : ℕ) := m / 2^(i+1) * 2^i + (m % 2^(i+1) - 2^i)

theorem profileIncrement (d m : ℕ) :
    profile (d+1) m = profile d m + min (m % 2^(d+1)) (2^(d+1)-m % 2^(d+1)) := by
  let H := 2^d
  let r := m % (H*2)
  have hr : r < H*2 := Nat.mod_lt _ (by dsimp [H]; positivity)
  have h1 : profile (d+1) m = profile (d+1) r := by simpa [r,H,pow_succ] using profile_residue (d+1) m
  have h0 : profile d m = profile d r := by
    rw [profile_residue d m,profile_residue d r]
    simp [r,H]
  rw [h1,h0,pow_succ]
  change profile (d+1) r = profile d r + min r (H*2-r)
  by_cases lo : r≤H
  · rw [min_eq_left (by omega),profile_step d r lo]
  · set s := r-H
    have hs : s≤H := by omega
    have rs : r=s+2^d := by change r=s+H; omega
    have sym := profile_reflect (d:=d) (m:=s) hs
    have er : H*2-r=H-s := by omega
    rw [min_eq_right (by omega),←profile_reflect (d:=d+1) (m:=r) (by rw [pow_succ]; exact hr.le),pow_succ,er,
      profile_step d _ (by change H-s≤H; omega),sym]
    exact congrArg (fun q => q+(H-s)) ((profile_period d s).symm.trans (congrArg (profile d) rs.symm))

theorem pairsProfile (d m : ℕ) :
    profile d m + 2*(∑ i∈range d, pairs m i) = d*m := by
  induction d with
  | zero => simp [profile]
  | succ d ih =>
    have edge : min (m % 2^(d+1)) (2^(d+1)-m%2^(d+1)) + 2*pairs m d = m := by
      have e := Nat.mod_add_div m (2^(d+1))
      have bound := Nat.mod_lt m (Nat.two_pow_pos (d+1))
      unfold pairs
      simp only [pow_succ] at e bound ⊢
      rw [show 2^d*2*(m/(2^d*2)) = 2*(m/(2^d*2)*2^d) by ring] at e
      omega
    calc
      _ = d*m+m := by rw [profileIncrement,sum_range_succ]; omega
      _ = (d+1)*m := (Nat.succ_mul d m).symm

lemma bitIff (m i : ℕ) : m.testBit i = true ↔ 2^i ≤ m % 2^(i+1) := by
  let h := 2^i
  have pos : 0<h := Nat.two_pow_pos _
  have lt := Nat.mod_lt m (show 0<h*2 by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,pow_succ,←Nat.mod_mul_right_div_self]
  change m % (h*2) / h = 1 ↔ h ≤ (m % (h*2))
  have one : m % (h*2) / h < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have iff : 1 ≤ m % (h*2) / h ↔ h ≤ (m % (h*2)) := by rw [Nat.le_div_iff_mul_le pos,one_mul]
  omega

def countBits (m i : ℕ) := ∑ k∈range m, if k.testBit i then 1 else 0

theorem countBits_eq (m i : ℕ) : countBits m i = pairs m i := by
  let H := 2^i
  let P := H*2
  have hp : 0<P := by dsimp [P,H]; positivity
  have e (k) : k.testBit i = true ↔ H≤k%P := by simpa [H,P,pow_succ] using bitIff k i
  have shift (q r : ℕ) : countBits (q*P+r) i = countBits (q*P) i + countBits r i := by
    unfold countBits
    rw [sum_range_add]
    congr 1
    apply sum_congr rfl
    intro x _
    simp only [e,Nat.mul_add_mod_self_right]
  have init (r : ℕ) (hr : r≤P) : countBits r i = r-H := by
    unfold countBits
    have hh : (range r).filter (fun k => k.testBit i) = Ico H r := by
      ext k; simp only [mem_filter,mem_range,mem_Ico,e]
      constructor
      · rintro ⟨a,b⟩; rw [Nat.mod_eq_of_lt (a.trans_le hr)] at b; exact ⟨b,a⟩
      · rintro ⟨a,b⟩; exact ⟨b,by simpa [Nat.mod_eq_of_lt (b.trans_le hr)] using a⟩
    simp [hh]
  have complete (q : ℕ) : countBits (q*P) i = q*H := by
    induction q with
    | zero => simp [countBits]
    | succ q ih =>
      rw [Nat.succ_mul,shift,ih,init P le_rfl,Nat.succ_mul]
      dsimp [P]; omega
  have ee := Nat.div_add_mod m P
  calc
    countBits m i = countBits (m/P*P + m%P) i := by rw [Nat.mul_comm (m/P),ee]
    _ = m/P*H + (m%P-H) := by rw [shift,complete,init _ (Nat.mod_lt _ hp).le]
    _ = pairs m i := by simp [pairs,P,H,pow_succ]
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

lemma bitQuota (m d i : ℕ) (hi : i<d) :
    (∑ k ∈ range (2^d), if k.testBit i then quota m (2^d) k else 0) = pairs m i := by
  let N := 2^d
  have pos : 0<N := Nat.two_pow_pos _
  have periodic (q k : ℕ) : (q*N+k).testBit i = k.testBit i := by
    have h1 := Nat.testBit_mod_two_pow (q*N+k) d i
    have h2 := Nat.testBit_mod_two_pow k d i
    simp only [hi,decide_true,Bool.true_and] at h1 h2
    change ((q*N+k)%N).testBit i = _ at h1
    rw [Nat.mul_add_mod_self_right] at h1
    exact h1.symm.trans h2
  have split (q r : ℕ) : countBits (q*N+r) i = countBits (q*N) i + countBits r i := by
    unfold countBits
    rw [sum_range_add]
    simp only [periodic]
  have blocks (q : ℕ) : countBits (q*N) i = q*countBits N i := by
    induction q with
    | zero => simp [countBits]
    | succ q ih => rw [Nat.succ_mul,split,ih,Nat.succ_mul]
  have expand (k : ℕ) : (if k.testBit i then quota m N k else 0) =
      (m/N)*(if k.testBit i then 1 else 0) + (if k < m%N then (if k.testBit i then 1 else 0) else 0) := by
    cases b : k.testBit i <;> by_cases h : k < m%N <;> simp [quota,h]
  change (∑ k∈range N, if k.testBit i then quota m N k else 0) = _
  simp_rw [expand]
  rw [sum_add_distrib,←mul_sum]
  have rem := Nat.mod_lt m pos
  have small : (range N).filter (fun k => k < m%N) = range (m%N) := by ext k; simp only [mem_range,mem_filter]; omega
  have rest : (∑ k∈range N, if k < m%N then (if k.testBit i then 1 else 0) else 0) = countBits (m%N) i := by
    rw [←sum_filter,small]
    rfl
  rw [rest]
  change (m/N)*countBits N i + countBits (m%N) i = pairs m i
  rw [←blocks,←split,Nat.mul_comm (m/N),Nat.div_add_mod,countBits_eq]

lemma localAsUpper (o : Fin c ≃ Fin c) (A : Finset (Fin c)) (m : ℕ) (j : Fin c) :
    localOverlap (localBank o A m) j =
      ∑ S∈A.powerset, if j ∈ S then quota m (2^A.card) (code o A S) else 0 := by
  let w := localBank o A m
  have all : localOverlap w j = ∑ s : Finset (Fin c), if j∈s then w s else 0 := by
    have e : (univ : Finset (Finset (Fin c))) = (insert j (univ.erase j)).powerset := by simp
    unfold localOverlap
    rw [e,sum_powerset_insert (by simp),sum_powerset_insert (by simp)]
    have lo : ∀ s∈(univ.erase j).powerset, j ∉ s :=
      fun s hs h => notMem_erase _ _ (mem_powerset.mp hs h)
    simp only [mem_insert_self,ite_true,sum_const_zero,add_zero]
    have L : (∑ s∈(univ.erase j).powerset, if j∈s then 0 else min (w s) (w (insert j s))) =
        ∑ s∈(univ.erase j).powerset, w (insert j s) :=
      sum_congr rfl (fun s hs => by rw [ite_eq_right (lo s hs), min_eq_right (localDecreasing o A m s j)])
    have R : (∑ s∈(univ.erase j).powerset, if j∈s then w s else 0) = 0 :=
      sum_eq_zero (fun s hs => ite_eq_right (lo s hs))
    rw [L,R,zero_add]
  rw [all]
  have hsum (s : Finset (Fin c)) : (if j∈s then w s else 0) =
      if s⊆A then (if j∈s then quota m (2^A.card) (code o A s) else 0) else 0 := by
    by_cases js : j∈s <;> by_cases sa : s⊆A <;> simp [w,localBank,js,sa]
  simp_rw [hsum]
  rw [←sum_filter]
  congr 1
  ext s
  simp

theorem localOverlap_eq (o : Fin c ≃ Fin c) (A : Finset (Fin c)) (m : ℕ) (j : Fin c) :
    localOverlap (localBank o A m) j = if j∈A then pairs m (rank o A j) else 0 := by
  rw [localAsUpper]
  by_cases hj : j∈A
  · rw [ite_eq_left hj]
    have rhs := bitQuota m A.card (rank o A j) (rankBound o A hj)
    rw [←codeRange o A,sum_image (codeInj o A)] at rhs
    rw [←rhs]
    apply sum_congr rfl
    intro s hs
    simp only [codeBit o (mem_powerset.mp hs) hj]
  · rw [ite_eq_right hj]
    apply sum_eq_zero
    intro s hs
    simp [show j∉s from fun he => hj (mem_powerset.mp hs he)]

theorem bankOverlap (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Fin c ≃ Fin c) (j : Fin c) :
    flipMass a (bank a M o) j = ∑ z, if j∈axes a z then pairs (M z) (rank o (axes a z) j) else 0 := by
  rw [flipMass_split onto]
  apply sum_congr rfl
  intro z _
  rw [bankFibers a onto M supp,localOverlap_eq]
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

def capacity (a : Fin n → Fin c) (M : Row n → ℕ) (T : Finset (Fin c)) :=
  ∑ z, ∑ i∈range ((axes a z ∩ T).card), pairs (M z) i

lemma overlapTotal (w : Weight (Fin c)) (j : Fin c) :
    2*localOverlap w j + variation w j = total w := by
  have eq : localOverlap w j = total (half w j false) := by simp [localOverlap,total,half]
  rw [eq,←half_total w j,half_difference (w:=w) (i:=j)]
  omega

theorem cubeCut (w : Weight (Fin c)) (J : Finset (Fin c)) :
    ∑ j∈J, localOverlap w j ≤ ∑ i∈range J.card, pairs (total w) i := by
  have mass : 2*(∑ j∈J,localOverlap w j) + (∑ j∈J,variation w j) = J.card*total w := by
    rw [mul_sum,←sum_add_distrib]
    simp_rw [overlapTotal]
    simp
  have h := cut_profile w J
  have p := pairsProfile J.card (total w)
  omega

theorem singleCut (a : Fin n → Fin c) (onto : Function.Surjective a) (w : Row n → ℕ)
    (T : Finset (Fin c)) : ∑ j∈T, flipMass a w j ≤ capacity a (canon a w) T := by
  simp_rw [flipMass_split onto]
  rw [sum_comm]
  unfold capacity
  apply sum_le_sum
  intro z _
  have zero {j : Fin c} (h : j∉axes a z) : localOverlap (fiberWeight a w z) j = 0 := by
    apply sum_eq_zero
    intro s _
    have ss : ¬ insert j s ⊆ axes a z := fun he => h (he (mem_insert_self _ _))
    simp [fiberWeight,ss]
  have e : (∑ j∈T, localOverlap (fiberWeight a w z) j) = ∑ j∈axes a z ∩ T, localOverlap (fiberWeight a w z) j := by
    symm
    apply sum_subset inter_subset_right
    intro j hj hn
    exact zero (fun x => hn (mem_inter.mpr ⟨x,hj⟩))
  rw [e,←fiberWeight_total onto]
  exact cubeCut _ _

lemma coherentOverlap {I : Type} [Fintype I] (a : Fin n → Fin c) (B : I → Row n → ℕ)
    (coherent : ∀ j x, Disjoint x (fiber a j) →
      (∀ i, B i x ≤ B i (x∪fiber a j)) ∨ (∀ i, B i (x∪fiber a j) ≤ B i x))
    (j : Fin c) : flipMass a (fun x => ∑ i, B i x) j = ∑ i, flipMass a (B i) j := by
  unfold flipMass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases dis : Disjoint x (fiber a j)
  · simp only [ite_eq_left dis]
    rcases coherent j x dis with low|high
    · simp_rw [min_eq_left (sum_le_sum (fun i _ => low i)),min_eq_left (low _)]
    · simp_rw [min_eq_right (sum_le_sum (fun i _ => high i)),min_eq_right (high _)]
  · simp [dis]

theorem familyCut {k : ℕ} (a : Fin n → Fin c) (onto : Function.Surjective a) (B : Fin k → Row n → ℕ)
    (M : Row n → ℕ) (Q : Fin c → ℕ) (pos : 0<k) (same : ∀ i, canon a (B i) = M)
    (coherent : ∀ j x, Disjoint x (fiber a j) →
      (∀ i, B i x ≤ B i (x∪fiber a j)) ∨ (∀ i, B i (x∪fiber a j) ≤ B i x))
    (achieve : ∀ j, k*Q j ≤ flipMass a (fun x => ∑ i, B i x) j) (T : Finset (Fin c)) :
    ∑ j∈T, Q j ≤ capacity a M T := by
  refine Nat.le_of_mul_le_mul_left ?_ pos
  calc
    k * (∑ j∈T,Q j) = ∑ j∈T,k*Q j := mul_sum ..
    _ ≤ ∑ j∈T, flipMass a (fun x => ∑ i,B i x) j := sum_le_sum (fun j _ => achieve j)
    _ = ∑ i, ∑ j∈T, flipMass a (B i) j := by simp_rw [coherentOverlap a B coherent]; rw [sum_comm]
    _ ≤ ∑ _ : Fin k, capacity a M T := sum_le_sum (fun i _ => same i ▸ singleCut a onto (B i) T)
    _ = k*capacity a M T := by simp
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

def marginal (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c) (j : Fin c) :=
  ∑ z, if j∈axes a z then pairs (M z) (rank o (axes a z) j) else 0
def horizon (c mass : ℕ) := Nat.factorial (c-1) * (max 1 mass)^(c-1)
def Cover (a : Fin n → Fin c) (M : Row n → ℕ) (Q : Fin c → ℕ) :=
  ∃ (b : Fin (max 1 c) → ℕ) (ord : Fin (max 1 c) → (Fin c ≃ Fin c)),
    let K := ∑ i, b i
    0<K ∧ K≤horizon c (∑ z,M z) ∧ ∀ j, K*Q j ≤ ∑ i,b i * marginal a M (ord i) j

theorem beforeIncrement (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c) (j : Fin c) :
    let P := univ.filter (fun k => o k<o j)
    capacity a M (insert j P) = capacity a M P + marginal a M o j := by
  intro P
  unfold capacity marginal
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  let A := axes a z
  have pre : (A∩P).card = rank o A j := by congr 1; ext k; simp [A,P]
  by_cases h : j∈A
  · have eq : A∩insert j P = insert j (A∩P) := by ext k; by_cases q : k=j <;> simp [q,h]
    have off : j∉A∩P := by simp [P]
    change (∑ i∈range ((A∩insert j P).card), _) = _ + (if j∈A then _ else _)
    rw [eq,card_insert_of_notMem off,sum_range_succ,ite_eq_left h]
    rw [←pre]
  · have eq : A∩insert j P = A∩P := by ext k; by_cases q : k=j <;> simp [q,h]
    change (∑ i∈range ((A∩insert j P).card), _) = _ + (if j∈A then _ else _)
    rw [eq,ite_eq_right h,add_zero]

def Good (a : Fin n → Fin c) (M : Row n → ℕ) (valid : ℕ → (Row n → ℕ) → Prop)
    (q : Fin c → ℕ) (D K : ℕ) (w : Row n → ℕ) :=
  canon a w = (fun z => K*M z) ∧ valid (K*D) w ∧ ∀ j, K*q j ≤ flipMass a w j
def Possible (a : Fin n → Fin c) (M : Row n → ℕ) (good : ℕ → (Row n → ℕ) → Prop) :=
  ∃ (k : ℕ) (B : Fin k → Row n → ℕ), 0<k ∧ (∀ i, canon a (B i)=M) ∧
    (∀ j x, Disjoint x (fiber a j) → (∀ i,B i x ≤ B i (x∪fiber a j)) ∨ (∀ i,B i (x∪fiber a j) ≤ B i x)) ∧
    good k (fun x => ∑ i, B i x)
def Bounded (a : Fin n → Fin c) (M : Row n → ℕ) (good : ℕ → (Row n → ℕ) → Prop) :=
  ∃ (b : Fin (max 1 c) → ℕ) (ord : Fin (max 1 c) → (Fin c ≃ Fin c)),
    let K := ∑ i,b i
    0<K ∧ K≤horizon c (∑ z,M z) ∧ (∀ i,canon a (bank a M (ord i)) = M) ∧
      good K (fun x => ∑ i,b i * bank a M (ord i) x)

theorem expandBounded (a : Fin n → Fin c) (M : Row n → ℕ) (good : ℕ → (Row n → ℕ) → Prop) :
    Bounded a M good → Possible a M good := by
  rintro ⟨b,o,pos,_,mass,ok⟩
  let K := ∑ i,b i
  let e : Fin K ≃ Σ i, Fin (b i) := (Fintype.equivFinOfCardEq (by simp [K,Fintype.card_sigma])).symm
  let B (t : Fin K) := bank a M (o (e t).1)
  refine ⟨K,B,pos,fun t => mass (e t).1,fun j x hd => Or.inr (fun t => bankDecreasing a M _ x j hd),?_⟩
  have eq (x : Row n) : ∑ t,B t x = ∑ i,b i * bank a M (o i) x := by
    calc
      _ = ∑ p : Σ i,Fin (b i), bank a M (o p.1) x := e.sum_comp _
      _ = _ := by simp [Fintype.sum_sigma]
  simpa only [eq] using ok

private theorem canonWeighted {I : Type} [Fintype I] (a : Fin n → Fin c) (B : I → Row n → ℕ) (b : I → ℕ) (z : Row n) :
    canon a (fun x => ∑ i,b i*B i x) z = ∑ i,b i*canon a (B i) z := by
  unfold canon
  rw [sum_comm]
  simp only [mul_sum]
private theorem flipWeighted {I : Type} [Fintype I] (a : Fin n → Fin c) (M : Row n → ℕ)
    (o : I → (Fin c ≃ Fin c)) (b : I → ℕ) (j : Fin c) :
    flipMass a (fun x => ∑ i,b i*bank a M (o i) x) j = ∑ i,b i*flipMass a (bank a M (o i)) j := by
  rw [coherentOverlap (B:=fun i x => b i*bank a M (o i) x) a (fun j x hd => Or.inr (fun i =>
    Nat.mul_le_mul_left _ (bankDecreasing a M _ x j hd)))]
  apply sum_congr rfl
  intro i _
  unfold flipMass
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases h : Disjoint x (fiber a j)
  · simp [h,min_eq_right (bankDecreasing a M (o i) x j h),
      min_eq_right (Nat.mul_le_mul_left (b i) (bankDecreasing a M (o i) x j h))]
  · simp [h]

def Seps (a : Fin n → Fin c) (raw need : Finset (Col n)) (M : Row n → ℕ) (D : ℕ) :=
  ∀ f g, compared raw need f g ∧ changeAt a f=changeAt a g → D ≤ distance M f g
private theorem distanceScale (K : ℕ) (M : Row n → ℕ) (f g : Col n) :
    distance (fun z => K*M z) f g = K*distance M f g := by unfold distance; rw [mul_sum]

theorem possibleNecessary (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (valid : ℕ → (Row n → ℕ) → Prop)
    (crit : ∀ d w, valid d w ↔ (∀ j,d≤flipMass a w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g)
    (q : Fin c → ℕ) (D : ℕ) (hp : Possible a M (Good a M valid q D)) :
    (∀ T, (∑ j∈T,max D (q j)) ≤ capacity a M T) ∧ Seps a raw need M D := by
  obtain ⟨k,B,pos,same,coh,hm,hv,hq⟩ := hp
  obtain ⟨fl,di⟩ := (crit _ _).mp hv
  refine ⟨familyCut a onto B M _ pos same coh (fun j => ?_),?_⟩
  · by_cases h : D≤q j
    · simpa [max_eq_right h] using hq j
    · simpa [max_eq_left (by omega : q j≤D)] using fl j
  · rintro f g ⟨cmp,eq⟩
    have hh := di f g cmp
    rw [←distanceTransport a _ (regs f (mem_union_right _ cmp.1)) (regs g (mem_union.mpr (cmp.2.imp_right And.left))) eq,
      hm,distanceScale] at hh
    exact Nat.le_of_mul_le_mul_left hh pos

theorem coverSufficient (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (supp : ∀ z, normal a z≠z → M z=0)
    (valid : ℕ → (Row n → ℕ) → Prop)
    (crit : ∀ d w, valid d w ↔ (∀ j,d≤flipMass a w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g)
    (q : Fin c → ℕ) (D : ℕ) (hQ : Cover a M (fun j => max D (q j))) (sep : Seps a raw need M D) :
    Bounded a M (Good a M valid q D) := by
  obtain ⟨b,o,pos,cap,hit⟩ := hQ
  let K := ∑ i,b i
  let w := fun x => ∑ i,b i * bank a M (o i) x
  have hm : canon a w = fun z => K*M z := by
    funext z
    rw [show canon a w z = ∑ i,b i*canon a (bank a M (o i)) z from canonWeighted a _ b z]
    simp only [bankCanon a onto M supp,sum_mul,K]
  have ov (j) : flipMass a w j = ∑ i,b i*marginal a M (o i) j := by
    unfold w
    rw [flipWeighted]
    simp only [bankOverlap a onto M supp,marginal]
  have hD (j) : K*D ≤ flipMass a w j := by rw [ov]; exact (Nat.mul_le_mul_left K (le_max_left ..)).trans (hit j)
  refine ⟨b,o,pos,cap,fun _ => bankCanon a onto M supp _,hm,(crit _ w).mpr ⟨hD,?_⟩,fun j => ?_⟩
  · intro f g cmp
    have rf := regs f (mem_union_right _ cmp.1)
    have rg := regs g (mem_union.mpr (cmp.2.imp_right And.left))
    by_cases e : changeAt a f=changeAt a g
    · rw [←distanceTransport a w rf rg e,hm,distanceScale]
      exact Nat.mul_le_mul_left _ (sep _ _ ⟨cmp,e⟩)
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp e
      exact (hD j).trans (distanceOfDelta a onto w rf rg j hj)
  · rw [show flipMass a _ j= _ from ov j]
    exact (Nat.mul_le_mul_left K (le_max_right ..)).trans (hit j)
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Cube

private theorem triangle (m i : ℕ) :
    min (m % 2^(i+1)) (2^(i+1) - m%2^(i+1)) + 2*pairs m i = m := by
  have e := Nat.mod_add_div m (2^(i+1))
  have bound := Nat.mod_lt m (Nat.two_pow_pos (i+1))
  unfold pairs
  simp only [pow_succ] at e bound ⊢
  rw [show 2^i*2*(m/(2^i*2)) = 2*(m/(2^i*2)*2^i) by ring] at e
  omega

theorem pairsAnti (m : ℕ) : Antitone (pairs m) := by
  apply antitone_nat_of_succ_le
  intro i
  let H := 2^(i+1)
  let r := m%(H*2)
  let s := m%H
  have hp : 0<H := Nat.two_pow_pos _
  have hr : r<H*2 := Nat.mod_lt _ (by omega)
  have hs : s = r%H := (Nat.mod_mul_right_mod m H 2).symm
  have a := triangle m i
  have b := triangle m (i+1)
  change min s (H-s) + 2*pairs m i = m at a
  rw [show 2^(i+1+1)=H*2 by rw [pow_succ]] at b
  change min r (H*2-r) + 2*pairs m (i+1) = m at b
  by_cases lt : r<H
  · rw [Nat.mod_eq_of_lt lt] at hs; omega
  · have small : r-H<H := by omega
    have eq : r%H = r-H := by
      have er : r=(r-H)+H := by omega
      conv_lhs => rw [er]
      simp [Nat.mod_eq_of_lt small]
    omega

theorem pairsLeMass (m i : ℕ) : 2*pairs m i ≤ m := by have h := triangle m i; omega
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

lemma concavePrefix (g : ℕ → ℕ) (anti : Antitone g) (u v d : ℕ) (hu : u≤v) :
    ((range (v+d)).sum g) + (range u).sum g ≤ (range v).sum g + (range (u+d)).sum g := by
  rw [sum_range_add,sum_range_add]
  have h := sum_le_sum (s:=range d) (fun k _ => anti (Nat.add_le_add_right hu k))
  change (range v).sum g + _ + (range u).sum g ≤ (range v).sum g + ((range u).sum g + _)
  omega

theorem capSubmodular (a : Fin n → Fin c) (M : Row n → ℕ) (S T : Finset (Fin c)) :
    capacity a M (S∪T) + capacity a M (S∩T) ≤ capacity a M S + capacity a M T := by
  unfold capacity
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  let X := axes a z ∩ S
  let Y := axes a z ∩ T
  have un : axes a z ∩ (S∪T) = X∪Y := by ext i; simp [X,Y,and_or_left]
  have inter : axes a z ∩ (S∩T) = X∩Y := by ext i; simp [X,Y,and_left_comm]
  rw [un,inter]
  change (range (X∪Y).card).sum _ + (range (X∩Y).card).sum _ ≤ (range X.card).sum _ + (range Y.card).sum _
  have a1 : (X∩Y).card ≤ X.card := card_le_card inter_subset_left
  have a2 : (X∩Y).card ≤ Y.card := card_le_card inter_subset_right
  have id := card_union_add_card_inter X Y
  let d := Y.card-(X∩Y).card
  have h1 : X.card+d = (X∪Y).card := by dsimp [d]; omega
  have h2 : (X∩Y).card+d = Y.card := by dsimp [d]; omega
  simpa only [h1,h2] using concavePrefix (pairs (M z)) (pairsAnti _) _ _ d a1

theorem augment {ι : Type} [Fintype ι] [DecidableEq ι] (r : Finset ι → ℕ)
    (zero : r ∅=0) (submod : ∀ S T, r (S∪T)+r (S∩T) ≤ r S+r T)
    (p : ι → ℕ) (feas : ∀ T, T.sum p ≤ r T) :
    ∃ y : ι → ℕ, (∀ j,p j≤y j) ∧ (∀ T,T.sum y≤r T) ∧ univ.sum y = r univ := by
  classical
  by_cases done : univ.sum p = r univ
  · exact ⟨p,fun _ => le_rfl,feas,done⟩
  let inc (j t : ι) := p t + if t=j then 1 else 0
  have add (T : Finset ι) (j : ι) : T.sum (inc j) = T.sum p + if j∈T then 1 else 0 := by simp [inc,sum_add_distrib]
  have some : ∃ j, ∀ T, T.sum (inc j) ≤ r T := by
    by_contra! bad
    have sat (j : ι) : ∃ T : Finset ι, j∈T ∧ T.sum p = r T := by
      obtain ⟨T,h⟩ := bad j
      rw [add] at h
      have le := feas T
      by_cases hj : j∈T <;> simp [hj] at h
      · exact ⟨T,hj,by omega⟩
      · omega
    let F := univ.filter (fun T : Finset ι => T.sum p = r T)
    have pos : F.Nonempty := ⟨∅,by simp [F,zero]⟩
    obtain ⟨U,hu,maxi⟩ := exists_max_image F Finset.card pos
    have su := (mem_filter.mp hu).2
    have all : ∀ j, j∈U := by
      intro j
      obtain ⟨T,hj,st⟩ := sat j
      have mm := sum_union_inter (s₁:=U) (s₂:=T) (f:=p)
      change (U∪T).sum p + (U∩T).sum p = U.sum p + T.sum p at mm
      have h := submod U T
      have both := feas (U∩T)
      have uni := feas (U∪T)
      have tight : (U∪T).sum p = r (U∪T) := by omega
      have m := maxi (U∪T) (mem_filter.mpr ⟨mem_univ _,tight⟩)
      have eq := eq_of_subset_of_card_le (subset_union_left (s₂:=T) (s₁:=U)) m
      exact eq ▸ mem_union_right _ hj
    have eq := eq_univ_iff_forall.mpr all
    exact done (eq ▸ su)
  obtain ⟨j,hj⟩ := some
  obtain ⟨y,lo,ok,eq⟩ := augment r zero submod (inc j) hj
  exact ⟨y,fun t => (Nat.le_add_right (p t) _).trans (lo t),ok,eq⟩
termination_by r univ - univ.sum p
decreasing_by
  have h := feas univ
  rw [add]
  simp only [mem_univ,ite_true]
  omega
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}
def pref (o : Fin c ≃ Fin c) (k : ℕ) := univ.filter (fun i => (o i).val < k)

lemma tightPrefixes (a : Fin n → Fin c) (M : Row n → ℕ) (o : Fin c ≃ Fin c)
    {k : ℕ} (hk : k≤c) : (pref o k).sum (marginal a M o) = capacity a M (pref o k) := by
  induction k with
  | zero => simp [pref,capacity]
  | succ k ih =>
    let j := o.symm ⟨k,by omega⟩
    have ej : (o j).val = k := by simp [j]
    have ne : j∉pref o k := by simp [pref,ej]
    have eq : pref o (k+1) = insert j (pref o k) := by
      ext t
      simp only [pref,mem_filter,mem_univ,true_and,mem_insert]
      have iff : (o t).val=k ↔ t=j := by rw [←ej,Fin.val_inj,o.injective.eq_iff]
      omega
    have p : univ.filter (fun i => o i<o j) = pref o k := by ext t; simp [pref,Fin.lt_def,ej]
    have h := beforeIncrement a M o j
    dsimp only at h
    rw [p] at h
    rw [eq,sum_insert ne,ih (by omega),h,add_comm]

private theorem abel (v h : ℕ → ℝ) (d : ℕ)
    (sort : ∀ t k, t≤k → k<d → v k≤v t)
    (pos : ∀ k, k≤d → 0≤(range k).sum h) (total : (range d).sum h=0) :
    0≤ (range d).sum (fun i => v i * h i) := by
  have lb (k : ℕ) (hk : k≤d) (b : ℝ) (lo : ∀ t<k,b≤v t) :
      b*(range k).sum h ≤ (range k).sum (fun t => v t*h t) := by
    induction k generalizing b with
    | zero => simp
    | succ k ih =>
      have ki : k<d := by omega
      have ih' := ih ki.le (v k) (fun i hi => sort _ _ hi.le ki)
      have bd := lo k (by omega)
      have p := pos (k+1) hk
      have mul := mul_le_mul_of_nonneg_right bd p
      calc
        _ ≤ v k*(range (k+1)).sum h := mul
        _ = v k*(range k).sum h + v k*h k := by rw [sum_range_succ,mul_add]
        _ ≤ (range k).sum (fun t => v t*h t) + v k*h k := add_le_add ih' le_rfl
        _ = _ := (sum_range_succ _ k).symm
  by_cases hd : d=0
  · subst d; simp
  · have le := lb d le_rfl (v (d-1)) (fun t ht => sort t (d-1) (by omega) (by omega))
    simpa [total] using le

def atIndex (o : Fin c ≃ Fin c) (f : Fin c → ℝ) (k : ℕ) :=
  if hk : k<c then f (o.symm ⟨k,hk⟩) else 0

private theorem prefSum (o : Fin c ≃ Fin c) (f : Fin c → ℝ) (k : ℕ) (hk : k≤c) :
    (range k).sum (atIndex o f) = (pref o k).sum f := by
  symm
  apply sum_bij (fun j _ => (o j).val)
  · intro j hj; exact mem_range.mpr (mem_filter.mp hj).2
  · intro j hj t ht eq; exact o.injective (Fin.ext eq)
  · intro i hi; have lt := mem_range.mp hi
    refine ⟨o.symm ⟨i,by omega⟩,?_,by simp⟩
    simpa [pref] using lt
  · intro j hj; simp [atIndex,(o j).isLt]

theorem greedyObjective (a : Fin n → Fin c) (M : Row n → ℕ) (y : Fin c → ℕ)
    (feas : ∀ T,T.sum y≤capacity a M T) (base : univ.sum y=capacity a M univ)
    (l : Fin c → ℝ) : ∃ o : Fin c ≃ Fin c,
      ∑ j,l j*(y j : ℝ) ≤ ∑ j,l j*(marginal a M o j : ℝ) := by
  let o := (Tuple.sortDesc l).symm
  let w := marginal a M o
  let h := fun j => (w j : ℝ) - (y j : ℝ)
  have full : pref o c=univ := by ext j; simp [pref]
  have prefMass (k) (hk : k≤c) : (range k).sum (atIndex o h) =
      ((pref o k).sum w : ℕ) - ((pref o k).sum y : ℕ) := by
    rw [prefSum o h k hk]
    simp [h,sum_sub_distrib]
  have ps (k) (hk : k≤c) : 0≤(range k).sum (atIndex o h) := by
    rw [prefMass k hk]
    have hh := (tightPrefixes a M o hk).symm ▸ feas (pref o k)
    exact sub_nonneg.mpr (by exact_mod_cast hh)
  have tot : (range c).sum (atIndex o h)=0 := by
    rw [prefMass c le_rfl,full]
    have g := tightPrefixes a M o (k:=c) le_rfl
    rw [full] at g
    simp [w,g,base]
  have order (t k) (le : t≤k) (kd : k<c) : atIndex o l k ≤ atIndex o l t := by
    simp only [atIndex,kd,le.trans_lt kd,dite_true]
    exact Tuple.antitone_sortDesc l (show (⟨t,le.trans_lt kd⟩ : Fin c) ≤ ⟨k,kd⟩ from le)
  have z := abel (atIndex o l) (atIndex o h) c order ps tot
  have age (i : ℕ) : atIndex o l i*atIndex o h i = atIndex o (fun j => l j*h j) i := by
    by_cases hh : i<c <;> simp [atIndex,hh]
  simp_rw [age] at z
  rw [prefSum _ _ _ le_rfl,full] at z
  refine ⟨o,?_⟩
  simpa [h,w,mul_sub,sum_sub_distrib] using z
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube Classical
noncomputable section
variable {n c : ℕ}

private theorem linearWeights (L : (Fin c → ℝ) →L[ℝ] ℝ) (x : Fin c → ℝ) :
    L x = ∑ i, L (Pi.single i 1) *x i := by
  have eq : x = ∑ i, (x i) • (Pi.single i 1 : Fin c → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  conv_lhs => rw [eq,map_sum]
  simp [mul_comm]

theorem baseInHull (a : Fin n → Fin c) (M : Row n → ℕ) (y : Fin c → ℕ)
    (feas : ∀ T,T.sum y≤capacity a M T) (base : univ.sum y=capacity a M univ) :
    (fun j => (y j : ℝ)) ∈ convexHull ℝ (Set.range (fun o j => (marginal a M o j : ℝ))) := by
  let vertices := Set.range (fun o j => (marginal a M o j : ℝ))
  by_contra bad
  have closed : IsClosed (convexHull ℝ vertices) := (Set.finite_range _).isClosed_convexHull ℝ
  obtain ⟨L,b,all,sep⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ vertices) closed bad
  have p := greedyObjective a M y feas base (fun i => L (Pi.single i 1))
  obtain ⟨o,ho⟩ := p
  have member : (fun j => (marginal a M o j : ℝ)) ∈ convexHull ℝ vertices :=
    subset_convexHull ℝ vertices ⟨o,rfl⟩
  have h := all _ member
  rw [linearWeights] at h sep
  linarith

def Denominator := ∀ {c : ℕ} {U : Type} [Fintype U] [Nonempty U]
  (v : U → Fin c → ℕ) (B : ℕ) (_ : ∀ u j,v u j≤B)
  (_ : ∀ u t,∑ j,v u j = ∑ j,v t j) (y : Fin c → ℕ)
  (_ : (fun j => (y j : ℝ)) ∈ convexHull ℝ (Set.range (fun u j => (v u j : ℝ)))),
    ∃ (b : Fin (max 1 c) → ℕ) (pick : Fin (max 1 c) → U),
      let K := ∑ i,b i
      0<K ∧ K≤Nat.factorial (c-1)*(max 1 B)^(c-1) ∧ ∀ j,K*y j = ∑ i,b i*v (pick i) j

theorem coverFromDenominator (denom : Denominator) (a : Fin n → Fin c) (M : Row n → ℕ) (Q : Fin c → ℕ)
    (cuts : ∀ T,T.sum Q≤capacity a M T) : Cover a M Q := by
  have z : capacity a M ∅ = 0 := by simp [capacity]
  obtain ⟨y,larger,feas,base⟩ := augment (capacity a M) z (capSubmodular a M) Q cuts
  have coords (o : Fin c ≃ Fin c) (j : Fin c) : marginal a M o j ≤ ∑ z,M z := by
    apply sum_le_sum
    intro z _
    have h := pairsLeMass (M z) (rank o (axes a z) j)
    by_cases hz : j∈axes a z
    · simpa only [ite_eq_left hz] using (show pairs (M z) (rank o (axes a z) j) ≤ M z by omega)
    · simp [hz]
  have totals (o : Fin c ≃ Fin c) : ∑ j,marginal a M o j = capacity a M univ := by
    have full : pref o c=univ := by ext j; simp [pref]
    simpa only [full] using tightPrefixes a M o (k:=c) le_rfl
  obtain ⟨b,ord,pos,horizon,equals⟩ := denom (marginal a M) _ coords (fun u t => (totals u).trans (totals t).symm) y
    (baseInHull a M y feas base)
  exact ⟨b,ord,pos,horizon,fun j => (Nat.mul_le_mul_left _ (larger j)).trans (equals j).le⟩
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset Classical
noncomputable section

theorem compactSupport {c : ℕ} {U : Type} [Fintype U] [Nonempty U] (v : U → Fin c → ℕ)
    (common : ∀ u t, ∑ j,v u j = ∑ j,v t j) (y : Fin c → ℕ)
    (hy : (fun j => (y j : ℝ)) ∈ convexHull ℝ (Set.range (fun u j => (v u j : ℝ)))) :
    ∃ (s : ℕ) (pick : Fin (s+1) → U) (t : Fin (s+1) → ℝ),
      s+1 ≤ max 1 c ∧ AffineIndependent ℝ (fun i j => (v (pick i) j : ℝ)) ∧
      (∀ i, 0≤t i) ∧ (∑ i,t i)=1 ∧ ∀ j,(y j : ℝ)=∑ i,t i*(v (pick i) j : ℝ) := by
  classical
  let V := fun (u : U) (j : Fin c) => (v u j : ℝ)
  change _ ∈ convexHull ℝ (Set.range V) at hy
  rw [convexHull_eq_union] at hy
  simp only [Set.mem_iUnion,exists_prop] at hy
  obtain ⟨T,incl,ind,inside⟩ := hy
  obtain ⟨b,non,sum,combo⟩ := Finset.mem_convexHull'.mp inside
  have nt : T.Nonempty := by
    by_contra! empty
    simp [empty] at sum
  let u := Classical.choice (inferInstance : Nonempty U)
  let C := ∑ j,v u j
  have lift (x : ↥T) : ∃ z, V z = x.val := incl x.property
  choose p hp using lift
  have totals (x : ↥T) : ∑ j,x.val j = (C : ℝ) := by
    rw [←hp x]
    dsimp [V,C]
    exact_mod_cast common (p x) u
  have card : T.card ≤ max 1 c := by
    by_cases zero : C=0
    · have all : T ⊆ {(0 : Fin c → ℝ)} := by
        intro x hx
        let t : ↥T := ⟨x,hx⟩
        apply mem_singleton.mpr; funext j
        have top := common (p t) u
        change _ = C at top
        rw [zero] at top
        have one := single_le_sum (f:=v (p t)) (fun _ _ => Nat.zero_le _) (mem_univ j)
        have eq := congrFun (hp t) j
        change (v (p t) j : ℝ)=x j at eq
        simp [←eq,show v (p t) j=0 by omega]
      have bound := card_le_card all
      simp at bound; omega
    · have li : LinearIndependent ℝ (fun x : ↥T => x.val) := by
        apply Fintype.linearIndependent_iff.mpr
        intro w lin
        have sc (j : Fin c) := congrFun lin j
        have e : (∑ x,w x) * (C : ℝ) = 0 := by
          calc
            _ = ∑ x, w x * ∑ j,x.val j := by simp_rw [totals]; rw [sum_mul]
            _ = ∑ j, ∑ x, w x * x.val j := by simp_rw [mul_sum]; rw [sum_comm]
            _ = 0 := sum_eq_zero (fun j _ => by simpa [Finset.sum_apply,Pi.smul_apply] using sc j)
        have wz := (mul_eq_zero.mp e).resolve_right (by exact_mod_cast zero)
        apply (affineIndependent_iff_of_fintype ℝ _).mp ind w wz
        rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ wz (0 : Fin c → ℝ),weightedVSubOfPoint_apply]
        simpa using lin
      have h := li.fintype_card_le_finrank
      have bd : T.card ≤ c := by simpa using h
      omega
  let s := T.card-1
  have ecard : T.card=s+1 := by have h := card_pos.mpr nt; dsimp [s]; omega
  let e : Fin (s+1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using ecard)).symm
  have rew (i) : V (p (e i)) = (e i).val := hp _
  refine ⟨s,p ∘ e,fun i => b (e i).val,ecard ▸ card,?_,fun i => non _ (e i).property,?_,?_⟩
  · change AffineIndependent ℝ (fun i => V (p (e i)))
    simp_rw [rew]
    exact (affineIndependent_equiv e).mpr ind
  · rw [e.sum_comp (fun t : ↥T => b t.val)]
    simpa only [←sum_attach T,attach_eq_univ] using sum
  · intro j
    calc
      (y j : ℝ) = ∑ x∈T, b x*x j := by simpa [Finset.sum_apply,Pi.smul_apply] using (congrFun combo j).symm
      _ = ∑ x : ↥T,b x.val*x.val j := by rw [←sum_attach T,attach_eq_univ]
      _ = _ := by
        rw [←e.sum_comp (fun t : ↥T => b t.val*t.val j)]
        apply sum_congr rfl
        intro i _
        change b (e i).val * (e i).val j = b (e i).val * V (p (e i)) j
        rw [rew]
end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset Matrix
open scoped Matrix

noncomputable section

private def castMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℝ :=
  A.map (Int.castRingHom ℝ)

theorem detNatAbs_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (B : ℕ)
    (h : ∀ i j, |A i j| ≤ (B : ℤ)) : A.det.natAbs ≤ r.factorial * B^r := by
  have h' : |A.det| ≤ (r.factorial : ℤ) * (B:ℤ)^r := by
    simpa [AbsoluteValue.abs, nsmul_eq_mul] using
      (Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (B:ℤ)) h)
  rw [Int.abs_eq_natAbs] at h'
  exact_mod_cast h'

theorem clearSquareMinor {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (u : Fin r → ℤ)
    (nonzero : A.det ≠ 0) (t : Fin (r+1) → ℝ) (nonneg : ∀ i, 0 ≤ t i)
    (weight : ∑ i,t i = 1)
    (solve : castMatrix A *ᵥ (fun i : Fin r => t i.succ) = fun i => (u i : ℝ)) :
    ∃ b : Fin (r+1) → ℕ, (∑ i,b i) = A.det.natAbs ∧
      0 < (∑ i,b i) ∧ ∀ i,(b i : ℝ) = (A.det.natAbs : ℝ) * t i := by
  let R : ℤ →+* ℝ := Int.castRingHom ℝ
  have sol : castMatrix A *ᵥ (fun i : Fin r => t i.succ) = R ∘ u := solve
  have hDet : (castMatrix A).det = R A.det := (RingHom.map_det R A).symm
  have cr (i : Fin r) : R (A.cramer u i) = R A.det * t i.succ := by
    calc
      _ = (castMatrix A).cramer (R ∘ u) i := by
        rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det]
        change ((A.updateCol i u).map R).det = _
        rw [Matrix.map_updateCol]
        rfl
      _ = ((castMatrix A).adjugate *ᵥ (R ∘ u)) i := by rw [Matrix.cramer_eq_adjugate_mulVec]
      _ = _ := by
        rw [← sol, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
        rw [hDet]
        rfl
  let K := A.det.natAbs
  let num (i : Fin r) : ℤ := A.det.sign * A.cramer u i
  have numCast (i : Fin r) : R (num i) = (K : ℝ) * t i.succ := by
    change R (A.det.sign * A.cramer u i) = _
    rw [map_mul, cr, ← mul_assoc, ← map_mul, Int.sign_mul_self]
    rfl
  let a : Fin (r+1) → ℤ := Fin.cases ((K : ℤ) - ∑ i,num i) num
  have aCast (i) : R (a i) = (K:ℝ)*t i := by
    refine Fin.cases ?_ (fun j => numCast j) i
    change R ((K:ℤ) - ∑ j,num j) = _
    rw [map_sub, map_sum]
    simp only [numCast, ← Finset.mul_sum]
    rw [Fin.sum_univ_succ] at weight
    change (K:ℝ) - (K:ℝ)*(∑ j : Fin r,t j.succ) = (K:ℝ)*t 0
    linear_combination -(K:ℝ) * weight
  let b (i : Fin (r+1)) := (a i).toNat
  have bCast (i) : (b i : ℝ) = (K:ℝ)*t i := by
    have hz : 0 ≤ a i := by
      have hR : 0 ≤ R (a i) := (aCast i).symm ▸ mul_nonneg (by positivity) (nonneg i)
      change (0:ℝ) ≤ (a i : ℝ) at hR
      exact_mod_cast hR
    have hNat : (b i : ℤ) = a i := Int.toNat_of_nonneg hz
    rw [← aCast i, ← hNat]
    simp [R]
  have sum : ∑ i,b i = K := by
    have sumReal : (∑ i,(b i : ℝ)) = (K:ℝ) := by
      simp only [bCast, ← Finset.mul_sum, weight, mul_one]
    exact_mod_cast sumReal
  exact ⟨b,sum,sum.symm ▸ Int.natAbs_pos.mpr nonzero,bCast⟩

def differenceMinor {r c : ℕ} (v : Fin (r+1) → Fin c → ℕ) (rows : Fin r → Fin c) :
    Matrix (Fin r) (Fin r) ℤ :=
  fun i j => (v j.succ (rows i) : ℤ) - (v 0 (rows i) : ℤ)

theorem scaleSupportOfMinor {r c : ℕ} (v : Fin (r+1) → Fin c → ℕ) (y : Fin c → ℕ)
    (t : Fin (r+1) → ℝ) (nonneg : ∀ i, 0 ≤ t i) (weight : ∑ i,t i = 1)
    (combo : ∀ j, (y j : ℝ) = ∑ i,t i * (v i j : ℝ))
    (rows : Fin r → Fin c) (nonzero : (differenceMinor v rows).det ≠ 0)
    (B : ℕ) (bound : ∀ i j, v i j ≤ B) :
    ∃ b : Fin (r+1) → ℕ,
      let K := ∑ i,b i
      0 < K ∧ K ≤ r.factorial * B^r ∧ ∀ j,K*y j = ∑ i,b i*v i j := by
  let q (i : Fin r) : ℤ := (y (rows i) : ℤ) - (v 0 (rows i) : ℤ)
  have syst : castMatrix (differenceMinor v rows) *ᵥ (fun i : Fin r => t i.succ) =
      (fun i => (q i : ℝ)) := by
    funext i
    change (∑ j : Fin r, ((↑((v j.succ (rows i) : ℤ) - (v 0 (rows i) : ℤ)) : ℝ) *
      t j.succ)) = (q i : ℝ)
    simp only [q, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc := combo (rows i)
    rw [Fin.sum_univ_succ] at hc weight
    simp only [mul_comm (t _) (v _ _ : ℝ)] at hc
    linear_combination -hc - (v 0 (rows i) : ℝ) * weight
  obtain ⟨b, total, pos, bc⟩ := clearSquareMinor _ q nonzero t nonneg weight syst
  refine ⟨b,pos,?_,?_⟩
  · rw [total]
    apply detNatAbs_le
    intro i j
    change |(v j.succ (rows i) : ℤ) - (v 0 (rows i) : ℤ)| ≤ (B:ℤ)
    have hi : (v j.succ (rows i) : ℤ) ≤ (B:ℤ) := by exact_mod_cast bound j.succ (rows i)
    have hj : (v 0 (rows i) : ℤ) ≤ (B:ℤ) := by exact_mod_cast bound 0 (rows i)
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro j
    have h : ((∑ i,b i : ℕ) : ℝ)*(y j : ℝ) = ∑ i,(b i : ℝ)*(v i j : ℝ) := by
      rw [total,combo]
      simp only [bc,Finset.mul_sum,mul_assoc]
    exact_mod_cast h

end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy
open Finset Matrix

noncomputable section

theorem nonzeroDifferenceMinor {r c : ℕ} (v : Fin (r+1) → Fin c → ℕ)
    (ind : AffineIndependent ℝ (fun i j => (v i j : ℝ))) :
    ∃ rows : Fin r → Fin c, (differenceMinor v rows).det ≠ 0 := by
  classical
  let A : Matrix (Fin c) (Fin r) ℝ :=
    Matrix.of (fun i j => (v j.succ i : ℝ) - (v 0 i : ℝ))
  let succPoint (j : Fin r) : {i : Fin (r+1) // i ≠ 0} := ⟨j.succ,Fin.succ_ne_zero j⟩
  have succInj : Function.Injective succPoint := by
    intro i j h
    exact Fin.succ_injective _ (congrArg Subtype.val h)
  have differences := (affineIndependent_iff_linearIndependent_vsub ℝ
    (fun i j => (v i j : ℝ)) (0 : Fin (r+1))).mp ind
  have colInd : LinearIndependent ℝ A.col := by
    have tailInd : LinearIndependent ℝ
        (fun j : Fin r => (fun i : Fin c => (v j.succ i : ℝ)) - (fun i => (v 0 i : ℝ))) := by
      simpa only [Function.comp_def, succPoint, vsub_eq_sub] using
        differences.comp succPoint succInj
    have cols : A.col =
        (fun j : Fin r => (fun i : Fin c => (v j.succ i : ℝ)) - (fun i => (v 0 i : ℝ))) := by
      funext j i
      rfl
    rwa [cols]
  have rankA : A.rank = r := by
    have h : LinearIndependent ℝ Aᵀ.row := by simpa [Matrix.row_transpose] using colInd
    have rankT := h.rank_matrix
    simpa [Matrix.rank_transpose] using rankT
  have rowSpan : Submodule.span ℝ (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, rankA]
    simp
  obtain ⟨S, sub, span, li⟩ := exists_linearIndependent ℝ (Set.range A.row)
  let : Fintype S := ((Set.finite_range A.row).subset sub).fintype
  have rangeCoerce : Set.range ((↑) : S → (Fin r → ℝ)) = S := by
    ext p
    exact ⟨fun ⟨x,h⟩ => h ▸ x.property, fun h => ⟨⟨p,h⟩,rfl⟩⟩
  let basis : Module.Basis S ℝ (Fin r → ℝ) := Module.Basis.mk li (by
    rw [rangeCoerce, span, rowSpan])
  have cardS : Fintype.card S = r := by
    rw [← Module.finrank_eq_card_basis basis]
    simp
  let e : Fin r ≃ S := (Fintype.equivFinOfCardEq cardS).symm
  let rows (i : Fin r) : Fin c := Classical.choose (sub (e i).property)
  have selected (i : Fin r) : A.row (rows i) = (e i).val := Classical.choose_spec (sub (e i).property)
  let M : Matrix (Fin r) (Fin r) ℝ := (differenceMinor v rows).map (Int.castRingHom ℝ)
  have matrixRows : M.row = fun i => (e i).val := by
    funext i
    rw [← selected i]
    funext j
    simp [M, differenceMinor, A, Matrix.row]
  have indepM : LinearIndependent ℝ M.row := by
    rw [matrixRows]
    exact li.comp e e.injective
  have injective : Function.Injective M.vecMul := Matrix.vecMul_injective_iff.mpr indepM
  have detM : M.det ≠ 0 := by
    intro h
    obtain ⟨w,hw,zero⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := M)).mpr h
    exact hw (injective (by simpa using zero))
  refine ⟨rows,?_⟩
  intro h
  apply detM
  change ((Int.castRingHom ℝ).mapMatrix (differenceMinor v rows)).det = 0
  rw [← RingHom.map_det, h, map_zero]

private def pad {r s : ℕ} (f : Fin r → ℕ) (i : Fin s) : ℕ :=
  if h : i.val < r then f ⟨i.val,h⟩ else 0

private theorem sumPad {r s : ℕ} (le : r ≤ s) (f : Fin r → ℕ) :
    ∑ i : Fin s,pad f i = ∑ j,f j := by
  classical
  let e := Fin.castLEEmb le
  have eq : (univ.map e).sum (pad f) = ∑ i : Fin s,pad f i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    by_cases h : i.val < r
    · exact (hi (mem_map.mpr ⟨⟨i.val,h⟩,mem_univ _,Fin.ext rfl⟩)).elim
    · simp [pad,h]
  rw [← eq,sum_map]
  apply sum_congr rfl
  intro i _
  simp [pad,e]

theorem denominatorFromSupport {c r : ℕ} {U : Type} (v : U → Fin c → ℕ) (B : ℕ)
    (bound : ∀ u j,v u j ≤ B) (y : Fin c → ℕ) (pick : Fin (r+1) → U)
    (t : Fin (r+1) → ℝ) (size : r+1 ≤ max 1 c)
    (ind : AffineIndependent ℝ (fun i j => (v (pick i) j : ℝ)))
    (nonneg : ∀ i,0 ≤ t i) (weight : ∑ i,t i = 1)
    (combo : ∀ j,(y j : ℝ) = ∑ i,t i * (v (pick i) j : ℝ)) :
    ∃ (b : Fin (max 1 c) → ℕ) (pick : Fin (max 1 c) → U),
      let K := ∑ i,b i
      0 < K ∧ K ≤ (c-1).factorial * (max 1 B)^(c-1) ∧
        ∀ j,K*y j = ∑ i,b i*v (pick i) j := by
  let w (i : Fin (r+1)) := v (pick i)
  obtain ⟨rows, nonzero⟩ := nonzeroDifferenceMinor w ind
  obtain ⟨b, pos, kbound, equiv⟩ :=
    scaleSupportOfMinor w y t nonneg weight combo rows nonzero B (fun i j => bound (pick i) j)
  let pickPad (i : Fin (max 1 c)) : U :=
    if h : i.val < r+1 then pick ⟨i.val,h⟩ else pick 0
  have sumB : (∑ i : Fin (max 1 c), pad b i) = ∑ i,b i := sumPad size b
  refine ⟨pad b,pickPad,?_⟩
  dsimp only
  rw [sumB]
  refine ⟨pos,kbound.trans ?_,?_⟩
  · have le : r ≤ c-1 := by omega
    apply Nat.mul_le_mul (Nat.factorial_le le)
    exact (Nat.pow_le_pow_left (le_max_right 1 B) _).trans
      (Nat.pow_le_pow_right (le_max_left 1 B) le)
  · intro j
    have sumV : ∑ i, pad b i * v (pickPad i) j = ∑ i,b i * v (pick i) j := by
      rw [← sumPad size (fun i => b i*v (pick i) j)]
      apply sum_congr rfl
      intro i _
      by_cases hi : i.val < r+1
      · simp only [pad,pickPad,dite_eq_left hi]
      · simp only [pad,pickPad,dite_eq_right hi,zero_mul]
    rw [sumV]
    exact equiv j

end
end PEqualNP.Outside.L_meta_59376.Greedy

namespace PEqualNP.Outside.L_meta_59376.Greedy

theorem boundedHull : Denominator := by
  intro c U fam nonempty v B bound common y hy
  obtain ⟨r,pick,t,size,ind,nonneg,weight,combo⟩ := compactSupport v common y hy
  exact denominatorFromSupport v B bound y pick t size ind nonneg weight combo

end PEqualNP.Outside.L_meta_59376.Greedy

open Finset PEqualNP.Outside.L_meta_59376.Sample PEqualNP.Outside.L_meta_59376.Cube PEqualNP.Outside.L_meta_59376.Greedy Classical

theorem PEqualNP.Outside.L_meta_59376 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
    let digitPairs := fun (m i : Nat) =>
      m / 2^(i+1) * 2^i + (m % 2^(i+1) - 2^i)
    let cap := fun T : Finset (Fin c) => occ.sum (fun z =>
      (Finset.range ((axes z ∩ T).card)).sum (fun i => digitPairs (M z) i))
    let bank := fun (ord : Fin c ≃ Fin c) (x : W) =>
      let z := norm x
      let A := axes z
      let N := 2^A.card
      let code := (A.filter (fun j => comp j ⊆ x)).sum (fun j =>
        2^(A.filter (fun i => ord i < ord j)).card)
      M z / N + (if code < M z % N then 1 else 0)
    let mass := ∑ z : W, M z
    let horizon := Nat.factorial (c-1) * (max 1 mass)^(c-1)
    ∀ (q : Fin c → Nat) (D : Nat),
      let good := fun (K : Nat) (w : W → Nat) =>
        canonMass w = (fun z => K*M z) ∧ valid (K*D) w ∧
        ∀ j, K*q j ≤ overlap w j
      let cuts := (∀ T : Finset (Fin c), T.sum (fun j => max D (q j)) ≤ cap T) ∧
        ∀ f g, comparable f g → D ≤ dist M f g
      let possible := ∃ (K : Nat) (B : Fin K → W → Nat), 0 < K ∧
        (∀ i, canonMass (B i) = M) ∧
        (∀ j, ∀ x ∈ low j,
          (∀ i, B i x ≤ B i (x ∪ comp j)) ∨ (∀ i, B i (x ∪ comp j) ≤ B i x)) ∧
        good K (fun x => ∑ i, B i x)
      let bounded := ∃ (a : Fin (max 1 c) → Nat) (ord : Fin (max 1 c) → (Fin c ≃ Fin c)),
        let K := ∑ i, a i
        0 < K ∧ K ≤ horizon ∧ (∀ i, canonMass (bank (ord i)) = M) ∧
        good K (fun x => ∑ i, a i * bank (ord i) x)
      (possible ↔ cuts) ∧ (cuts ↔ bounded)) := by
  classical
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap Ax M hM occ digitPairs cap Bank mass H q D good cuts possible bounded
  have hcomp : comp = fiber color := by funext j; ext i; simp [comp]
  have hnorm : norm = normal color := by funext x; ext i; simp [norm,hcomp]
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,PEqualNP.Outside.L_meta_59376.Sample.val]
  have hm : canonMass = canon color := by funext w z; dsimp only [canonMass,canon]; rw [hnorm]; congr!
  have hcom : comparable = fun f g => compared raw need f g ∧ changeAt color f=changeAt color g := by
    funext f g
    simp only [comparable,compared,hdelta,and_assoc]
  have hd : dist = distance := by funext w f g; dsimp only [dist,distance]; congr!
  have hlow (x : W) (j) : x∈low j ↔ Disjoint x (fiber color j) := by simp [low,hcomp]
  have hov : overlap = flipMass color := by
    funext w j
    dsimp only [overlap,low,flipMass]
    rw [hcomp,Finset.sum_filter]
    congr!
  have hax : Ax = axes color := by
    funext z
    ext j
    simp [Ax,hcomp]
  have hp : digitPairs = pairs := rfl
  have hocc (z : W) : z∈occ ↔ 0<M z := by simp [occ]
  have hcap : cap = capacity color M := by
    funext T
    dsimp only [cap,capacity]
    rw [hax,hp]
    let F (z : W) := (range (axes color z ∩ T).card).sum (pairs (M z))
    have e : occ.sum F = univ.sum F := by
      apply sum_subset (subset_univ occ)
      intro z _ hn
      have ez : M z=0 := by
        by_contra! h; exact hn ((hocc z).mpr (by omega))
      simp [ez,pairs]
    dsimp only [F] at e
    convert e using 1; congr!
  have hbank : Bank = bank color M := by
    funext o x
    dsimp only [Bank,bank,quota,PEqualNP.Outside.L_meta_59376.Greedy.code,PEqualNP.Outside.L_meta_59376.Greedy.rank]
    rw [hnorm,hax,hcomp]
    apply congrArg₂ Nat.add
    · congr!
    · apply ite_congr <;> congr!
  have hgood : good = Good color M valid q D := by
    funext k w
    simp only [good,Good,hm,hov]
    congr!
  have hcuts : cuts ↔ (∀ T : Finset (Fin c), (∑ j∈T,max D (q j))≤capacity color M T) ∧ Seps color raw need M D := by
    simp only [cuts,Seps,hcap,hcom,hd]
    congr!
  have hposs : possible ↔ Possible color M (Good color M valid q D) := by
    simp only [possible,Possible,hm,hlow,hcomp,hgood]
    congr!
  have hbd : bounded ↔ Bounded color M (Good color M valid q D) := by
    simp only [bounded,Bounded,hbank,hm,hgood,H,horizon,mass]
    congr!
  have hr : ∀ f ∈ raw ∪ need, regular color f := by
    convert graph_regular E color conn using 1
    congr!
  have crit (d) (w : W → ℕ) : valid d w ↔ (∀ j,d≤flipMass color w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g :=
    valid_iff_distanceBounds E color sorted onto conn d w
  have supp : ∀ z, normal color z≠z → M z=0 := by simpa only [hnorm] using hM
  rw [hposs,hcuts,hbd]
  have nec := possibleNecessary color onto raw need hr M valid crit q D
  have suf : ((∀ T : Finset (Fin c), (∑ j∈T,max D (q j))≤capacity color M T) ∧ Seps color raw need M D) →
      Bounded color M (Good color M valid q D) := fun h => coverSufficient color onto raw need hr M supp valid crit q D
        (coverFromDenominator boundedHull color M _ h.1) h.2
  have bx := expandBounded color M (Good color M valid q D)
  exact ⟨⟨nec,fun h => bx (suf h)⟩,⟨suf,fun h => nec (bx h)⟩⟩
