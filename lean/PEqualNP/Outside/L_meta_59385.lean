import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

-- L-meta-59385. The first part (namespace Base) is the merged, checked file of L-meta-59384
-- (PR 65029, lean/PEqualNP/Outside/L_meta_59384.lean on main), copied with credit under this
-- namespace: for K positive, stack K holds iff the columns bound and the integer incidence K hold.
-- The new part (namespace Per) shows: the tight cuts give allowed reference rows; passes is the
-- set of multiples of one g dividing L; every incidence K passes; and for K large, g dividing K
-- gives an incidence K (a rich solution from galeFlow, plus a lattice point built level by level
-- from the invariant blocks of the free axes).

namespace PEqualNP.Outside.L_meta_59385.Base.Sample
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
end PEqualNP.Outside.L_meta_59385.Base.Sample

namespace PEqualNP.Outside.L_meta_59385.Base.Sample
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
end PEqualNP.Outside.L_meta_59385.Base.Sample

namespace PEqualNP.Outside.L_meta_59385.Base.Sample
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
end PEqualNP.Outside.L_meta_59385.Base.Sample

namespace PEqualNP.Outside.L_meta_59385.Base.Cube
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

end PEqualNP.Outside.L_meta_59385.Base.Cube

namespace PEqualNP.Outside.L_meta_59385.Base.Cube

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

end PEqualNP.Outside.L_meta_59385.Base.Cube

namespace PEqualNP.Outside.L_meta_59385.Base.Cube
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
end PEqualNP.Outside.L_meta_59385.Base.Cube

namespace PEqualNP.Outside.L_meta_59385.Base.Cube
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample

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
end PEqualNP.Outside.L_meta_59385.Base.Cube

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube Classical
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Cube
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube Classical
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube Classical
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube Classical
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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Greedy
open Finset PEqualNP.Outside.L_meta_59385.Base.Cube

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
end PEqualNP.Outside.L_meta_59385.Base.Greedy

namespace PEqualNP.Outside.L_meta_59385.Base.Tight
open Finset PEqualNP.Outside.L_meta_59385.Base.Cube PEqualNP.Outside.L_meta_59385.Base.Greedy

def nd (x s : ℕ) : ℕ := min (x % 2^s) (2^s - x % 2^s)

lemma profile_succ_nd (d m : ℕ) : profile (d+1) m = profile d m + nd m (d+1) := profileIncrement d m

lemma profile_zero_mass (d : ℕ) : profile d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [profile, ih]

lemma nd_add (x y s : ℕ) : nd (x+y) s ≤ nd x s + nd y s := by
  have hp : 0 < 2^s := Nat.two_pow_pos s
  have ha := Nat.mod_lt x hp
  have hb := Nat.mod_lt y hp
  have hab : (x+y) % 2^s = (x % 2^s + y % 2^s) % 2^s := Nat.add_mod _ _ _
  unfold nd
  by_cases lt : x % 2^s + y % 2^s < 2^s
  · rw [hab, Nat.mod_eq_of_lt lt]
    omega
  · have e : (x % 2^s + y % 2^s) % 2^s = x % 2^s + y % 2^s - 2^s := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hab, e]
    omega

lemma modPQ (P Q r : ℕ) (h : r < P) : (P*Q + r) % P = r := by
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt h

lemma prof_pow (k t : ℕ) (h : k ≤ t) : profile t (2^k) = 2^k * (t-k) := by
  induction t, h using Nat.le_induction with
  | base =>
    rw [profile_residue, Nat.mod_self, profile_zero_mass]
    simp
  | succ t hkt ih =>
    rw [profile_step t (2^k) (Nat.pow_le_pow_right (by norm_num) hkt), ih,
      show t+1-k = (t-k)+1 by omega, Nat.mul_succ]

lemma prof_res (t m k : ℕ) (hk : k ≤ t) (h : m % 2^t = 2^k ∨ m % 2^t = 2^t - 2^k) :
    profile t m = 2^k * (t-k) := by
  have le : 2^k ≤ 2^t := Nat.pow_le_pow_right (by norm_num) hk
  rw [profile_residue]
  rcases h with h|h <;> rw [h]
  · exact prof_pow k t hk
  · rw [profile_reflect t _ le]
    exact prof_pow k t hk

lemma prof_zero (t m : ℕ) (h : m % 2^t = 0) : profile t m = 0 := by
  rw [profile_residue, h, profile_zero_mass]

lemma res_down (m k s t : ℕ) (hks : k < s) (hst : s ≤ t)
    (h : m % 2^t = 2^k ∨ m % 2^t = 2^t - 2^k) :
    m % 2^s = 2^k ∨ m % 2^s = 2^s - 2^k := by
  have lt : 2^k < 2^s := Nat.pow_lt_pow_right (by norm_num) hks
  have dv : 2^s ∣ 2^t := Nat.pow_dvd_pow 2 hst
  have e : m % 2^s = (m % 2^t) % 2^s := (Nat.mod_mod_of_dvd m dv).symm
  have ts : 2^t = 2^s * 2^(t-s) := by rw [← pow_add]; congr 1; omega
  have one : 1 ≤ 2^(t-s) := Nat.one_le_two_pow
  rcases h with h|h
  · left; rw [e, h, Nat.mod_eq_of_lt lt]
  · right
    rw [e, h]
    have ee : 2^t - 2^k = 2^s * (2^(t-s) - 1) + (2^s - 2^k) := by
      rw [ts, Nat.mul_sub, mul_one]
      have : 2^s ≤ 2^s * 2^(t-s) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [ee, modPQ _ _ _ (by omega)]

lemma res_full (m k t : ℕ) (hkt : k ≤ t) (h : m % 2^(t+1) = 2^k ∨ m % 2^(t+1) = 2^(t+1) - 2^k) :
    m % 2^t = 2^k ∨ m % 2^t = 2^t - 2^k := by
  by_cases lt : k < t
  · exact res_down m k t (t+1) lt (by omega) h
  · have kt : k = t := by omega
    subst kt
    right
    have dv : 2^k ∣ 2^(k+1) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd m dv, Nat.sub_self]
    rw [pow_succ] at h ⊢
    rcases h with h|h
    · rw [h, Nat.mod_self]
    · rw [h, show 2^k*2 - 2^k = 2^k by omega, Nat.mod_self]

lemma prof_add (s a b : ℕ) : profile s (a+b) ≤ profile s a + profile s b := by
  induction s with
  | zero => simp [profile]
  | succ s ih =>
    rw [profile_succ_nd, profile_succ_nd, profile_succ_nd]
    have := nd_add a b (s+1)
    omega

lemma nd_mid (m k s : ℕ) (hks : k < s) (h : m % 2^s = 2^k ∨ m % 2^s = 2^s - 2^k) : nd m s = 2^k := by
  have lt : 2^(k+1) ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hks
  rw [pow_succ] at lt
  unfold nd
  rcases h with h|h <;> rw [h] <;> omega

lemma nt (t' k TH TL m : ℕ) (hk : k ≤ t') (hm : TH + TL = m) (hle : TL ≤ TH)
    (hr : m % 2^(t'+1) = 2^k ∨ m % 2^(t'+1) = 2^(t'+1) - 2^k)
    (heq : profile t' TH + profile t' TL + (TH - TL) ≤ 2^k * (t'+1-k)) :
    TH - TL = 0 ∨ TH - TL = 2^k := by
  have pm : profile t' m = 2^k * (t'-k) := prof_res t' m k hk (res_full m k t' hk hr)
  have sub : profile t' m ≤ profile t' TH + profile t' TL := hm ▸ prof_add t' TH TL
  have ex : 2^k * (t'+1-k) = 2^k*(t'-k) + 2^k := by
    rw [show t'+1-k = (t'-k)+1 by omega, Nat.mul_succ]
  have big : TH - TL ≤ 2^k := by omega
  by_contra hne
  rw [not_or] at hne
  have pos : 0 < TH - TL := by omega
  have lt : TH - TL < 2^k := lt_of_le_of_ne big hne.2
  have k1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    simp at lt
    omega
  have P2 : 2^(t'+1) = 2^(k+1) * 2^(t'-k) := by rw [← pow_add]; congr 1; omega
  have mk : m % 2^(k+1) = 2^k := by
    rcases Nat.lt_or_ge k t' with hl|hl
    · have := res_down m k (k+1) (t'+1) (by omega) (by omega) hr
      rcases this with h|h
      · exact h
      · rw [h, pow_succ]; omega
    · have kt : k = t' := by omega
      subst kt
      rcases hr with h|h
      · exact h
      · rw [h, pow_succ]; omega
  have K2 : 2^k = 2 * 2^(k-1) := by
    rw [← pow_succ']; congr 1; omega
  have mev : m % 2 = 0 := by
    have dv : 2 ∣ 2^(k+1) := dvd_pow_self 2 (by omega)
    rw [← Nat.mod_mod_of_dvd m dv, mk, K2]
    simp
  obtain ⟨e, he⟩ : ∃ e, TH - TL = 2*e := ⟨(TH-TL)/2, by omega⟩
  have k2 : 2 ≤ k := by
    by_contra h1
    have : k = 1 := by omega
    subst this
    simp at K2
    omega
  have K3 : 2^(k-1) = 2 * 2^(k-2) := by
    rw [← pow_succ']; congr 1; omega
  have tm : TH % 2^k = 2^(k-1) + e := by
    have q := Nat.div_add_mod m (2^(k+1))
    set Q := m / 2^(k+1)
    have hQ : m = 2 * (2^k * Q) + 2^k := by
      rw [mk, pow_succ] at q
      linarith
    have two : 2*TH = 2 * (2^k*Q) + 2^k + 2*e := by omega
    have th : TH = 2^k*Q + (2^(k-1) + e) := by omega
    rw [th]
    exact modPQ _ _ _ (by omega)
  have tl : TL % 2^k = 2^(k-1) - e := by
    have q := Nat.div_add_mod TH (2^k)
    rw [tm] at q
    have th : TL = 2^k * (TH / 2^k) + (2^(k-1) - e) := by omega
    rw [th]
    exact modPQ _ _ _ (by omega)
  have ndH : nd TH k = 2^(k-1) - e := by unfold nd; rw [tm]; omega
  have ndL : nd TL k = 2^(k-1) - e := by unfold nd; rw [tl]; omega
  have tm1 : TH % 2^(k-1) = e := by
    have dv : 2^(k-1) ∣ 2^k := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd TH dv, tm]
    rw [show 2^(k-1) + e = 2^(k-1)*1 + e by ring]
    exact modPQ _ _ _ (by omega)
  have ndH1 : 1 ≤ nd TH (k-1) := by
    unfold nd; rw [tm1]; omega
  have Fk : 2^k - (TH - TL) + 1 ≤ profile k TH + profile k TL := by
    have a := profile_succ_nd (k-1) TH
    have b := profile_succ_nd (k-1) TL
    have c := profile_succ_nd (k-2) TH
    rw [show k-1+1 = k by omega] at a b
    rw [show k-2+1 = k-1 by omega] at c
    omega
  have Fs : ∀ s, k ≤ s → s ≤ t' →
      2^k*(s-k) + 2^k - (TH - TL) + 1 ≤ profile s TH + profile s TL := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => intro _; simpa using Fk
    | succ s hks ih =>
      intro hs
      have i := ih (by omega)
      rw [profile_succ_nd, profile_succ_nd]
      have nm : nd m (s+1) = 2^k := nd_mid m k (s+1) (by omega) (res_down m k (s+1) (t'+1) (by omega) (by omega) hr)
      have na := nd_add TH TL (s+1)
      rw [hm, nm] at na
      rw [show s+1-k = (s-k)+1 by omega, Nat.mul_succ]
      omega
  have := Fs t' hk le_rfl
  omega

theorem tightVar {I : Type} [Fintype I] [DecidableEq I] (J : Finset I) :
    ∀ (w : Weight I) (k : ℕ), k < J.card →
    (total w % 2^J.card = 2^k ∨ total w % 2^J.card = 2^J.card - 2^k) →
    ∑ j∈J, variation w j ≤ 2^k*(J.card - k) →
    ∀ j∈J, variation w j = 0 ∨ variation w j = 2^k := by
  induction J using Finset.induction_on with
  | empty => intro w k hk; simp at hk
  | @insert i J hi ih =>
    intro w k hk hr hs
    rw [card_insert_of_notMem hi] at hk hr hs
    rw [sum_insert hi] at hs
    have cpH := cut_profile (half w i true) J
    have cpL := cut_profile (half w i false) J
    generalize tdef : J.card = t at hk hr hs cpH cpL ih
    have ht := half_total w i
    have hd := half_difference w i
    set H := half w i true
    set L := half w i false
    have ho : ∀ j ∈ J, variation H j + variation L j ≤ variation w j :=
      fun j hj => half_other w (fun e => hi (e ▸ hj))
    have so : ∑ j∈J, variation H j + ∑ j∈J, variation L j ≤ ∑ j∈J, variation w j := by
      rw [← sum_add_distrib]; exact sum_le_sum ho
    have hkt : k ≤ t := by omega
    have key := nt t k (total H) (total L) (total w) hkt ht (by omega) hr (by omega)
    have tie : profile t (total H) + profile t (total L) + variation w i = 2^k*(t+1-k) →
        (∀ j∈J, variation H j + variation L j = variation w j) ∧
        ∑ j∈J, variation H j = profile t (total H) ∧ ∑ j∈J, variation L j = profile t (total L) := by
      intro e
      refine ⟨?_, by omega, by omega⟩
      have : ∑ j∈J, (variation H j + variation L j) = ∑ j∈J, variation w j := by
        rw [sum_add_distrib]; omega
      exact (sum_eq_sum_iff_of_le ho).mp this
    have P2 : 2^(t+1) = 2 * 2^t := by rw [pow_succ]; ring
    have Ppos : 0 < 2^t := Nat.two_pow_pos t
    have kP : 2^k ≤ 2^t := Nat.pow_le_pow_right (by norm_num) hkt
    rcases key with z|z
    · have vi : variation w i = 0 := by omega
      have eqT : total H = total L := by omega
      have k1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        subst this
        have dv : 2 ∣ 2^(t+1) := dvd_pow_self 2 (by omega)
        have m2 := Nat.mod_mod_of_dvd (total w) dv
        rw [P2] at hr m2
        simp at hr
        omega
      have K2 : 2^k = 2 * 2^(k-1) := by rw [← pow_succ']; congr 1; omega
      have THr : total H % 2^t = 2^(k-1) ∨ total H % 2^t = 2^t - 2^(k-1) := by
        have mm : total w % (2 * 2^t) = 2 * (total H % 2^t) := by
          rw [← ht, ← eqT, ← two_mul]; exact Nat.mul_mod_mul_left 2 _ _
        rw [P2, mm] at hr
        omega
      have pTH := prof_res t (total H) (k-1) (by omega) THr
      have ar : 2 * (2^(k-1) * (t-(k-1))) = 2^k*(t+1-k) := by
        rw [K2, show t-(k-1) = t+1-k by omega]; ring
      obtain ⟨E, SH, _⟩ := tie (by rw [← eqT, pTH, vi]; omega)
      have IH := ih H (k-1) (by omega) THr (by omega)
      have HL : L = H := by
        have le : ∀ x ∈ (univ : Finset (Finset I)), L x ≤ H x := by
          intro x _
          simp only [L, H, half]
          split_ifs <;> omega
        have := (sum_eq_sum_iff_of_le le).mp (by simpa [total] using eqT.symm)
        funext x
        exact this x (mem_univ _)
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · left; exact vi
      · have e := E j hj
        rw [HL] at e
        rcases IH j hj with h|h
        · left; omega
        · right; omega
    · have vi : variation w i = 2^k := by omega
      have fin : ∀ X Y : Weight I, (∀ j∈J, variation X j + variation Y j = variation w j) →
          ∑ j∈J, variation Y j ≤ 0 → (total X % 2^t = 2^k ∨ total X % 2^t = 2^t - 2^k) →
          ∑ j∈J, variation X j ≤ 2^k*(t-k) →
          ∀ j ∈ insert i J, variation w j = 0 ∨ variation w j = 2^k := by
        intro X Y E SY rX SX j hj
        rcases mem_insert.mp hj with rfl|hj
        · right; exact vi
        have y0 : variation Y j = 0 := by
          have := single_le_sum (f := fun j => variation Y j) (fun _ _ => Nat.zero_le _) hj
          omega
        have e := E j hj
        by_cases lt : k < t
        · rcases ih X k lt rX SX j hj with h|h
          · left; omega
          · right; omega
        · have x0 : variation X j = 0 := by
            have := single_le_sum (f := fun j => variation X j) (fun _ _ => Nat.zero_le _) hj
            rw [show t - k = 0 by omega, mul_zero] at SX
            omega
          left; omega
      have q := Nat.div_add_mod (total w) (2^(t+1))
      set Q := total w / 2^(t+1)
      rw [P2] at q hr
      rcases hr with h|h
      · rw [h, mul_assoc] at q
        have tl : total L = 2^t * Q := by omega
        have th : total H = 2^t * Q + 2^k := by omega
        have rL : total L % 2^t = 0 := by rw [tl]; simp
        have rH : total H % 2^t = 2^k ∨ total H % 2^t = 2^t - 2^k := by
          rw [th]
          by_cases lt : k < t
          · left; exact modPQ _ _ _ (Nat.pow_lt_pow_right (by norm_num) lt)
          · right
            have : k = t := by omega
            rw [this, show 2^t*Q + 2^t = 2^t*(Q+1) by ring]; simp
        have pH := prof_res t _ k hkt rH
        have pL := prof_zero t _ rL
        obtain ⟨E, SH, SL⟩ := tie (by
          rw [pH, pL, vi, show t+1-k = (t-k)+1 by omega, Nat.mul_succ]; omega)
        exact fin H L E (by omega) rH (by omega)
      · rw [h, mul_assoc] at q
        have th : total H = 2^t * (Q+1) := by
          have : 2 * total H = 2 * (2^t * (Q+1)) := by
            have := ht; rw [mul_add, mul_one]; omega
          omega
        have tl : total L = 2^t * Q + (2^t - 2^k) := by
          have : total H = 2^t * Q + 2^t := by rw [th]; ring
          omega
        have rH : total H % 2^t = 0 := by rw [th]; simp
        have rL : total L % 2^t = 2^k ∨ total L % 2^t = 2^t - 2^k := by
          right; rw [tl]; exact modPQ _ _ _ (by have := Nat.two_pow_pos k; omega)
        have pL := prof_res t _ k hkt rL
        have pH := prof_zero t _ rH
        obtain ⟨E, SH, SL⟩ := tie (by
          rw [pH, pL, vi, show t+1-k = (t-k)+1 by omega, Nat.mul_succ]; omega)
        exact fin L H (fun j hj => by rw [add_comm]; exact E j hj) (by omega) rL (by omega)

end PEqualNP.Outside.L_meta_59385.Base.Tight

namespace PEqualNP.Outside.L_meta_59385.Base.Tight
open Finset PEqualNP.Outside.L_meta_59385.Base.Cube PEqualNP.Outside.L_meta_59385.Base.Greedy

theorem tightOverlap {c : ℕ} (w : Weight (Fin c)) (A J : Finset (Fin c)) (hJ : J ⊆ A) (k : ℕ)
    (hk1 : 1 ≤ k) (hkA : k < A.card)
    (hr : total w % 2^A.card = 2^k ∨ total w % 2^A.card = 2^A.card - 2^k)
    (hs : J.card * ((total w - 2^k)/2) + 2^(k-1)*k ≤ ∑ j∈J, localOverlap w j) :
    (∀ j∈J, localOverlap w j = (total w-2^k)/2 ∨ localOverlap w j = (total w-2^k)/2 + 2^(k-1)) ∧
    (J.filter (fun j => localOverlap w j = (total w-2^k)/2 + 2^(k-1))).card = k := by
  set m := total w
  have K2 : 2^k = 2 * 2^(k-1) := by rw [← pow_succ']; congr 1; omega
  have kA : 2^(k+1) ≤ 2^A.card := Nat.pow_le_pow_right (by norm_num) hkA
  rw [pow_succ] at kA
  have mk : 2^k ≤ m := by
    have := Nat.mod_le m (2^A.card)
    rcases hr with h|h <;> omega
  have mev : m % 2 = 0 := by
    have dv : 2 ∣ 2^A.card := dvd_pow_self 2 (by omega)
    rw [← Nat.mod_mod_of_dvd m dv]
    have e2 : 2^A.card % 2 = 0 := Nat.mod_eq_zero_of_dvd dv
    have e3 : 2^k % 2 = 0 := by rw [K2]; simp
    rcases hr with h|h <;> rw [h] <;> omega
  set b := (m - 2^k)/2
  set u := 2^(k-1)
  have hb : 2*b + 2*u = m := by omega
  have ot (j) : 2*localOverlap w j + variation w j = m := overlapTotal w j
  have upper : ∀ j, localOverlap w j ≤ b + u := fun j => by have := ot j; omega
  have cJ : k ≤ J.card := by
    have : ∑ j∈J, localOverlap w j ≤ J.card * (b+u) := by
      calc _ ≤ ∑ _j∈J, (b+u) := sum_le_sum (fun j _ => upper j)
        _ = _ := by simp
    rw [Nat.mul_add] at this
    have u1 : 1 ≤ u := Nat.one_le_two_pow
    by_contra h
    push_neg at h
    have : J.card * u < k * u := Nat.mul_lt_mul_of_pos_right h (by omega)
    rw [mul_comm k u] at this
    omega
  have sv : ∑ j∈J, variation w j + 2 * ∑ j∈J, localOverlap w j = J.card * m := by
    rw [mul_sum, ← sum_add_distrib]
    rw [sum_congr rfl (fun j _ => show variation w j + 2*localOverlap w j = m by have := ot j; omega)]
    simp
  have svb : ∑ j∈J, variation w j ≤ 2^k * (J.card - k) := by
    have e1 : J.card * m = 2*(J.card*b) + 2^k * J.card := by rw [← hb, K2]; ring
    have e2 : 2^k*(J.card - k) + 2^k * k = 2^k * J.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel cJ]
    have e3 : 2*(u*k) = 2^k*k := by rw [K2]; ring
    omega
  have sCut := cut_profile w J
  have resJ : m % 2^J.card = 2^k ∨ m % 2^J.card = 2^J.card - 2^k := by
    rcases Nat.lt_or_ge k J.card with lt|ge
    · rcases Nat.lt_or_ge J.card A.card with lt2|ge2
      · exact res_down m k J.card A.card lt lt2.le hr
      · have : J.card = A.card := le_antisymm (card_le_card hJ) ge2
        rw [this]; exact hr
    · right
      have kk : J.card = k := le_antisymm (by omega) cJ
      rw [kk, Nat.sub_self]
      have dv : 2^k ∣ 2^A.card := Nat.pow_dvd_pow 2 hkA.le
      rw [← Nat.mod_mod_of_dvd m dv]
      have q := Nat.div_add_mod (2^A.card) (2^k)
      rcases hr with h|h
      · rw [h, Nat.mod_self]
      · rw [h]
        have : 2^A.card % 2^k = 0 := Nat.mod_eq_zero_of_dvd dv
        rw [Nat.sub_mod_eq_zero_of_mod_eq (by rw [this, Nat.mod_self])]
  have pJ := prof_res J.card m k cJ resJ
  have both : ∀ j∈J, variation w j = 0 ∨ variation w j = 2^k := by
    rcases Nat.lt_or_ge k J.card with lt|ge
    · exact tightVar J w k lt resJ svb
    · intro j hj
      left
      have kk : J.card - k = 0 := by omega
      rw [kk, mul_zero] at svb
      have := single_le_sum (f := fun j => variation w j) (fun _ _ => Nat.zero_le _) hj
      omega
  refine ⟨fun j hj => ?_, ?_⟩
  · rcases both j hj with h|h
    · right; have := ot j; omega
    · left; have := ot j; omega
  · set F := J.filter (fun j => localOverlap w j = b + u)
    have cnt : ∑ j∈J, variation w j = 2^k * (J.card - F.card) := by
      have fc : F.card + (J.filter (fun j => ¬ localOverlap w j = b + u)).card = J.card :=
        card_filter_add_card_filter_not _
      rw [← sum_filter_add_sum_filter_not J (fun j => localOverlap w j = b + u)]
      have z1 : ∑ j ∈ F, variation w j = 0 := by
        apply sum_eq_zero
        intro j hj
        have := (mem_filter.mp hj).2
        have := ot j
        omega
      have z2 : ∑ j ∈ J.filter (fun j => ¬ localOverlap w j = b + u), variation w j =
          ∑ j ∈ J.filter (fun j => ¬ localOverlap w j = b + u), 2^k := by
        apply sum_congr rfl
        intro j hj
        obtain ⟨hj, hn⟩ := mem_filter.mp hj
        rcases both j hj with h|h
        · have := ot j; omega
        · exact h
      rw [z1, z2, sum_const, smul_eq_mul, zero_add, mul_comm]
      congr 1
      omega
    rw [cnt] at svb sCut
    rw [pJ] at sCut
    have fJ : F.card ≤ J.card := card_filter_le _ _
    have p1 : 0 < 2^k := Nat.two_pow_pos k
    have a1 := Nat.le_of_mul_le_mul_left svb p1
    have a2 := Nat.le_of_mul_le_mul_left sCut p1
    omega

theorem pairsShape (m d : ℕ) :
    (min (m % 2^d) (2^d - m % 2^d) = 0 → ∀ t < d, pairs m t = (m - 0)/2) ∧
    (∀ k, 1 ≤ k → min (m % 2^d) (2^d - m % 2^d) = 2^k →
      k < d ∧ (m % 2^d = 2^k ∨ m % 2^d = 2^d - 2^k) ∧
      ∀ t < d, pairs m t = (m - 2^k)/2 + (if t < k then 2^(k-1) else 0)) := by
  have hp : 0 < 2^d := Nat.two_pow_pos d
  have hl := Nat.mod_lt m hp
  have tri (t) : nd m (t+1) + 2*pairs m t = m := by
    unfold nd
    have e := Nat.mod_add_div m (2^(t+1))
    have bound := Nat.mod_lt m (Nat.two_pow_pos (t+1))
    unfold pairs
    simp only [pow_succ] at e bound ⊢
    rw [show 2^t*2*(m/(2^t*2)) = 2*(m/(2^t*2)*2^t) by ring] at e
    omega
  constructor
  · intro h0 t ht
    have r0 : m % 2^d = 0 := by omega
    have dvd : 2^(t+1) ∣ 2^d := Nat.pow_dvd_pow 2 ht
    have e0 : m % 2^(t+1) = 0 := by rw [← Nat.mod_mod_of_dvd m dvd, r0]; simp
    have z : nd m (t+1) = 0 := by unfold nd; rw [e0]; simp
    have := tri t
    omega
  · intro k hk1 hk
    have K2 : 2^k = 2 * 2^(k-1) := by rw [← pow_succ']; congr 1; omega
    have kd : k < d := by
      by_contra h
      push_neg at h
      have : 2^d ≤ 2^k := Nat.pow_le_pow_right (by norm_num) h
      omega
    have res : m % 2^d = 2^k ∨ m % 2^d = 2^d - 2^k := by omega
    refine ⟨kd, res, fun t ht => ?_⟩
    have tr := tri t
    have k1d : 2^(k+1) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) kd
    rw [pow_succ] at k1d
    have mk : 2^k ≤ m := by have := Nat.mod_le m (2^d); omega
    split_ifs with tk
    · have dv : 2^(t+1) ∣ 2^k := Nat.pow_dvd_pow 2 tk
      have dvd : 2^(t+1) ∣ 2^d := Nat.pow_dvd_pow 2 ht
      have e0 : m % 2^(t+1) = 0 := by
        rw [← Nat.mod_mod_of_dvd m dvd]
        rcases res with h|h <;> rw [h]
        · exact Nat.mod_eq_zero_of_dvd dv
        · exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_zero_of_dvd dv])
      have z : nd m (t+1) = 0 := by unfold nd; rw [e0]; simp
      omega
    · have nm := nd_mid m k (t+1) (by omega) (res_down m k (t+1) d (by omega) ht res)
      omega

end PEqualNP.Outside.L_meta_59385.Base.Tight

namespace PEqualNP.Outside.L_meta_59385.Base.Gen
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube PEqualNP.Outside.L_meta_59385.Base.Greedy Classical
noncomputable section
variable {n c : ℕ}

def gbank (a : Fin n → Fin c) (M : Row n → ℕ) (o : Row n → (Fin c ≃ Fin c)) (x : Row n) :=
  quota (M (normal a x)) (2^(axes a (normal a x)).card)
    (code (o (normal a x)) (axes a (normal a x)) (full a x))

theorem gbankFibers (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Row n → (Fin c ≃ Fin c)) (z : Row n) :
    fiberWeight a (gbank a M o) z = localBank (o z) (axes a z) (M z) := by
  funext S
  by_cases h : normal a z=z
  · by_cases ss : S⊆axes a z
    · obtain ⟨hn,hf⟩ := restore_faces onto h ss
      simp [fiberWeight,h,ss,gbank,hn,hf,localBank]
    · simp [fiberWeight,h,ss,localBank]
  · simp [fiberWeight,h,localBank,supp z h,quota]

theorem gbankCanon (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Row n → (Fin c ≃ Fin c)) :
    canon a (gbank a M o) = M := by
  funext z
  rw [←fiberWeight_total onto,gbankFibers a onto M supp]
  unfold total localBank
  rw [←sum_filter]
  have h : univ.filter (fun S => S ⊆ axes a z) = (axes a z).powerset := by ext; simp
  rw [h]
  exact totalCode (o z) (M z) (axes a z)

theorem gbankDecreasing (a : Fin n → Fin c) (M : Row n → ℕ) (o : Row n → (Fin c ≃ Fin c)) (x : Row n)
    (j : Fin c) (dis : Disjoint x (fiber a j)) :
    gbank a M o (x∪fiber a j) ≤ gbank a M o x := by
  unfold gbank
  rw [normal_union dis,full_union]
  apply quotaDecreasing
  exact sum_le_sum_of_subset (subset_insert j _)

theorem gbankOverlap (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (supp : ∀ z, normal a z≠z → M z=0) (o : Row n → (Fin c ≃ Fin c)) (j : Fin c) :
    flipMass a (gbank a M o) j =
      ∑ z, if j∈axes a z then pairs (M z) (rank (o z) (axes a z) j) else 0 := by
  rw [flipMass_split onto]
  apply sum_congr rfl
  intro z _
  rw [gbankFibers a onto M supp,localOverlap_eq]

theorem frontOrder (S : Finset (Fin c)) : ∃ o : Fin c ≃ Fin c, ∀ s ∈ S, ∀ j ∉ S, o s < o j := by
  have hc : S.card + (c - S.card) = c := by
    have := card_le_univ S
    simp only [Fintype.card_fin] at this
    omega
  let eS : {x // x ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let eN : {x // ¬ x ∈ S} ≃ Fin (c - S.card) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl]
    simp)
  let o : Fin c ≃ Fin c := (Equiv.sumCompl (fun x => x ∈ S)).symm.trans
    ((Equiv.sumCongr eS eN).trans (finSumFinEquiv.trans (finCongr hc)))
  refine ⟨o, fun s hs j hj => ?_⟩
  simp only [o, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hs,
    Equiv.sumCompl_symm_apply_of_neg hj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [Fin.lt_def]
  simp only [finCongr_apply, Fin.val_cast, Fin.coe_castAdd, Fin.coe_natAdd]
  have := (eS ⟨s, hs⟩).isLt
  omega

theorem rankFront (o : Fin c ≃ Fin c) (S A : Finset (Fin c)) (hSA : S ⊆ A)
    (ho : ∀ s ∈ S, ∀ j ∉ S, o s < o j) (j : Fin c) (hj : j ∈ A) :
    rank o A j < S.card ↔ j ∈ S := by
  unfold rank
  constructor
  · intro h
    by_contra hn
    have : S ⊆ A.filter (fun i => o i < o j) := by
      intro s hs
      exact mem_filter.mpr ⟨hSA hs, ho s hs j hn⟩
    have := card_le_card this
    omega
  · intro hs
    have : A.filter (fun i => o i < o j) ⊆ S.erase j := by
      intro i hi
      obtain ⟨_, lt⟩ := mem_filter.mp hi
      refine mem_erase.mpr ⟨fun e => by rw [e] at lt; exact lt_irrefl _ lt, ?_⟩
      by_contra hn
      exact lt_asymm lt (ho j hs i hn)
    have h1 := card_le_card this
    rw [card_erase_of_mem hs] at h1
    have : 0 < S.card := card_pos.mpr ⟨j, hs⟩
    omega

theorem rowSplit (A : Finset (Fin c)) (k : ℕ) : ∀ (K : ℕ) (y : Fin c → ℕ),
    (∀ j, y j ≤ if j ∈ A then K else 0) → ∑ j, y j = K*k →
    ∃ S : Fin K → Finset (Fin c), (∀ i, S i ⊆ A ∧ (S i).card = k) ∧
      ∀ j, (∑ i, if j ∈ S i then 1 else 0) = y j := by
  intro K
  induction K with
  | zero =>
    intro y hy _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => ?_⟩
    have := hy j
    simp only [ite_self] at this
    simp; omega
  | succ K ih =>
    intro y hy hs
    let Big := univ.filter (fun j => y j = K+1)
    let Pos := univ.filter (fun j => 0 < y j)
    have bp : Big ⊆ Pos := by
      intro j hj
      have := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    have bk : Big.card ≤ k := by
      have : (K+1) * Big.card ≤ (K+1)*k := by
        rw [← hs]
        calc (K+1) * Big.card = ∑ j ∈ Big, y j := by
              rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2)]; simp [mul_comm, Big]
          _ ≤ ∑ j, y j := sum_le_sum_of_subset (subset_univ _)
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have pk : k ≤ Pos.card := by
      have : (K+1)*k ≤ (K+1) * Pos.card := by
        rw [← hs]
        calc ∑ j, y j = ∑ j ∈ Pos, y j := by
              rw [sum_filter]; apply sum_congr rfl; intro j _; split_ifs with h
              · rfl
              · omega
          _ ≤ ∑ _j ∈ Pos, (K+1) := sum_le_sum (fun j _ => by
              have := hy j; split_ifs at this <;> omega)
          _ = _ := by simp [mul_comm]
      exact Nat.le_of_mul_le_mul_left this (by omega)
    obtain ⟨S0, h1, h2, h3⟩ := exists_subsuperset_card_eq bp bk pk
    have pA : Pos ⊆ A := by
      intro j hj
      have := (mem_filter.mp hj).2
      have := hy j
      split_ifs at this with h
      · exact h
      · omega
    let y' := fun j => y j - if j ∈ S0 then 1 else 0
    have hy' : ∀ j, y' j ≤ if j ∈ A then K else 0 := by
      intro j
      have := hy j
      simp only [y']
      by_cases hj : j ∈ S0
      · rw [if_pos (pA (h2 hj))] at this ⊢; simp [hj]; omega
      · have nb : ¬ y j = K+1 := fun e => hj (h1 (mem_filter.mpr ⟨mem_univ _, e⟩))
        simp only [hj, if_false]
        split_ifs at this ⊢ <;> omega
    have split : ∀ j, y j = y' j + if j ∈ S0 then 1 else 0 := by
      intro j
      simp only [y']
      by_cases hj : j ∈ S0
      · have := (mem_filter.mp (h2 hj)).2
        simp [hj]; omega
      · simp [hj]
    have hs' : ∑ j, y' j = K*k := by
      have e : ∑ j, y j = ∑ j, y' j + S0.card := by
        rw [sum_congr rfl (fun j _ => split j), sum_add_distrib]
        simp
      rw [h3] at e
      rw [Nat.succ_mul] at hs
      omega
    obtain ⟨S', hS', cnt⟩ := ih y' hy' hs'
    refine ⟨Fin.cons S0 S', fun i => ?_, fun j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact ⟨h2.trans pA, h3⟩
      · simp only [Fin.cons_succ]; exact hS' i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [cnt j, split j]
      ring

end
end PEqualNP.Outside.L_meta_59385.Base.Gen

namespace PEqualNP.Outside.L_meta_59385.Base.Flow
open Finset Classical
noncomputable section

theorem galeFlow {ζ : Type} [Fintype ζ] {c : ℕ} (P : Finset ζ) (A : ζ → Finset (Fin c))
    (u k : ζ → ℕ) (d : Fin c → ℕ)
    (fits : ∀ T : Finset (Fin c), ∑ j∈T, d j ≤ ∑ z∈P, u z * min (k z) ((A z ∩ T).card))
    (tight : ∑ j, d j = ∑ z∈P, u z * k z) :
    ∃ g : ζ → Fin c → ℕ, (∀ z ∈ P, ∑ j, g z j = u z * k z ∧
      ∀ j, g z j ≤ if j ∈ A z then u z else 0) ∧ ∀ j, ∑ z∈P, g z j = d j := by
  let col : Fin c → ℕ := fun j => ∑ z∈P, if j ∈ A z then u z else 0
  have dcol : ∀ j, d j ≤ col j := by
    intro j
    have := fits {j}
    simp only [sum_singleton] at this
    refine this.trans (sum_le_sum (fun z _ => ?_))
    by_cases h : j ∈ A z
    · rw [inter_singleton_of_mem h, if_pos h, card_singleton]
      calc u z * min (k z) 1 ≤ u z * 1 := Nat.mul_le_mul_left _ (min_le_right _ _)
        _ = u z := mul_one _
    · rw [inter_singleton_of_notMem h, if_neg h]; simp
  let sup : ζ ⊕ Fin c → ℕ := Sum.elim (fun z => if z ∈ P then u z * k z else 0) (fun j => col j - d j)
  let cp : ζ × Fin c → ℕ := fun p => if p.1 ∈ P ∧ p.2 ∈ A p.1 then u p.1 else 0
  let ι := Σ v : ζ ⊕ Fin c, Fin (sup v)
  let α := Σ p : ζ × Fin c, Fin (cp p)
  let adj : ζ ⊕ Fin c → ζ × Fin c → Prop := fun v p => Sum.elim (fun z => p.1 = z) (fun j => p.2 = j) v
  let r : ι → α → Prop := fun x y => adj x.1 y.1
  have cardFib : ∀ v, (univ.filter (fun x : ι => x.1 = v)).card = sup v := by
    intro v
    have : univ.filter (fun x : ι => x.1 = v) = ({v} : Finset _).sigma (fun _ => univ) := by
      ext x
      constructor
      · intro h
        exact Finset.mem_sigma.mpr ⟨by rw [(mem_filter.mp h).2]; exact mem_singleton_self _, mem_univ _⟩
      · intro h
        exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp (Finset.mem_sigma.mp h).1⟩
    rw [this, card_sigma]; simp
  have cardArc : ∀ p, (univ.filter (fun y : α => y.1 = p)).card = cp p := by
    intro p
    have : univ.filter (fun y : α => y.1 = p) = ({p} : Finset _).sigma (fun _ => univ) := by
      ext x
      constructor
      · intro h
        exact Finset.mem_sigma.mpr ⟨by rw [(mem_filter.mp h).2]; exact mem_singleton_self _, mem_univ _⟩
      · intro h
        exact mem_filter.mpr ⟨mem_univ _, mem_singleton.mp (Finset.mem_sigma.mp h).1⟩
    rw [this, card_sigma]; simp
  have hall : ∀ X : Finset ι, X.card ≤ (univ.filter (fun y : α => ∃ x ∈ X, r x y)).card := by
    intro X
    let N := X.image Sigma.fst
    let Z' := univ.filter (fun z => Sum.inl z ∈ N)
    let J' := univ.filter (fun j => Sum.inr j ∈ N)
    have h1 : X.card ≤ ∑ v ∈ N, sup v := by
      have : X ⊆ N.sigma (fun v => univ) := by
        intro x hx; exact Finset.mem_sigma.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
      have := card_le_card this
      rw [card_sigma] at this
      simpa using this
    have h2 : ∑ v ∈ N, sup v ≤ ∑ z ∈ Z', sup (Sum.inl z) + ∑ j ∈ J', sup (Sum.inr j) := by
      rw [← sum_disjSum]
      apply sum_le_sum_of_subset
      intro v hv
      cases v with
      | inl z => simp [Z', hv]
      | inr j => simp [J', hv]
    let Pf := univ.filter (fun p : ζ × Fin c => p.1 ∈ Z' ∨ p.2 ∈ J')
    have h3 : Pf.sigma (fun p => (univ : Finset (Fin (cp p)))) ⊆ univ.filter (fun y : α => ∃ x ∈ X, r x y) := by
      intro y hy
      have hp := (Finset.mem_sigma.mp hy).1
      rcases (mem_filter.mp hp).2 with hz|hj
      · obtain ⟨x, hx, e⟩ := mem_image.mp (mem_filter.mp hz).2
        exact mem_filter.mpr ⟨mem_univ _, x, hx, by simp only [r, adj, e, Sum.elim_inl]⟩
      · obtain ⟨x, hx, e⟩ := mem_image.mp (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _, x, hx, by simp only [r, adj, e, Sum.elim_inr]⟩
    have h4 := card_le_card h3
    rw [card_sigma] at h4
    simp only [card_univ, Fintype.card_fin] at h4
    refine le_trans (h1.trans (h2.trans ?_)) h4
    have rhs : ∑ p ∈ Pf, cp p = ∑ z ∈ P, u z * (if z ∈ Z' then (A z).card else (A z ∩ J').card) := by
      rw [sum_filter, Fintype.sum_prod_type]
      rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ P)]
      have z0 : ∑ z ∈ univ.filter (fun z => ¬ z ∈ P), ∑ j : Fin c,
          (if (z, j).1 ∈ Z' ∨ (z, j).2 ∈ J' then cp (z, j) else 0) = 0 := by
        apply sum_eq_zero; intro z hz
        apply sum_eq_zero; intro j _
        have := (mem_filter.mp hz).2
        simp [cp, this]
      rw [z0, add_zero, show univ.filter (fun z => z ∈ P) = P from by ext; simp]
      apply sum_congr rfl
      intro z hz
      by_cases hZ : z ∈ Z'
      · rw [if_pos hZ, card_eq_sum_ones, mul_sum]
        rw [← sum_subset (subset_univ (A z))
          (f := fun y => if (z, y).1 ∈ Z' ∨ (z, y).2 ∈ J' then cp (z, y) else 0) ?_]
        · apply sum_congr rfl; intro j hj; simp [cp, hZ, hz, hj]
        · intro j _ hj; simp [cp, hj]
      · rw [if_neg hZ, card_eq_sum_ones, mul_sum]
        rw [← sum_subset (subset_univ (A z ∩ J'))
          (f := fun y => if (z, y).1 ∈ Z' ∨ (z, y).2 ∈ J' then cp (z, y) else 0) ?_]
        · apply sum_congr rfl; intro j hj; rw [mem_inter] at hj; simp [cp, hZ, hz, hj.1, hj.2]
        · intro j _ hj
          rw [mem_inter] at hj
          simp only [cp]
          by_cases h1 : j ∈ A z <;> by_cases h2 : j ∈ J'
          · exact absurd ⟨h1, h2⟩ hj
          all_goals simp [hZ, h1, h2]
    rw [rhs]
    have lZ : ∑ z ∈ Z', sup (Sum.inl z) = ∑ z ∈ P, u z * (if z ∈ Z' then k z else 0) := by
      simp only [sup, Sum.elim_inl]
      rw [sum_ite_mem]
      rw [show ∑ z ∈ P, u z * (if z ∈ Z' then k z else 0) = ∑ z ∈ P, (if z ∈ Z' then u z * k z else 0) from
        sum_congr rfl (fun z _ => by split_ifs <;> simp), sum_ite_mem, inter_comm]
    have lJ : ∑ j ∈ J', sup (Sum.inr j) + ∑ j ∈ J', d j = ∑ z ∈ P, u z * (A z ∩ J').card := by
      simp only [sup, Sum.elim_inr]
      rw [← sum_add_distrib, sum_congr rfl (fun j _ => Nat.sub_add_cancel (dcol j))]
      simp only [col]
      rw [sum_comm]
      apply sum_congr rfl; intro z _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      congr 2
      ext j; simp [and_comm]
    have fc := fits (univ \ J')
    have sd : ∑ j ∈ J', d j + ∑ j ∈ univ \ J', d j = ∑ z ∈ P, u z * k z := by
      rw [← tight, add_comm, sum_sdiff (subset_univ J')]
    have per : ∀ z ∈ P, u z * (if z ∈ Z' then k z else 0) + u z * (A z ∩ J').card ≤
        (u z * k z - u z * min (k z) ((A z ∩ (univ \ J')).card)) +
          u z * (if z ∈ Z' then (A z).card else (A z ∩ J').card) := by
      intro z _
      have split : (A z).card = (A z ∩ J').card + (A z ∩ (univ \ J')).card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext j; by_cases h : j ∈ J' <;> simp [h]
        · rw [disjoint_iff_ne]; intro a ha b hb e; subst e; simp at ha hb; exact hb.2 ha.2
      have mk : min (k z) ((A z ∩ (univ \ J')).card) ≤ k z := min_le_left _ _
      have mb : min (k z) ((A z ∩ (univ \ J')).card) ≤ (A z ∩ (univ \ J')).card := min_le_right _ _
      rw [← Nat.mul_sub, ← Nat.mul_add, ← Nat.mul_add]
      apply Nat.mul_le_mul_left
      split_ifs <;> omega
    have tot := sum_le_sum per
    rw [sum_add_distrib, sum_add_distrib] at tot
    have sub : ∑ z ∈ P, (u z * k z - u z * min (k z) ((A z ∩ (univ \ J')).card)) =
        ∑ z ∈ P, u z * k z - ∑ z ∈ P, u z * min (k z) ((A z ∩ (univ \ J')).card) := by
      rw [eq_tsub_iff_add_eq_of_le (sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (min_le_left _ _))),
        ← sum_add_distrib]
      apply sum_congr rfl; intro z _
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left _ (min_le_left _ _))
    rw [sub] at tot
    have := sum_le_sum (s := P) (fun z _ => Nat.mul_le_mul_left (u z) (min_le_left (k z) ((A z ∩ (univ \ J')).card)))
    omega
  obtain ⟨f, finj, fr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  have cardEq : Fintype.card ι = Fintype.card α := by
    simp only [ι, α, Fintype.card_sigma, Fintype.card_fin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [sup, Sum.elim_inl, Sum.elim_inr, cp]
    have e1 : ∑ z, (if z ∈ P then u z * k z else 0) = ∑ j, d j := by rw [tight, sum_ite_mem, univ_inter]
    rw [e1, ← sum_add_distrib, sum_congr rfl (fun j _ => Nat.add_sub_cancel' (dcol j))]
    simp only [col]
    rw [sum_comm]
    trans ∑ z ∈ P, ∑ j, (if z ∈ P ∧ j ∈ A z then u z else 0)
    · exact sum_congr rfl (fun z hz => sum_congr rfl (fun j _ => by simp [hz]))
    · exact sum_subset (subset_univ P) (fun z _ hz => by simp [hz])
  have fbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨finj, cardEq⟩
  let g : ζ → Fin c → ℕ := fun z j => (univ.filter (fun x : ι => x.1 = Sum.inl z ∧ (f x).1 = (z, j))).card
  let h : ζ → Fin c → ℕ := fun z j => (univ.filter (fun x : ι => x.1 = Sum.inr j ∧ (f x).1 = (z, j))).card
  have pre : ∀ p, (univ.filter (fun x : ι => (f x).1 = p)).card = cp p := by
    intro p
    rw [← cardArc p]
    have := card_image_of_injective (univ.filter (fun x : ι => (f x).1 = p)) finj
    rw [← this]
    congr 1
    ext y
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; obtain ⟨x, rfl⟩ := fbij.2 y; exact ⟨x, hy, rfl⟩
  have gh : ∀ z j, g z j + h z j = cp (z, j) := by
    intro z j
    rw [← pre, ← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨_, e⟩|⟨_, e⟩) <;> exact e
      · intro e
        have := fr x
        simp only [r, adj] at this
        rcases hv : x.1 with z'|j' <;> rw [hv] at this <;> simp only [Sum.elim_inl, Sum.elim_inr] at this
        · left; refine ⟨?_, e⟩; rw [e] at this; simp at this; rw [this]
        · right; refine ⟨?_, e⟩; rw [e] at this; simp at this; rw [this]
    · rw [disjoint_filter]
      intro x _ h1 h2
      rw [h1.1] at h2; exact Sum.inl_ne_inr h2.1
  have rowS : ∀ z, ∑ j, g z j = sup (Sum.inl z) := by
    intro z
    rw [← cardFib]
    rw [card_eq_sum_card_fiberwise (f := fun x : ι => (f x).1.2) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro j _
    dsimp only [g]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2]; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := fr x
      simp only [r, adj, h1, Sum.elim_inl] at this
      exact Prod.ext this h2
  have colS : ∀ j, ∑ z, h z j = sup (Sum.inr j) := by
    intro j
    rw [← cardFib]
    rw [card_eq_sum_card_fiberwise (f := fun x : ι => (f x).1.1) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro z _
    dsimp only [h]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; rw [h2]; exact ⟨h1, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := fr x
      simp only [r, adj, h1, Sum.elim_inr] at this
      exact Prod.ext h2 this
  refine ⟨g, fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [rowS]; simp [sup, hz]
  · have := gh z j
    have e : cp (z, j) = if j ∈ A z then u z else 0 := by simp [cp, hz]
    omega
  · have hz0 : ∀ z ∉ P, h z j = 0 := by
      intro z hz
      have := gh z j
      have : cp (z, j) = 0 := by simp [cp, hz]
      omega
    have cs := colS j
    rw [← sum_filter_add_sum_filter_not univ (fun z => z ∈ P)] at cs
    rw [sum_eq_zero (fun z hz => hz0 z (mem_filter.mp hz).2), add_zero] at cs
    have gs : ∑ z ∈ P, (g z j + h z j) = col j := by
      simp only [col]
      apply sum_congr rfl
      intro z hz
      rw [gh]; simp [cp, hz]
    rw [sum_add_distrib] at gs
    have pf : univ.filter (fun z => z ∈ P) = P := by ext; simp
    rw [pf] at cs
    simp only [sup, Sum.elim_inr] at cs
    have := dcol j
    omega

end
end PEqualNP.Outside.L_meta_59385.Base.Flow

namespace PEqualNP.Outside.L_meta_59385.Base.Stk
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube
open PEqualNP.Outside.L_meta_59385.Base.Greedy PEqualNP.Outside.L_meta_59385.Base.Tight
open PEqualNP.Outside.L_meta_59385.Base.Gen Classical
noncomputable section
variable {n c : ℕ}

def vol (a : Fin n → Fin c) (z : Row n) : ℕ := 2^(axes a z).card
def res (a : Fin n → Fin c) (M : Row n → ℕ) (z : Row n) : ℕ :=
  min (M z % vol a z) (vol a z - M z % vol a z)
def occ (M : Row n → ℕ) : Finset (Row n) := univ.filter (fun z => 0 < M z)
def act (a : Fin n → Fin c) (M : Row n → ℕ) : Finset (Row n) := (occ M).filter (fun z => 0 < res a M z)
def bz (a : Fin n → Fin c) (M : Row n → ℕ) (z : Row n) : ℕ := (M z - res a M z)/2
def base (a : Fin n → Fin c) (M : Row n → ℕ) (j : Fin c) : ℕ :=
  ((occ M).filter (fun z => j ∈ axes a z)).sum (fun z => (M z - res a M z)/2)
def dd (a : Fin n → Fin c) (M : Row n → ℕ) (D : ℕ) (q : Fin c → ℕ) (j : Fin c) : ℕ :=
  max D (q j) - base a M j
def cap (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ) (T : Finset (Fin c)) : ℕ :=
  (act a M).sum (fun z => 2^(k z - 1) * min (k z) ((axes a z ∩ T).card))
def Inc (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ) (D : ℕ) (q : Fin c → ℕ) (K : ℕ) : Prop :=
  ∃ y : Row n → Fin c → ℕ, (∀ z ∈ act a M, (∑ j, y z j) = K*k z ∧
    ∀ j, y z j ≤ (if j ∈ axes a z then K else 0)) ∧
    ∀ j, (act a M).sum (fun z => 2^(k z - 1)*y z j) = K*dd a M D q j
def Stack (a : Fin n → Fin c) (M : Row n → ℕ) (valid : ℕ → (Row n → ℕ) → Prop)
    (q : Fin c → ℕ) (D K : ℕ) : Prop :=
  ∃ B : Fin K → Row n → ℕ, (∀ i, canon a (B i) = M) ∧
    (∀ j x, Disjoint x (fiber a j) →
      (∀ i, B i x ≤ B i (x∪fiber a j)) ∨ (∀ i, B i (x∪fiber a j) ≤ B i x)) ∧
    valid (K*D) (fun x => ∑ i, B i x) ∧ ∀ j, K*q j ≤ flipMass a (fun x => ∑ i, B i x) j

theorem mem_act {a : Fin n → Fin c} {M : Row n → ℕ} {z : Row n} :
    z ∈ act a M ↔ 0 < res a M z := by
  unfold act occ res
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra h0
    have : M z = 0 := by omega
    rw [this] at h
    simp at h

theorem pairsFiber (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ)
    (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z)) (z : Row n) :
    (z ∈ act a M → k z < (axes a z).card ∧
      (M z % 2^(axes a z).card = 2^(k z) ∨ M z % 2^(axes a z).card = 2^(axes a z).card - 2^(k z))) ∧
    ∀ t < (axes a z).card, pairs (M z) t =
      bz a M z + (if z ∈ act a M ∧ t < k z then 2^(k z - 1) else 0) := by
  have sh := pairsShape (M z) (axes a z).card
  by_cases hz : z ∈ act a M
  · obtain ⟨k1, hr⟩ := HK z hz
    obtain ⟨kd, rr, pt⟩ := sh.2 (k z) k1 hr
    refine ⟨fun _ => ⟨kd, rr⟩, fun t ht => ?_⟩
    rw [pt t ht]
    unfold bz
    rw [show res a M z = 2^(k z) from hr]
    simp [hz]
  · have r0 : res a M z = 0 := by
      have := mem_act.not.mp hz
      omega
    refine ⟨fun h => absurd h hz, fun t ht => ?_⟩
    rw [sh.1 r0 t ht]
    unfold bz
    rw [r0]
    simp [hz]

theorem pairsRange (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ)
    (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z)) (z : Row n) :
    ∀ s ≤ (axes a z).card, ∑ t ∈ range s, pairs (M z) t =
      s * bz a M z + (if z ∈ act a M then 2^(k z - 1) * min (k z) s else 0) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    rw [sum_range_succ, ih (by omega), (pairsFiber a M k HK z).2 s (by omega)]
    by_cases hz : z ∈ act a M
    · simp only [hz, true_and, if_true]
      by_cases lt : s < k z
      · rw [if_pos lt, min_eq_right (by omega : s+1 ≤ k z), min_eq_right lt.le]
        ring
      · rw [if_neg lt, min_eq_left (by omega : k z ≤ s+1), min_eq_left (by omega : k z ≤ s)]
        ring
    · simp only [hz, false_and, if_false]
      ring

theorem baseSum (a : Fin n → Fin c) (M : Row n → ℕ) (j : Fin c) :
    base a M j = ∑ z, if j ∈ axes a z then bz a M z else 0 := by
  unfold base bz occ
  rw [filter_filter, sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hj : j ∈ axes a z
  · by_cases hm : 0 < M z
    · simp [hj, hm]
    · have : M z = 0 := by omega
      simp [hj, this]
  · simp [hj]

theorem canonSum {K : ℕ} (a : Fin n → Fin c) (B : Fin K → Row n → ℕ) (M : Row n → ℕ)
    (same : ∀ i, canon a (B i) = M) : canon a (fun x => ∑ i, B i x) = fun z => K * M z := by
  funext z
  have h : ∀ i, ∑ x ∈ univ.filter (fun x => normal a x = z), B i x = M z := fun i => congrFun (same i) z
  unfold canon
  rw [sum_comm]
  exact (sum_congr rfl (fun i _ => h i)).trans (by simp)

theorem sepsOf {K : ℕ} (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (D : ℕ) (pos : 0 < K)
    (w : Row n → ℕ) (hm : canon a w = fun z => K * M z)
    (di : ∀ f g, compared raw need f g → K*D ≤ distance w f g) : Seps a raw need M D := by
  rintro f g ⟨cmp,eq⟩
  have hh := di f g cmp
  rw [←distanceTransport a _ (regs f (mem_union_right _ cmp.1))
    (regs g (mem_union.mpr (cmp.2.imp_right And.left))) eq, hm] at hh
  unfold distance at hh
  rw [← mul_sum] at hh
  exact Nat.le_of_mul_le_mul_left hh pos

theorem distOf {K : ℕ} (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (D : ℕ)
    (w : Row n → ℕ) (hm : canon a w = fun z => K * M z) (hD : ∀ j, K*D ≤ flipMass a w j)
    (sep : Seps a raw need M D) : ∀ f g, compared raw need f g → K*D ≤ distance w f g := by
  intro f g cmp
  have rf := regs f (mem_union_right _ cmp.1)
  have rg := regs g (mem_union.mpr (cmp.2.imp_right And.left))
  by_cases e : changeAt a f=changeAt a g
  · rw [←distanceTransport a w rf rg e,hm]
    unfold distance
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (sep _ _ ⟨cmp,e⟩)
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp e
    exact (hD j).trans (distanceOfDelta a onto w rf rg j hj)

theorem sufficient (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (supp : ∀ z, normal a z≠z → M z=0)
    (valid : ℕ → (Row n → ℕ) → Prop)
    (crit : ∀ d w, valid d w ↔ (∀ j,d≤flipMass a w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g)
    (k : Row n → ℕ) (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z))
    (q : Fin c → ℕ) (D K : ℕ) (sep : Seps a raw need M D) (inc : Inc a M k D q K) :
    Stack a M valid q D K := by
  obtain ⟨y, hrow, hcol⟩ := inc
  have hS : ∀ z, ∃ S : Fin K → Finset (Fin c), z ∈ act a M →
      (∀ i, S i ⊆ axes a z ∧ (S i).card = k z) ∧ ∀ j, (∑ i, if j ∈ S i then 1 else 0) = y z j := by
    intro z
    by_cases hz : z ∈ act a M
    · obtain ⟨S, h1, h2⟩ := rowSplit (axes a z) (k z) K (y z) (hrow z hz).2 (hrow z hz).1
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hz⟩
  choose S hSp using hS
  have hO : ∀ (i : Fin K) (z : Row n), ∃ o : Fin c ≃ Fin c, ∀ s ∈ S z i, ∀ j ∉ S z i, o s < o j :=
    fun i z => frontOrder (S z i)
  choose o ho using hO
  let B : Fin K → Row n → ℕ := fun i => gbank a M (o i)
  let w := fun x => ∑ i, B i x
  have same : ∀ i, canon a (B i) = M := fun i => gbankCanon a onto M supp (o i)
  have coh : ∀ j x, Disjoint x (fiber a j) →
      (∀ i, B i x ≤ B i (x∪fiber a j)) ∨ (∀ i, B i (x∪fiber a j) ≤ B i x) :=
    fun j x hd => Or.inr (fun i => gbankDecreasing a M (o i) x j hd)
  have hm := canonSum a B M same
  have one : ∀ i j, flipMass a (B i) j = ∑ z, if j ∈ axes a z then
      bz a M z + (if z ∈ act a M ∧ j ∈ S z i then 2^(k z - 1) else 0) else 0 := by
    intro i j
    rw [gbankOverlap a onto M supp (o i) j]
    apply sum_congr rfl
    intro z _
    by_cases hj : j ∈ axes a z
    · rw [if_pos hj, if_pos hj, (pairsFiber a M k HK z).2 _ (rankBound (o i z) (axes a z) hj)]
      by_cases hz : z ∈ act a M
      · have sp := ((hSp z hz).1 i)
        have := rankFront (o i z) (S z i) (axes a z) sp.1 (ho i z) j hj
        rw [sp.2] at this
        simp only [hz, true_and, this]
      · simp [hz]
    · simp [hj]
  have tot : ∀ j, flipMass a w j = K * base a M j + K * dd a M D q j := by
    intro j
    rw [coherentOverlap a B coh j]
    simp only [one]
    rw [sum_comm]
    have e1 : ∀ z, (∑ i : Fin K, if j ∈ axes a z then
        bz a M z + (if z ∈ act a M ∧ j ∈ S z i then 2^(k z - 1) else 0) else 0) =
        K * (if j ∈ axes a z then bz a M z else 0) +
          (if z ∈ act a M then 2^(k z - 1) * y z j else 0) := by
      intro z
      by_cases hj : j ∈ axes a z
      · simp only [hj, if_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hz : z ∈ act a M
        · rw [if_pos hz, ← (hSp z hz).2 j, mul_sum]
          congr 1
          apply sum_congr rfl
          intro i _
          by_cases h : j ∈ S z i <;> simp [hz, h]
        · simp [hz]
      · simp only [hj, if_false, sum_const_zero, mul_zero, zero_add]
        by_cases hz : z ∈ act a M
        · rw [if_pos hz]
          have := (hrow z hz).2 j
          rw [if_neg hj] at this
          have : y z j = 0 := by omega
          rw [this, mul_zero]
        · rw [if_neg hz]
    rw [sum_congr rfl (fun z _ => e1 z), sum_add_distrib, ← mul_sum, ← baseSum, ← hcol j,
      ← sum_filter]
    congr 2
    ext z
    simp
  have big : ∀ j, K * max D (q j) ≤ flipMass a w j := by
    intro j
    rw [tot j, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold dd
    omega
  have hD : ∀ j, K*D ≤ flipMass a w j := fun j => (Nat.mul_le_mul_left K (le_max_left _ _)).trans (big j)
  refine ⟨B, same, coh, (crit _ w).mpr ⟨hD, distOf a onto raw need regs M D w hm hD sep⟩, fun j => ?_⟩
  exact (Nat.mul_le_mul_left K (le_max_right _ _)).trans (big j)

end
end PEqualNP.Outside.L_meta_59385.Base.Stk

namespace PEqualNP.Outside.L_meta_59385.Base.Stk
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube
open PEqualNP.Outside.L_meta_59385.Base.Greedy PEqualNP.Outside.L_meta_59385.Base.Tight
open PEqualNP.Outside.L_meta_59385.Base.Gen Classical
noncomputable section
variable {n c : ℕ}

theorem necessary (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ)
    (valid : ℕ → (Row n → ℕ) → Prop)
    (crit : ∀ d w, valid d w ↔ (∀ j,d≤flipMass a w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g)
    (k : Row n → ℕ) (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z))
    (q : Fin c → ℕ) (D K : ℕ) (pos : 0 < K) (tight : ∑ j, dd a M D q j = cap a M k univ)
    (st : Stack a M valid q D K) : Seps a raw need M D ∧ Inc a M k D q K := by
  obtain ⟨B, same, coh, hv, hq⟩ := st
  set w := fun x => ∑ i, B i x with hw
  obtain ⟨fl, di⟩ := (crit _ _).mp hv
  have hm := canonSum a B M same
  refine ⟨sepsOf a onto raw need regs M D pos w hm di, ?_⟩
  let ov : Fin K → Row n → Fin c → ℕ := fun i z j => localOverlap (fiberWeight a (B i) z) j
  have fw : ∀ j, flipMass a w j = ∑ i, ∑ z, ov i z j := by
    intro j
    rw [coherentOverlap a B coh j]
    exact sum_congr rfl (fun i _ => flipMass_split onto (B i) j)
  have ovz : ∀ i z j, j ∉ axes a z → ov i z j = 0 := by
    intro i z j h
    apply sum_eq_zero
    intro s _
    have ss : ¬ insert j s ⊆ axes a z := fun he => h (he (mem_insert_self _ _))
    simp [fiberWeight,ss]
  have ftot : ∀ i z, total (fiberWeight a (B i) z) = M z := by
    intro i z; rw [fiberWeight_total onto, same]
  have cut : ∀ i z (J : Finset (Fin c)), J ⊆ axes a z → ∑ j∈J, ov i z j ≤
      J.card * bz a M z + (if z ∈ act a M then 2^(k z-1) * min (k z) J.card else 0) := by
    intro i z J hJ
    have := cubeCut (fiberWeight a (B i) z) J
    rw [ftot] at this
    rw [← pairsRange a M k HK z J.card (card_le_card hJ)]
    exact this
  have big : ∀ j, K * max D (q j) ≤ flipMass a w j := by
    intro j
    by_cases h : D ≤ q j
    · rw [max_eq_right h]; exact hq j
    · rw [max_eq_left (by omega)]; exact fl j
  let Jp := univ.filter (fun j => base a M j < max D (q j))
  let U : Row n → ℕ := fun z => if z ∈ act a M then 2^(k z - 1) * k z else 0
  let X : Fin K → Row n → ℕ := fun i z => ∑ j ∈ Jp ∩ axes a z, ov i z j
  let bd : Row n → ℕ := fun z => (Jp ∩ axes a z).card * bz a M z + U z
  have Xb : ∀ i z, X i z ≤ bd z := by
    intro i z
    refine (cut i z _ inter_subset_right).trans ?_
    simp only [bd, U]
    split_ifs
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left _ _)) _
    · exact le_rfl
  have sumJ : ∑ j ∈ Jp, flipMass a w j = ∑ i, ∑ z, X i z := by
    simp only [fw]
    rw [sum_comm]
    apply sum_congr rfl; intro i _
    rw [sum_comm]
    apply sum_congr rfl; intro z _
    symm
    apply sum_subset inter_subset_left
    intro j hj hn
    exact ovz i z j (fun h => hn (mem_inter.mpr ⟨hj, h⟩))
  have kax : ∀ z ∈ act a M, k z < (axes a z).card := fun z hz => ((pairsFiber a M k HK z).1 hz).1
  have capU : cap a M k univ = ∑ z, U z := by
    unfold cap
    simp only [U]
    rw [sum_ite_mem univ (act a M), univ_inter]
    apply sum_congr rfl
    intro z hz
    rw [inter_univ, min_eq_left (kax z hz).le]
  have ddz : ∀ j ∉ Jp, dd a M D q j = 0 := by
    intro j hj
    have : ¬ base a M j < max D (q j) := fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩)
    unfold dd; omega
  have lhsK : ∑ j ∈ Jp, K * max D (q j) = K * (∑ z, (Jp ∩ axes a z).card * bz a M z + ∑ z, U z) := by
    rw [← mul_sum]
    congr 1
    have e1 : ∑ j ∈ Jp, max D (q j) = ∑ j ∈ Jp, base a M j + ∑ j ∈ Jp, dd a M D q j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have := (mem_filter.mp hj).2
      unfold dd; omega
    have e2 : ∑ j ∈ Jp, base a M j = ∑ z, (Jp ∩ axes a z).card * bz a M z := by
      simp only [baseSum]
      rw [sum_comm]
      apply sum_congr rfl; intro z _
      rw [sum_ite_mem, sum_const, smul_eq_mul]
    have e3 : ∑ j ∈ Jp, dd a M D q j = ∑ z, U z := by
      rw [← capU, ← tight]
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact ddz j hj
    rw [e1, e2, e3]
  have rhsB : ∑ i : Fin K, ∑ z, bd z = K * (∑ z, (Jp ∩ axes a z).card * bz a M z + ∑ z, U z) := by
    simp only [bd, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have le1 : ∑ j ∈ Jp, K * max D (q j) ≤ ∑ j ∈ Jp, flipMass a w j := sum_le_sum (fun j _ => big j)
  have le2 : ∑ i, ∑ z, X i z ≤ ∑ i : Fin K, ∑ z, bd z :=
    sum_le_sum (fun i _ => sum_le_sum (fun z _ => Xb i z))
  have eqX : ∀ i z, X i z = bd z := by
    have h1 : ∑ i, ∑ z, X i z = ∑ i : Fin K, ∑ z, bd z := by omega
    have h2 := (sum_eq_sum_iff_of_le (fun i _ => sum_le_sum (fun z _ => Xb i z))).mp h1
    intro i z
    exact (sum_eq_sum_iff_of_le (fun z _ => Xb i z)).mp (h2 i (mem_univ _)) z (mem_univ _)
  have eqF : ∀ j ∈ Jp, K * max D (q j) = flipMass a w j := by
    have h1 : ∑ j ∈ Jp, K * max D (q j) = ∑ j ∈ Jp, flipMass a w j := by omega
    exact (sum_eq_sum_iff_of_le (fun j _ => big j)).mp h1
  have shape : ∀ i z, ∀ j ∈ Jp ∩ axes a z, (ov i z j = bz a M z ∨
      (z ∈ act a M ∧ ov i z j = bz a M z + 2^(k z - 1))) := by
    intro i z j hj
    by_cases hz : z ∈ act a M
    · obtain ⟨k1, hr⟩ := HK z hz
      have rr := ((pairsFiber a M k HK z).1 hz).2
      rw [← ftot i z] at rr
      have hs : (Jp ∩ axes a z).card * ((total (fiberWeight a (B i) z) - 2^(k z))/2) + 2^(k z-1)*k z ≤
          ∑ j ∈ Jp ∩ axes a z, localOverlap (fiberWeight a (B i) z) j := by
        have hx : X i z = bd z := eqX i z
        have hX : X i z = ∑ j ∈ Jp ∩ axes a z, localOverlap (fiberWeight a (B i) z) j := rfl
        have hbd : bd z = (Jp ∩ axes a z).card * bz a M z + 2^(k z - 1) * k z := by
          simp only [bd, U, if_pos hz]
        have eb : bz a M z = (M z - 2^(k z))/2 := by unfold bz; rw [hr]
        rw [eb] at hbd
        rw [ftot i z]
        omega
      have t := (tightOverlap _ (axes a z) (Jp ∩ axes a z) inter_subset_right (k z) k1 (kax z hz) rr hs).1 j hj
      rw [ftot] at t
      have eb : bz a M z = (M z - 2^(k z))/2 := by unfold bz; rw [hr]
      rcases t with t|t
      · left; rw [eb]; exact t
      · right; exact ⟨hz, by rw [eb]; exact t⟩
    · left
      have one : ∀ j ∈ Jp ∩ axes a z, ov i z j ≤ bz a M z := by
        intro j hj
        have := cut i z {j} (singleton_subset_iff.mpr (mem_inter.mp hj).2)
        simp only [sum_singleton, card_singleton, if_neg hz, one_mul, add_zero] at this
        exact this
      have hx := eqX i z
      simp only [X, bd, U, if_neg hz, add_zero] at hx
      have hx' : ∑ j ∈ Jp ∩ axes a z, ov i z j = ∑ j ∈ Jp ∩ axes a z, bz a M z := by
        rw [hx, sum_const, smul_eq_mul]
      exact (sum_eq_sum_iff_of_le one).mp hx' j hj
  have cntA : ∀ i, ∀ z ∈ act a M, ((Jp ∩ axes a z).filter
      (fun j => ov i z j = bz a M z + 2^(k z - 1))).card = k z := by
    intro i z hz
    obtain ⟨k1, hr⟩ := HK z hz
    have rr := ((pairsFiber a M k HK z).1 hz).2
    rw [← ftot i z] at rr
    have hs : (Jp ∩ axes a z).card * ((total (fiberWeight a (B i) z) - 2^(k z))/2) + 2^(k z-1)*k z ≤
        ∑ j ∈ Jp ∩ axes a z, localOverlap (fiberWeight a (B i) z) j := by
      have hx : X i z = bd z := eqX i z
      have hX : X i z = ∑ j ∈ Jp ∩ axes a z, localOverlap (fiberWeight a (B i) z) j := rfl
      have hbd : bd z = (Jp ∩ axes a z).card * bz a M z + 2^(k z - 1) * k z := by
        simp only [bd, U, if_pos hz]
      have eb : bz a M z = (M z - 2^(k z))/2 := by unfold bz; rw [hr]
      rw [eb] at hbd
      rw [ftot i z]
      omega
    have t := (tightOverlap _ (axes a z) (Jp ∩ axes a z) inter_subset_right (k z) k1 (kax z hz) rr hs).2
    have eb : bz a M z = (M z - 2^(k z))/2 := by unfold bz; rw [hr]
    rw [ftot] at t
    rw [eb]
    exact t
  let ind : Fin K → Row n → Fin c → ℕ := fun i z j =>
    if z ∈ act a M ∧ j ∈ Jp ∩ axes a z ∧ ov i z j = bz a M z + 2^(k z - 1) then 1 else 0
  let y : Row n → Fin c → ℕ := fun z j => ∑ i, ind i z j
  have ovForm : ∀ i z, ∀ j ∈ Jp, ov i z j =
      (if j ∈ axes a z then bz a M z else 0) + 2^(k z - 1) * ind i z j := by
    intro i z j hj
    by_cases ha : j ∈ axes a z
    · have hja : j ∈ Jp ∩ axes a z := mem_inter.mpr ⟨hj, ha⟩
      rw [if_pos ha]
      rcases shape i z j hja with h|⟨hz, h⟩
      · have : ind i z j = 0 := by
          simp only [ind]
          rw [if_neg]
          rintro ⟨_, _, e⟩
          rw [h] at e
          have := Nat.two_pow_pos (k z - 1)
          omega
        rw [this, h]; ring
      · have : ind i z j = 1 := by simp only [ind]; rw [if_pos ⟨hz, hja, h⟩]
        rw [this, h]; ring
    · rw [if_neg ha, ovz i z j ha]
      have : ind i z j = 0 := by
        simp only [ind]; rw [if_neg]; rintro ⟨_, h, _⟩; exact ha (mem_inter.mp h).2
      rw [this]; ring
  refine ⟨y, fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · simp only [y]
    rw [sum_comm]
    have : ∀ i, ∑ j, ind i z j = k z := by
      intro i
      rw [← cntA i z hz, card_eq_sum_ones, sum_filter]
      symm
      rw [← sum_subset (subset_univ (Jp ∩ axes a z))]
      · apply sum_congr rfl
        intro j hj
        simp only [ind, hz, hj, true_and]
      · intro j _ hj
        simp only [ind, hj, false_and, and_false, if_false]
    rw [sum_congr rfl (fun i _ => this i)]
    simp
  · simp only [y]
    by_cases ha : j ∈ axes a z
    · rw [if_pos ha]
      calc ∑ i, ind i z j ≤ ∑ _i : Fin K, 1 := sum_le_sum (fun i _ => by simp only [ind]; split_ifs <;> omega)
        _ = K := by simp
    · rw [if_neg ha]
      apply le_of_eq
      apply sum_eq_zero
      intro i _
      simp only [ind]
      rw [if_neg]
      rintro ⟨_, h, _⟩
      exact ha (mem_inter.mp h).2
  · by_cases hj : j ∈ Jp
    · have e := eqF j hj
      rw [fw j] at e
      have e2 : ∑ i, ∑ z, ov i z j = K * base a M j + ∑ z, 2^(k z - 1) * y z j := by
        rw [sum_congr rfl (fun i _ => sum_congr rfl (fun z _ => ovForm i z j hj))]
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun i z => 2^(k z - 1) * ind i z j)]
        simp only [y, mul_sum, baseSum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      have e3 : ∑ z, 2^(k z - 1) * y z j = (act a M).sum (fun z => 2^(k z - 1) * y z j) := by
        symm
        apply sum_subset (subset_univ _)
        intro z _ hz
        have : y z j = 0 := by
          apply sum_eq_zero; intro i _; simp only [ind]; rw [if_neg]; rintro ⟨h, _⟩; exact hz h
        rw [this, mul_zero]
      have := (mem_filter.mp hj).2
      have md : max D (q j) = base a M j + dd a M D q j := by unfold dd; omega
      rw [md, Nat.mul_add] at e
      omega
    · rw [ddz j hj, mul_zero]
      apply sum_eq_zero
      intro z _
      have : y z j = 0 := by
        apply sum_eq_zero; intro i _; simp only [ind]; rw [if_neg]; rintro ⟨_, h, _⟩
        exact hj (mem_inter.mp h).1
      rw [this, mul_zero]

end
end PEqualNP.Outside.L_meta_59385.Base.Stk

namespace PEqualNP.Outside.L_meta_59385.Base.Stk
open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube
open PEqualNP.Outside.L_meta_59385.Base.Greedy PEqualNP.Outside.L_meta_59385.Base.Tight
open PEqualNP.Outside.L_meta_59385.Base.Gen Classical
noncomputable section
variable {n c : ℕ}

theorem incFits (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ) (D : ℕ) (q : Fin c → ℕ) (K : ℕ)
    (pos : 0 < K) (inc : Inc a M k D q K) : ∀ T, T.sum (dd a M D q) ≤ cap a M k T := by
  obtain ⟨y, hrow, hcol⟩ := inc
  intro T
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  simp only [← hcol]
  rw [sum_comm]
  unfold cap
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [← mul_sum, mul_left_comm]
  apply Nat.mul_le_mul_left
  have h1 : ∑ j ∈ T, y z j ≤ K * k z := by
    rw [← (hrow z hz).1]; exact sum_le_sum_of_subset (subset_univ _)
  have h2 : ∑ j ∈ T, y z j ≤ K * (axes a z ∩ T).card := by
    calc ∑ j ∈ T, y z j ≤ ∑ j ∈ T, (if j ∈ axes a z then K else 0) := sum_le_sum (fun j _ => (hrow z hz).2 j)
      _ = K * (axes a z ∩ T).card := by
        rw [sum_ite_mem, sum_const, smul_eq_mul, mul_comm, inter_comm]
  rcases le_total (k z) ((axes a z ∩ T).card) with h|h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

theorem fitsInc (a : Fin n → Fin c) (M : Row n → ℕ) (k : Row n → ℕ) (D : ℕ) (q : Fin c → ℕ)
    (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z))
    (tight : ∑ j, dd a M D q j = cap a M k univ) (fits : ∀ T, T.sum (dd a M D q) ≤ cap a M k T) :
    Inc a M k D q (2^((act a M).sup (fun z => k z - 1))) := by
  have kax : ∀ z ∈ act a M, k z ≤ (axes a z).card := fun z hz => ((pairsFiber a M k HK z).1 hz).1.le
  have capE : ∀ T, cap a M k T = ∑ z ∈ act a M, 2^(k z - 1) * min (k z) ((axes a z ∩ T).card) :=
    fun T => rfl
  have tight' : ∑ j, dd a M D q j = ∑ z ∈ act a M, 2^(k z - 1) * k z := by
    rw [tight, capE]; apply sum_congr rfl; intro z hz; rw [inter_univ, min_eq_left (kax z hz)]
  obtain ⟨g, hg, hgc⟩ := Flow.galeFlow (act a M) (axes a) (fun z => 2^(k z - 1)) k (dd a M D q)
    (fun T => by rw [← capE]; exact fits T) tight'
  set e := (act a M).sup (fun z => k z - 1)
  have dv : ∀ z ∈ act a M, 2^e / 2^(k z - 1) * 2^(k z - 1) = 2^e := fun z hz =>
    Nat.div_mul_cancel (pow_dvd_pow 2 (le_sup (f := fun z => k z - 1) hz))
  refine ⟨fun z j => 2^e / 2^(k z - 1) * g z j, fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [← mul_sum, (hg z hz).1, ← mul_assoc, dv z hz]
  · have := (hg z hz).2 j
    dsimp only
    split_ifs at this ⊢ with h
    · calc 2^e / 2^(k z - 1) * g z j ≤ 2^e / 2^(k z - 1) * 2^(k z - 1) := Nat.mul_le_mul_left _ this
        _ = 2^e := dv z hz
    · have : g z j = 0 := by omega
      rw [this, mul_zero]
  · rw [← hgc j, mul_sum]
    apply sum_congr rfl
    intro z hz
    rw [← mul_assoc, mul_comm (2^(k z - 1)), dv z hz]

theorem assemble (a : Fin n → Fin c) (onto : Function.Surjective a) (raw need : Finset (Col n))
    (regs : ∀ f∈raw∪need, regular a f) (M : Row n → ℕ) (supp : ∀ z, normal a z≠z → M z=0)
    (valid : ℕ → (Row n → ℕ) → Prop)
    (crit : ∀ d w, valid d w ↔ (∀ j,d≤flipMass a w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g)
    (k : Row n → ℕ) (HK : ∀ z ∈ act a M, 0 < k z ∧ res a M z = 2^(k z))
    (q : Fin c → ℕ) (D : ℕ) (tight : ∑ j, dd a M D q j = cap a M k univ) :
    (∀ K, 0 < K → (Stack a M valid q D K ↔ Seps a raw need M D ∧ Inc a M k D q K)) ∧
    ((∃ K, 0 < K ∧ Stack a M valid q D K) ↔
      Seps a raw need M D ∧ ∀ T, T.sum (dd a M D q) ≤ cap a M k T) ∧
    ((Seps a raw need M D ∧ ∀ T, T.sum (dd a M D q) ≤ cap a M k T) ↔
      Stack a M valid q D (2^((act a M).sup (fun z => k z - 1)))) := by
  have C1 : ∀ K, 0 < K → (Stack a M valid q D K ↔ Seps a raw need M D ∧ Inc a M k D q K) :=
    fun K pos => ⟨necessary a onto raw need regs M valid crit k HK q D K pos tight,
      fun h => sufficient a onto raw need regs M supp valid crit k HK q D K h.1 h.2⟩
  have Lpos : 0 < 2^((act a M).sup (fun z => k z - 1)) := Nat.two_pow_pos _
  have fwd : (Seps a raw need M D ∧ ∀ T, T.sum (dd a M D q) ≤ cap a M k T) →
      Stack a M valid q D (2^((act a M).sup (fun z => k z - 1))) :=
    fun h => sufficient a onto raw need regs M supp valid crit k HK q D _ h.1 (fitsInc a M k D q HK tight h.2)
  have bwd : ∀ K, 0 < K → Stack a M valid q D K →
      (Seps a raw need M D ∧ ∀ T, T.sum (dd a M D q) ≤ cap a M k T) := by
    intro K pos st
    obtain ⟨s, i⟩ := necessary a onto raw need regs M valid crit k HK q D K pos tight st
    exact ⟨s, incFits a M k D q K pos i⟩
  exact ⟨C1, ⟨fun ⟨K, pos, st⟩ => bwd K pos st, fun h => ⟨_, Lpos, fwd h⟩⟩, ⟨fwd, bwd _ Lpos⟩⟩

end
end PEqualNP.Outside.L_meta_59385.Base.Stk

open Finset PEqualNP.Outside.L_meta_59385.Base.Sample PEqualNP.Outside.L_meta_59385.Base.Cube PEqualNP.Outside.L_meta_59385.Base.Greedy PEqualNP.Outside.L_meta_59385.Base.Stk

namespace PEqualNP.Outside.L_meta_59385
theorem Base : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
    let volume := fun z : W => 2^(axes z).card
    let r := fun z : W => min (M z % volume z) (volume z - M z % volume z)
    let base := fun j : Fin c => (occ.filter (fun z => j ∈ axes z)).sum (fun z => (M z-r z)/2)
    let active := occ.filter (fun z => 0 < r z)
    ∀ k : W → Nat, (∀ z ∈ active, 0 < k z ∧ r z = 2^(k z)) →
      let u := fun z : W => 2^(k z-1)
      let e := active.sup (fun z => k z-1)
      let L := 2^e
      let cap := fun T : Finset (Fin c) =>
        active.sum (fun z => u z * min (k z) ((axes z ∩ T).card))
      ∀ (D : Nat) (q : Fin c → Nat),
        let d := fun j : Fin c => max D (q j) - base j
        let columns := ∀ f g, comparable f g → D ≤ dist M f g
        let fits := ∀ T : Finset (Fin c), T.sum d ≤ cap T
        let stack := fun K : Nat =>
          ∃ B : Fin K → W → Nat, (∀ i, canonMass (B i) = M) ∧
            (∀ j, ∀ x ∈ low j,
              (∀ i, B i x ≤ B i (x ∪ comp j)) ∨ (∀ i, B i (x ∪ comp j) ≤ B i x)) ∧
            let w := fun x => ∑ i, B i x
            valid (K*D) w ∧ ∀ j, K*q j ≤ overlap w j
        (∑ j, d j) = cap Finset.univ →
        let incidence := fun K : Nat =>
          ∃ y : W → Fin c → Nat,
            (∀ z ∈ active, (∑ j, y z j) = K*k z ∧
              ∀ j, y z j ≤ (if j ∈ axes z then K else 0)) ∧
            ∀ j, active.sum (fun z => u z*y z j) = K*d j
        (∀ K : Nat, 0 < K → (stack K ↔ columns ∧ incidence K)) ∧
        ((∃ K : Nat, 0 < K ∧ stack K) ↔ columns ∧ fits) ∧
        ((columns ∧ fits) ↔ stack L) := by
  classical
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap Ax M hM occ0 volume r base0 active k hk u e L cap0 D q d columns fits stack tight incidence
  have hcomp : comp = fiber color := by funext j; ext i; simp [comp]
  have hnorm : norm = normal color := by funext x; ext i; simp [norm,hcomp]
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,PEqualNP.Outside.L_meta_59385.Base.Sample.val]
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
  have hr : ∀ f ∈ raw ∪ need, regular color f := by
    convert graph_regular E color conn using 1
    congr!
  have crit (d) (w : W → ℕ) : valid d w ↔ (∀ j,d≤flipMass color w j) ∧ ∀ f g, compared raw need f g → d≤distance w f g :=
    valid_iff_distanceBounds E color sorted onto conn d w
  have supp : ∀ z, normal color z≠z → M z=0 := by simpa only [hnorm] using hM
  have Hres : r = res color M := by
    funext z
    simp only [r, volume, res, vol, hax]
  have Hocc : occ0 = PEqualNP.Outside.L_meta_59385.Base.Stk.occ M := by ext z; simp [occ0, PEqualNP.Outside.L_meta_59385.Base.Stk.occ]
  have Hact : active = act color M := by ext z; simp [active, act, Hocc, Hres]
  have Hbase : base0 = PEqualNP.Outside.L_meta_59385.Base.Stk.base color M := by
    funext j
    simp only [base0, PEqualNP.Outside.L_meta_59385.Base.Stk.base, Hocc, Hres, hax]
    congr!
  have Hcap : cap0 = PEqualNP.Outside.L_meta_59385.Base.Stk.cap color M k := by
    funext T
    simp only [cap0, PEqualNP.Outside.L_meta_59385.Base.Stk.cap, Hact, hax, u]
    congr!
  have Hdd : d = dd color M D q := by
    funext j
    simp only [d, dd, Hbase]
  have HK : ∀ z ∈ act color M, 0 < k z ∧ res color M z = 2^(k z) := by
    rw [← Hact, ← Hres]; exact hk
  have Hcol : columns ↔ Seps color raw need M D := by
    simp only [columns, Seps, hcom, hd]
    exact Iff.rfl
  have Hfits : fits ↔ ∀ T, T.sum (dd color M D q) ≤ PEqualNP.Outside.L_meta_59385.Base.Stk.cap color M k T := by
    simp only [fits, Hdd, Hcap]
  have Hstack : ∀ K, stack K ↔ Stack color M valid q D K := by
    intro K
    simp only [stack, Stack, hm, hlow, hcomp, hov]
    congr!
  have Hinc : ∀ K, incidence K ↔ Inc color M k D q K := by
    intro K
    simp only [incidence, Inc, Hact, hax, Hdd, u]
    congr!
  have Htight : ∑ j, dd color M D q j = PEqualNP.Outside.L_meta_59385.Base.Stk.cap color M k univ := by
    rw [← Hdd, ← Hcap]; exact tight
  have HL : L = 2^((act color M).sup (fun z => k z - 1)) := by
    simp only [L, e, Hact]
    congr!
  have A := assemble color onto raw need hr M supp valid crit k HK q D Htight
  simp only [Hstack, Hinc, Hcol, Hfits, HL]
  exact A

end PEqualNP.Outside.L_meta_59385

namespace PEqualNP.Outside.L_meta_59385.Per
open Finset Classical

noncomputable section

-- an additive and subtractive set of naturals containing a positive L is the multiples of some g
theorem period (Q : ℕ → Prop) (hadd : ∀ a b, Q a → Q b → Q (a+b))
    (hsub : ∀ a b, b ≤ a → Q a → Q b → Q (a-b)) (L : ℕ) (hL : 0 < L) (hQL : Q L) :
    ∃ g, 0 < g ∧ g ∣ L ∧ ∀ K, Q K ↔ g ∣ K := by
  have ex : ∃ g, 0 < g ∧ Q g := ⟨L, hL, hQL⟩
  have hg := Nat.find_spec ex
  have h0 : Q 0 := by simpa using hsub L L le_rfl hQL hQL
  have hmul : ∀ t, Q (Nat.find ex * t) := by
    intro t
    induction t with
    | zero => simpa using h0
    | succ t ih => rw [Nat.mul_succ]; exact hadd _ _ ih hg.2
  have hdiv : ∀ K, Q K → Nat.find ex ∣ K := by
    intro K hK
    have hr : Q (K % Nat.find ex) := by
      have h1 := hsub K (Nat.find ex * (K / Nat.find ex)) (Nat.mul_div_le K _) hK (hmul _)
      have h2 := Nat.div_add_mod K (Nat.find ex)
      have h3 : K - Nat.find ex * (K / Nat.find ex) = K % Nat.find ex := by omega
      rwa [h3] at h1
    by_contra hnd
    have pos : 0 < K % Nat.find ex := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    exact Nat.find_min ex (Nat.mod_lt K hg.1) ⟨pos, hr⟩
  exact ⟨Nat.find ex, hg.1, hdiv L hQL, fun K => ⟨hdiv K, fun ⟨t, ht⟩ => ht ▸ hmul t⟩⟩

variable {ζ : Type} [Fintype ζ] {c : ℕ}

def Inv (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (T : Finset (Fin c)) : Prop :=
  ∀ z ∈ Z, Φ z ⊆ T ∨ Disjoint (Φ z) T

def Lat (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (v : Fin c → ℤ) : Prop :=
  ∃ ν : ζ → Fin c → ℤ, (∀ z j, j ∉ Φ z → ν z j = 0) ∧ (∀ z, ∑ j, ν z j = 0) ∧
    ∀ j, v j = ∑ z ∈ Z, ν z j

theorem lat_zero (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) : Lat Z Φ (fun _ => 0) :=
  ⟨fun _ _ => 0, by simp, by simp, by simp⟩

theorem lat_add {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {v w : Fin c → ℤ}
    (hv : Lat Z Φ v) (hw : Lat Z Φ w) : Lat Z Φ (fun j => v j + w j) := by
  obtain ⟨ν, h1, h2, h3⟩ := hv
  obtain ⟨μ, g1, g2, g3⟩ := hw
  refine ⟨fun z j => ν z j + μ z j, ?_, ?_, ?_⟩
  · intro z j hj; simp [h1 z j hj, g1 z j hj]
  · intro z; rw [sum_add_distrib, h2, g2, add_zero]
  · intro j; dsimp only; rw [h3 j, g3 j, sum_add_distrib]

theorem lat_smul {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {v : Fin c → ℤ} (a : ℤ)
    (hv : Lat Z Φ v) : Lat Z Φ (fun j => a * v j) := by
  obtain ⟨ν, h1, h2, h3⟩ := hv
  refine ⟨fun z j => a * ν z j, ?_, ?_, ?_⟩
  · intro z j hj; simp [h1 z j hj]
  · intro z; rw [← mul_sum, h2, mul_zero]
  · intro j; dsimp only; rw [h3 j, mul_sum]

theorem lat_sum {ι : Type} {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} (s : Finset ι)
    (f : ι → Fin c → ℤ) (h : ∀ i ∈ s, Lat Z Φ (f i)) : Lat Z Φ (fun j => ∑ i ∈ s, f i j) := by
  induction s using Finset.induction_on with
  | empty => simpa using lat_zero Z Φ
  | insert i s hi ih =>
    have := lat_add (h i (mem_insert_self i s)) (ih (fun t ht => h t (mem_insert_of_mem ht)))
    simpa [sum_insert hi] using this

def dl (i l : Fin c) : Fin c → ℤ := fun t => (if t = i then 1 else 0) - (if t = l then 1 else 0)

theorem lat_edge {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {z : ζ} (hz : z ∈ Z) {i l : Fin c}
    (hi : i ∈ Φ z) (hl : l ∈ Φ z) : Lat Z Φ (dl i l) := by
  refine ⟨fun z' j => if z' = z then dl i l j else 0, ?_, ?_, ?_⟩
  · intro z' j hj
    dsimp only
    split_ifs with h
    · subst h
      have h1 : j ≠ i := fun e => hj (e ▸ hi)
      have h2 : j ≠ l := fun e => hj (e ▸ hl)
      simp [dl, h1, h2]
    · rfl
  · intro z'
    dsimp only
    split_ifs
    · simp [dl, sum_sub_distrib]
    · simp
  · intro j
    dsimp only
    rw [sum_ite_eq' Z z (fun _ => dl i l j)]
    simp [hz]

theorem lat_trans {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {i l t : Fin c}
    (h1 : Lat Z Φ (dl i l)) (h2 : Lat Z Φ (dl l t)) : Lat Z Φ (dl i t) := by
  have := lat_add h1 h2
  have e : (fun j => dl i l j + dl l t j) = dl i t := by funext j; simp only [dl]; ring
  rwa [e] at this

theorem lat_refl (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (i : Fin c) : Lat Z Φ (dl i i) := by
  have e : dl i i = fun _ => (0:ℤ) := by funext j; simp [dl]
  rw [e]; exact lat_zero Z Φ

def atom (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) : Finset (Fin c) :=
  univ.filter (fun i => ∀ T, Inv Z Φ T → t ∈ T → i ∈ T)

theorem mem_atom {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i : Fin c} :
    i ∈ atom Z Φ t ↔ ∀ T, Inv Z Φ T → t ∈ T → i ∈ T := by
  simp [atom]

theorem atom_self (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) : t ∈ atom Z Φ t :=
  mem_atom.mpr (fun _ _ h => h)

theorem inv_compl {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {T : Finset (Fin c)}
    (h : Inv Z Φ T) : Inv Z Φ Tᶜ := by
  intro z hz
  rcases h z hz with h1 | h1
  · right
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (Finset.mem_compl.mp hb) (h1 ha)
  · left
    intro a ha
    exact Finset.mem_compl.mpr (Finset.disjoint_left.mp h1 ha)

theorem atom_symm {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i : Fin c}
    (h : i ∈ atom Z Φ t) : t ∈ atom Z Φ i := by
  rw [mem_atom] at h ⊢
  intro T hT hi
  by_contra ht
  have := h Tᶜ (inv_compl hT) (Finset.mem_compl.mpr ht)
  exact (Finset.mem_compl.mp this) hi

theorem atom_trans {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i l : Fin c}
    (h : i ∈ atom Z Φ t) (h' : l ∈ atom Z Φ i) : l ∈ atom Z Φ t := by
  rw [mem_atom] at h h' ⊢
  exact fun T hT ht => h' T hT (h T hT ht)

theorem atom_eq {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i : Fin c}
    (h : i ∈ atom Z Φ t) : atom Z Φ i = atom Z Φ t := by
  ext l
  exact ⟨fun hl => atom_trans h hl, fun hl => atom_trans (atom_symm h) hl⟩

theorem atom_inv (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) : Inv Z Φ (atom Z Φ t) := by
  intro z hz
  by_cases hex : ∃ i ∈ Φ z, i ∈ atom Z Φ t
  · obtain ⟨i, hi, hit⟩ := hex
    left
    intro i' hi'
    rw [mem_atom] at hit ⊢
    intro T hT ht
    rcases hT z hz with h1 | h1
    · exact h1 hi'
    · exact absurd (hit T hT ht) (Finset.disjoint_left.mp h1 hi)
  · right
    rw [Finset.disjoint_left]
    intro i hi hit
    exact hex ⟨i, hi, hit⟩

theorem same_atom {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {z : ζ} (hz : z ∈ Z) {i i' : Fin c}
    (hi : i ∈ Φ z) (hi' : i' ∈ Φ z) : i' ∈ atom Z Φ i := by
  rcases atom_inv Z Φ i z hz with h1 | h1
  · exact h1 hi'
  · exact absurd (atom_self Z Φ i) (Finset.disjoint_left.mp h1 hi)

theorem reach_inv (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) :
    Inv Z Φ (univ.filter (fun i => Lat Z Φ (dl i t))) := by
  intro z hz
  by_cases hex : ∃ i ∈ Φ z, Lat Z Φ (dl i t)
  · obtain ⟨i, hi, hl⟩ := hex
    left
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and]
    exact lat_trans (lat_edge hz hi' hi) hl
  · right
    rw [Finset.disjoint_left]
    intro i hi hit
    simp only [mem_filter, mem_univ, true_and] at hit
    exact hex ⟨i, hi, hit⟩

theorem atom_lat {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i : Fin c}
    (h : i ∈ atom Z Φ t) : Lat Z Φ (dl i t) := by
  rw [mem_atom] at h
  have := h _ (reach_inv Z Φ t) (by simp only [mem_filter, mem_univ, true_and]; exact lat_refl Z Φ t)
  simpa using this

def rep (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) : Fin c :=
  (atom Z Φ t).min' ⟨t, atom_self Z Φ t⟩

theorem rep_mem (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (t : Fin c) : rep Z Φ t ∈ atom Z Φ t :=
  min'_mem _ _

theorem rep_congr {Z : Finset ζ} {Φ : ζ → Finset (Fin c)} {t i : Fin c}
    (h : atom Z Φ i = atom Z Φ t) : rep Z Φ i = rep Z Φ t := by
  unfold rep
  congr 1

-- the lattice lemma: divisibility of every invariant block sum gives a lattice point modulo m
theorem comp (Z : Finset ζ) (Φ : ζ → Finset (Fin c)) (x : Fin c → ℤ) (m : ℤ)
    (h : ∀ T, Inv Z Φ T → m ∣ ∑ j ∈ T, x j) :
    ∃ ν : ζ → Fin c → ℤ, (∀ z j, j ∉ Φ z → ν z j = 0) ∧ (∀ z, ∑ j, ν z j = 0) ∧
      ∀ j, m ∣ x j - ∑ z ∈ Z, ν z j := by
  have hlat : Lat Z Φ (fun j => ∑ t, x t * dl t (rep Z Φ t) j) :=
    lat_sum univ _ (fun t _ => lat_smul (x t) (atom_lat (atom_symm (rep_mem Z Φ t))))
  obtain ⟨ν, h1, h2, h3⟩ := hlat
  refine ⟨ν, h1, h2, fun j => ?_⟩
  rw [← h3 j]
  dsimp only
  have hcomp : ∑ t, x t * dl t (rep Z Φ t) j =
      x j - ∑ t ∈ univ.filter (fun t => rep Z Φ t = j), x t := by
    simp only [dl, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    rw [sum_filter]
    congr 1
    · simp [eq_comm]
    · apply sum_congr rfl; intro t _; simp [eq_comm]
  rw [hcomp, sub_sub_cancel]
  apply h
  intro z hz
  by_cases hex : ∃ i ∈ Φ z, rep Z Φ i = j
  · obtain ⟨i, hi, hij⟩ := hex
    left
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and]
    rw [← hij]
    exact rep_congr (atom_eq (same_atom hz hi hi'))
  · right
    rw [Finset.disjoint_left]
    intro i hi hit
    simp only [mem_filter, mem_univ, true_and] at hit
    exact hex ⟨i, hi, hit⟩

theorem sum_T_zero {Φ : Finset (Fin c)} {ν : Fin c → ℤ} {T : Finset (Fin c)}
    (hs : ∀ j, j ∉ Φ → ν j = 0) (h0 : ∑ j, ν j = 0) (hT : Φ ⊆ T ∨ Disjoint Φ T) :
    ∑ j ∈ T, ν j = 0 := by
  rcases hT with h | h
  · rw [← h0]
    apply sum_subset (subset_univ T)
    intro j _ hj
    exact hs j (fun hp => hj (h hp))
  · apply sum_eq_zero
    intro j hj
    exact hs j (Finset.disjoint_right.mp h hj)

-- levels: weights 2^(a z); block sums divisible level by level give an exact lattice point
theorem levels (P : Finset ζ) (Φ : ζ → Finset (Fin c)) (a : ζ → ℕ) (e : ℕ)
    (hae : ∀ z ∈ P, a z ≤ e) (v : Fin c → ℤ)
    (hlev : ∀ h, h ≤ e → ∀ T, Inv (P.filter (fun z => a z < h)) Φ T →
      (2:ℤ)^h ∣ ∑ j ∈ T, v j)
    (htop : ∀ T, Inv P Φ T → ∑ j ∈ T, v j = 0) :
    ∃ la : ζ → Fin c → ℤ, (∀ z j, j ∉ Φ z → la z j = 0) ∧ (∀ z, ∑ j, la z j = 0) ∧
      ∀ j, v j = ∑ z ∈ P, 2^(a z) * la z j := by
  have claim : ∀ h, h ≤ e → ∃ la : ζ → Fin c → ℤ, (∀ z j, j ∉ Φ z → la z j = 0) ∧
      (∀ z, ∑ j, la z j = 0) ∧ (∀ z, h ≤ a z → ∀ j, la z j = 0) ∧
      ∀ j, (2:ℤ)^h ∣ v j - ∑ z ∈ P, 2^(a z) * la z j := by
    intro h
    induction h with
    | zero =>
      intro _
      exact ⟨fun _ _ => 0, by simp, by simp, by simp, by simp⟩
    | succ h ih =>
      intro hle
      obtain ⟨la, s1, s2, s3, s4⟩ := ih (by omega)
      set w : Fin c → ℤ := fun j => v j - ∑ z ∈ P, 2^(a z) * la z j with hw
      have hww : ∀ j, w j = 2^h * (w j / 2^h) := fun j => (Int.mul_ediv_cancel' (s4 j)).symm
      have hT : ∀ T, Inv (P.filter (fun z => a z < h+1)) Φ T → (2:ℤ) ∣ ∑ j ∈ T, w j / 2^h := by
        intro T hTi
        have e1 : ∑ j ∈ T, w j = ∑ j ∈ T, v j := by
          simp only [hw, sum_sub_distrib]
          rw [sum_comm]
          have : ∑ z ∈ P, ∑ j ∈ T, 2^(a z) * la z j = 0 := by
            apply sum_eq_zero
            intro z hz
            rw [← mul_sum]
            by_cases hz' : a z < h+1
            · rw [sum_T_zero (s1 z) (s2 z) (hTi z (mem_filter.mpr ⟨hz, hz'⟩)), mul_zero]
            · rw [sum_eq_zero (fun j _ => s3 z (by omega) j), mul_zero]
          rw [this, sub_zero]
        have e2 := hlev (h+1) hle T hTi
        rw [← e1] at e2
        have e3 : ∑ j ∈ T, w j = 2^h * ∑ j ∈ T, w j / 2^h := by
          rw [mul_sum]; exact sum_congr rfl (fun j _ => hww j)
        rw [e3, pow_succ] at e2
        exact (mul_dvd_mul_iff_left (pow_ne_zero h (by norm_num))).mp e2
      obtain ⟨ν, n1, n2, n3⟩ := comp (P.filter (fun z => a z < h+1)) Φ (fun j => w j / 2^h) 2 hT
      refine ⟨fun z j => la z j + if a z < h+1 then 2^(h - a z) * ν z j else 0, ?_, ?_, ?_, ?_⟩
      · intro z j hj
        simp [s1 z j hj, n1 z j hj]
      · intro z
        rw [sum_add_distrib, s2 z, zero_add]
        split_ifs
        · rw [← mul_sum, n2 z, mul_zero]
        · simp
      · intro z hz j
        have : ¬ a z < h+1 := by omega
        simp [s3 z (by omega) j, this]
      · intro j
        have e4 : ∑ z ∈ P, 2^(a z) * (la z j + if a z < h+1 then 2^(h - a z) * ν z j else 0) =
            ∑ z ∈ P, 2^(a z) * la z j + 2^h * ∑ z ∈ P.filter (fun z => a z < h+1), ν z j := by
          simp only [mul_add, sum_add_distrib]
          congr 1
          rw [mul_sum, sum_filter]
          apply sum_congr rfl
          intro z _
          split_ifs with hz
          · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
          · simp
        rw [e4]
        have e5 : v j - (∑ z ∈ P, 2^(a z) * la z j + 2^h * ∑ z ∈ P.filter (fun z => a z < h+1), ν z j)
            = 2^h * (w j / 2^h - ∑ z ∈ P.filter (fun z => a z < h+1), ν z j) := by
          rw [mul_sub, ← hww j, hw]; ring
        rw [e5, pow_succ]
        exact mul_dvd_mul_left _ (n3 j)
  obtain ⟨la, s1, s2, _, s4⟩ := claim e le_rfl
  set w : Fin c → ℤ := fun j => v j - ∑ z ∈ P, 2^(a z) * la z j with hw
  have hww : ∀ j, w j = 2^e * (w j / 2^e) := fun j => (Int.mul_ediv_cancel' (s4 j)).symm
  have hT : ∀ T, Inv P Φ T → (0:ℤ) ∣ ∑ j ∈ T, w j / 2^e := by
    intro T hTi
    have e1 : ∑ j ∈ T, w j = 0 := by
      simp only [hw, sum_sub_distrib]
      rw [sum_comm, htop T hTi]
      have : ∑ z ∈ P, ∑ j ∈ T, 2^(a z) * la z j = 0 := by
        apply sum_eq_zero
        intro z hz
        rw [← mul_sum, sum_T_zero (s1 z) (s2 z) (hTi z hz), mul_zero]
      rw [this, sub_zero]
    have e3 : ∑ j ∈ T, w j = 2^e * ∑ j ∈ T, w j / 2^e := by
      rw [mul_sum]; exact sum_congr rfl (fun j _ => hww j)
    rw [e3] at e1
    rw [zero_dvd_iff]
    exact (mul_eq_zero.mp e1).resolve_left (pow_ne_zero e (by norm_num))
  obtain ⟨ν, n1, n2, n3⟩ := comp P Φ (fun j => w j / 2^e) 0 hT
  refine ⟨fun z j => la z j + 2^(e - a z) * ν z j, ?_, ?_, ?_⟩
  · intro z j hj
    simp [s1 z j hj, n1 z j hj]
  · intro z
    rw [sum_add_distrib, s2 z, ← mul_sum, n2 z, mul_zero, add_zero]
  · intro j
    have n3' : w j / 2^e = ∑ z ∈ P, ν z j := by
      have := n3 j
      rw [zero_dvd_iff, sub_eq_zero] at this
      exact this
    have e4 : ∑ z ∈ P, 2^(a z) * (la z j + 2^(e - a z) * ν z j) =
        ∑ z ∈ P, 2^(a z) * la z j + 2^e * ∑ z ∈ P, ν z j := by
      simp only [mul_add, sum_add_distrib]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hae z hz)]
    rw [e4, ← n3', ← hww j, hw]
    ring

end
end PEqualNP.Outside.L_meta_59385.Per

namespace PEqualNP.Outside.L_meta_59385.Per
open Finset Classical

noncomputable section

variable {ζ : Type} [Fintype ζ] {c : ℕ}

def capF (P : Finset ζ) (A : ζ → Finset (Fin c)) (k u : ζ → ℕ) (T : Finset (Fin c)) : ℕ :=
  ∑ z ∈ P, u z * min (k z) ((A z ∩ T).card)

def Sol (P : Finset ζ) (A : ζ → Finset (Fin c)) (k u : ζ → ℕ) (d : Fin c → ℕ) (K : ℕ)
    (y : ζ → Fin c → ℕ) : Prop :=
  (∀ z ∈ P, ∑ j, y z j = K * k z ∧ ∀ j, y z j ≤ if j ∈ A z then K else 0) ∧
  ∀ j, ∑ z ∈ P, u z * y z j = K * d j

def Allowed (P : Finset ζ) (A : ζ → Finset (Fin c)) (k u : ζ → ℕ) (d : Fin c → ℕ) (z : ζ)
    (S : Finset (Fin c)) : Prop :=
  S ⊆ A z ∧ S.card = k z ∧ ∀ T : Finset (Fin c), ∑ j ∈ T, d j = capF P A k u T →
    (S ∩ T).card = min (k z) ((A z ∩ T).card)

def Free (P : Finset ζ) (A : ζ → Finset (Fin c)) (k u : ζ → ℕ) (d : Fin c → ℕ) (z : ζ) :
    Finset (Fin c) :=
  (A z).filter (fun j => (∃ S, Allowed P A k u d z S ∧ j ∈ S) ∧ ∃ S, Allowed P A k u d z S ∧ j ∉ S)

variable {P : Finset ζ} {A : ζ → Finset (Fin c)} {k u : ζ → ℕ} {d : Fin c → ℕ}

theorem sol_add {K K' : ℕ} {y y' : ζ → Fin c → ℕ} (h : Sol P A k u d K y) (h' : Sol P A k u d K' y') :
    Sol P A k u d (K + K') (fun z j => y z j + y' z j) := by
  refine ⟨fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · rw [sum_add_distrib, (h.1 z hz).1, (h'.1 z hz).1, add_mul]
  · have a1 := (h.1 z hz).2 j
    have a2 := (h'.1 z hz).2 j
    dsimp only
    split_ifs at a1 a2 ⊢ <;> omega
  · simp only [mul_add, sum_add_distrib, h.2 j, h'.2 j, add_mul]

theorem sol_le {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y) {z : ζ} (hz : z ∈ P) (j : Fin c) :
    y z j ≤ K := by
  have := (h.1 z hz).2 j
  split_ifs at this <;> omega

theorem colBound {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y) {z : ζ} (hz : z ∈ P)
    (T : Finset (Fin c)) : ∑ j ∈ T, y z j ≤ K * min (k z) ((A z ∩ T).card) := by
  have h1 : ∑ j ∈ T, y z j ≤ K * k z := by
    rw [← (h.1 z hz).1]; exact sum_le_sum_of_subset (subset_univ _)
  have h2 : ∑ j ∈ T, y z j ≤ K * (A z ∩ T).card := by
    calc ∑ j ∈ T, y z j ≤ ∑ j ∈ T, (if j ∈ A z then K else 0) := sum_le_sum (fun j _ => (h.1 z hz).2 j)
      _ = K * (A z ∩ T).card := by
        rw [sum_ite_mem, sum_const, smul_eq_mul, mul_comm, inter_comm]
  rcases le_total (k z) ((A z ∩ T).card) with h3|h3
  · rw [min_eq_left h3]; exact h1
  · rw [min_eq_right h3]; exact h2

theorem weightedT {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y) (T : Finset (Fin c)) :
    K * ∑ j ∈ T, d j = ∑ z ∈ P, u z * ∑ j ∈ T, y z j := by
  rw [mul_sum]
  simp only [← h.2, mul_sum]
  exact sum_comm

theorem rowTight (upos : ∀ z ∈ P, 0 < u z) {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y)
    {T : Finset (Fin c)} (hT : ∑ j ∈ T, d j = capF P A k u T) :
    ∀ z ∈ P, ∑ j ∈ T, y z j = K * min (k z) ((A z ∩ T).card) := by
  have hsum : ∑ z ∈ P, u z * ∑ j ∈ T, y z j = ∑ z ∈ P, u z * (K * min (k z) ((A z ∩ T).card)) := by
    rw [← weightedT h T, hT, capF, mul_sum]
    apply sum_congr rfl; intro z _; ring
  have hle : ∀ z ∈ P, u z * ∑ j ∈ T, y z j ≤ u z * (K * min (k z) ((A z ∩ T).card)) :=
    fun z hz => Nat.mul_le_mul_left _ (colBound h hz T)
  have := (sum_eq_sum_iff_of_le hle).mp hsum
  intro z hz
  exact Nat.eq_of_mul_eq_mul_left (upos z hz) (this z hz)

theorem cardSum {K : ℕ} (S : Fin K → Finset (Fin c)) (T : Finset (Fin c)) :
    ∑ j ∈ T, (∑ i, if j ∈ S i then 1 else 0) = ∑ i, (S i ∩ T).card := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter, filter_mem_eq_inter, inter_comm]

theorem rowAllowed (upos : ∀ z ∈ P, 0 < u z) {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y)
    {z : ζ} (hz : z ∈ P) :
    ∃ S : Fin K → Finset (Fin c), (∀ i, Allowed P A k u d z (S i)) ∧
      ∀ j, (∑ i, if j ∈ S i then 1 else 0) = y z j := by
  obtain ⟨S, hS, hcnt⟩ := PEqualNP.Outside.L_meta_59385.Base.Gen.rowSplit (A z) (k z) K (y z)
    (h.1 z hz).2 (h.1 z hz).1
  refine ⟨S, fun i => ⟨(hS i).1, (hS i).2, fun T hT => ?_⟩, hcnt⟩
  have key : ∑ i, (S i ∩ T).card = ∑ _i : Fin K, min (k z) ((A z ∩ T).card) := by
    rw [← cardSum S T]
    simp only [hcnt]
    rw [rowTight upos h hT z hz, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hle : ∀ i ∈ (univ : Finset (Fin K)), (S i ∩ T).card ≤ min (k z) ((A z ∩ T).card) := by
    intro i _
    exact le_min ((card_le_card inter_subset_left).trans (hS i).2.le)
      (card_le_card (inter_subset_inter_right (hS i).1))
  exact (sum_eq_sum_iff_of_le hle).mp key i (mem_univ i)

theorem rowInv (upos : ∀ z ∈ P, 0 < u z) {K : ℕ} {y : ζ → Fin c → ℕ} (h : Sol P A k u d K y)
    {z : ζ} (hz : z ∈ P) (R : Finset (Fin c)) (T : Finset (Fin c))
    (hT : ∀ S, Allowed P A k u d z S → (S ∩ T).card = (R ∩ T).card) :
    ∑ j ∈ T, y z j = K * (R ∩ T).card := by
  obtain ⟨S, hS, hcnt⟩ := rowAllowed upos h hz
  simp only [← hcnt]
  rw [cardSum S T]
  simp only [hT _ (hS _)]
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

theorem invAllowed {z : ζ} {R : Finset (Fin c)} (hR : Allowed P A k u d z R) {T : Finset (Fin c)}
    (hT : Free P A k u d z ⊆ T ∨ Disjoint (Free P A k u d z) T) :
    ∀ S, Allowed P A k u d z S → (S ∩ T).card = (R ∩ T).card := by
  intro S hS
  have fixd : ∀ j, j ∉ Free P A k u d z → (j ∈ S ↔ j ∈ R) := by
    intro j hj
    simp only [Free, mem_filter, not_and] at hj
    constructor
    · intro hjS
      by_contra hjR
      exact hj (hS.1 hjS) ⟨S, hS, hjS⟩ ⟨R, hR, hjR⟩
    · intro hjR
      by_contra hjS
      exact hj (hR.1 hjR) ⟨R, hR, hjR⟩ ⟨S, hS, hjS⟩
  rcases hT with h | h
  · have e1 : S \ T = R \ T := by
      ext j
      simp only [mem_sdiff]
      constructor
      · rintro ⟨a, b⟩; exact ⟨(fixd j (fun hf => b (h hf))).mp a, b⟩
      · rintro ⟨a, b⟩; exact ⟨(fixd j (fun hf => b (h hf))).mpr a, b⟩
    have c1 := card_sdiff_add_card_inter S T
    have c2 := card_sdiff_add_card_inter R T
    rw [e1] at c1
    rw [hS.2.1] at c1
    rw [hR.2.1] at c2
    omega
  · congr 1
    ext j
    simp only [mem_inter]
    constructor
    · rintro ⟨a, b⟩; exact ⟨(fixd j (Finset.disjoint_right.mp h b)).mp a, b⟩
    · rintro ⟨a, b⟩; exact ⟨(fixd j (Finset.disjoint_right.mp h b)).mpr a, b⟩

def Passes (P : Finset ζ) (A : ζ → Finset (Fin c)) (k u : ζ → ℕ) (d : Fin c → ℕ) (e : ℕ)
    (R : ζ → Finset (Fin c)) (K : ℕ) : Prop :=
  ∀ h : ℕ, h ≤ e → ∀ T : Finset (Fin c),
    (∀ z ∈ P, u z < 2^h → ∀ S, Allowed P A k u d z S → (S ∩ T).card = (R z ∩ T).card) →
    (K * ∑ j ∈ T, d j) % 2^h = (K * ∑ z ∈ P, u z * (R z ∩ T).card) % 2^h

theorem passes_add {e : ℕ} {R : ζ → Finset (Fin c)} {K K' : ℕ}
    (h : Passes P A k u d e R K) (h' : Passes P A k u d e R K') : Passes P A k u d e R (K + K') := by
  intro hh hle T hT
  have a := h hh hle T hT
  have b := h' hh hle T hT
  rw [add_mul, add_mul]
  exact Nat.ModEq.add a b

theorem passes_sub {e : ℕ} {R : ζ → Finset (Fin c)} {K K' : ℕ} (hKK : K' ≤ K)
    (h : Passes P A k u d e R K) (h' : Passes P A k u d e R K') : Passes P A k u d e R (K - K') := by
  intro hh hle T hT
  have a : Nat.ModEq (2^hh) (K * ∑ j ∈ T, d j) (K * ∑ z ∈ P, u z * (R z ∩ T).card) := h hh hle T hT
  have b : Nat.ModEq (2^hh) (K' * ∑ j ∈ T, d j) (K' * ∑ z ∈ P, u z * (R z ∩ T).card) := h' hh hle T hT
  have e1 : ∀ x : ℕ, (K - K') * x + K' * x = K * x := by
    intro x; rw [← add_mul, Nat.sub_add_cancel hKK]
  rw [← e1, ← e1 (∑ z ∈ P, u z * (R z ∩ T).card)] at a
  exact Nat.ModEq.add_right_cancel b a

theorem passes_pow {e : ℕ} {R : ζ → Finset (Fin c)} : Passes P A k u d e R (2^e) := by
  intro hh hle T _
  have hd : 2^hh ∣ 2^e := pow_dvd_pow 2 hle
  rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _), Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _)]

theorem sum_mod_congr {ι : Type} (s : Finset ι) (n : ℕ) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i % n = g i % n) : (∑ i ∈ s, f i) % n = (∑ i ∈ s, g i) % n := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

theorem passesOfSol (upos : ∀ z ∈ P, 0 < u z) (hu : ∀ z, u z = 2^(k z - 1)) {e : ℕ}
    {R : ζ → Finset (Fin c)} {K : ℕ} {y : ζ → Fin c → ℕ} (hy : Sol P A k u d K y) :
    Passes P A k u d e R K := by
  intro hh _ T hT
  rw [weightedT hy T, mul_sum]
  apply sum_mod_congr
  intro z hz
  by_cases hlt : u z < 2^hh
  · rw [rowInv upos hy hz (R z) T (hT z hz hlt), mul_left_comm]
  · have hle : 2^hh ≤ 2^(k z - 1) := by rw [← hu z]; omega
    have hd : 2^hh ∣ u z := by
      rw [hu z]; exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp hle)
    rw [Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _)]
    rw [mul_left_comm, Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right hd _)]

end
end PEqualNP.Outside.L_meta_59385.Per

namespace PEqualNP.Outside.L_meta_59385.Per
open Finset Classical

noncomputable section

variable {ζ : Type} [Fintype ζ] {c : ℕ}
variable {P : Finset ζ} {A : ζ → Finset (Fin c)} {k u : ζ → ℕ} {d : Fin c → ℕ}

theorem kax {L : ℕ} (Lpos : 0 < L) {y0 : ζ → Fin c → ℕ} (hy0 : Sol P A k u d L y0) {z : ζ}
    (hz : z ∈ P) : k z ≤ (A z).card := by
  have h1 := (hy0.1 z hz).1
  have h2 : ∑ j, y0 z j ≤ L * (A z).card := by
    calc ∑ j, y0 z j ≤ ∑ j, (if j ∈ A z then L else 0) := sum_le_sum (fun j _ => (hy0.1 z hz).2 j)
      _ = L * (A z).card := by rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]
  rw [h1] at h2
  exact Nat.le_of_mul_le_mul_left h2 Lpos

theorem cap_mono {T T' : Finset (Fin c)} (h : T ⊆ T') : capF P A k u T ≤ capF P A k u T' := by
  unfold capF
  apply sum_le_sum
  intro z _
  apply Nat.mul_le_mul_left
  exact min_le_min_left _ (card_le_card (inter_subset_inter_left h))

theorem boolSum (S T : Finset (Fin c)) :
    ∑ j ∈ T, (if j ∈ S then (1:ℤ) else 0) = ((S ∩ T).card : ℤ) := by
  rw [sum_boole, filter_mem_eq_inter, inter_comm]

theorem rich (upos : ∀ z ∈ P, 0 < u z) (fits : ∀ T, ∑ j ∈ T, d j ≤ capF P A k u T)
    (tightU : ∑ j, d j = capF P A k u univ) {L : ℕ} (Lpos : 0 < L) (hdvd : ∀ z ∈ P, u z ∣ L)
    {y0 : ζ → Fin c → ℕ} (hy0 : Sol P A k u d L y0) {z0 : ζ} (hz0 : z0 ∈ P)
    {S : Finset (Fin c)} (hS : Allowed P A k u d z0 S) :
    ∃ K y, 0 < K ∧ L ∣ K ∧ Sol P A k u d K y ∧ (∀ j ∈ S, 1 ≤ y z0 j) ∧
      ∀ j ∉ S, y z0 j + 1 ≤ K := by
  set m := u z0 * k z0 with hm
  set x : Fin c → ℤ := fun j => (m:ℤ) * L * d j + (u z0:ℤ) * y0 z0 j -
    (u z0:ℤ) * L * (if j ∈ S then 1 else 0) with hx
  have sumx : ∀ T, ∑ j ∈ T, x j = (m:ℤ) * L * ((∑ j ∈ T, d j : ℕ) : ℤ) +
      (u z0:ℤ) * ((∑ j ∈ T, y0 z0 j : ℕ) : ℤ) - (u z0:ℤ) * L * ((S ∩ T).card : ℤ) := by
    intro T
    simp only [hx, sum_sub_distrib, sum_add_distrib, ← mul_sum, boolSum]
    push_cast
    ring
  have capE : ∀ T, ∑ z ∈ P, m * L * u z * min (k z) ((A z ∩ T).card) = m * L * capF P A k u T := by
    intro T
    unfold capF
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  have hle : ∀ T, ∑ j ∈ T, x j ≤ (m:ℤ) * L * capF P A k u T := by
    intro T
    have c1 := colBound hy0 hz0 T
    have c2 : ∑ j ∈ T, y0 z0 j ≤ L * k z0 := c1.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
    rw [sumx T]
    by_cases hT : ∑ j ∈ T, d j = capF P A k u T
    · have e1 : min (k z0) ((A z0 ∩ T).card) = (S ∩ T).card := (hS.2.2 T hT).symm
      rw [e1] at c1
      have c3 : ((∑ j ∈ T, y0 z0 j : ℕ) : ℤ) ≤ (L:ℤ) * ((S ∩ T).card : ℤ) := by exact_mod_cast c1
      have c4 := mul_le_mul_of_nonneg_left c3 (show (0:ℤ) ≤ u z0 by positivity)
      rw [hT]
      nlinarith
    · have hlt : ∑ j ∈ T, d j + 1 ≤ capF P A k u T := lt_of_le_of_ne (fits T) hT
      have h3 : (m:ℤ) * L * (((∑ j ∈ T, d j : ℕ) : ℤ) + 1) ≤ (m:ℤ) * L * capF P A k u T :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hlt) (by positivity)
      have h4 : (u z0:ℤ) * ((∑ j ∈ T, y0 z0 j : ℕ) : ℤ) ≤ (m:ℤ) * L := by
        have : u z0 * ∑ j ∈ T, y0 z0 j ≤ m * L := by
          calc u z0 * ∑ j ∈ T, y0 z0 j ≤ u z0 * (L * k z0) := Nat.mul_le_mul_left _ c2
            _ = m * L := by rw [hm]; ring
        exact_mod_cast this
      have h5 : (0:ℤ) ≤ (u z0:ℤ) * L * ((S ∩ T).card : ℤ) := by positivity
      linarith
  have heq : ∑ j, x j = (m:ℤ) * L * capF P A k u univ := by
    rw [sumx univ, ← tightU, (hy0.1 z0 hz0).1, inter_univ, hS.2.1]
    push_cast
    ring
  have hnn : ∀ j, 0 ≤ x j := by
    intro j
    have h1 := add_sum_erase univ x (mem_univ j)
    have h2 := hle (univ.erase j)
    have h3 : (capF P A k u (univ.erase j) : ℤ) ≤ capF P A k u univ := by
      exact_mod_cast cap_mono (erase_subset j univ)
    have h4 : (0:ℤ) ≤ (m:ℤ) * L := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    linarith
  set xN : Fin c → ℕ := fun j => (x j).toNat with hxN
  have hxN' : ∀ j, ((xN j : ℕ) : ℤ) = x j := fun j => Int.toNat_of_nonneg (hnn j)
  have sumN : ∀ T, ((∑ j ∈ T, xN j : ℕ) : ℤ) = ∑ j ∈ T, x j := by
    intro T; push_cast; exact sum_congr rfl (fun j _ => hxN' j)
  have kx := fun z hz => kax Lpos hy0 (z := z) hz
  have fits' : ∀ T : Finset (Fin c), ∑ j ∈ T, xN j ≤
      ∑ z ∈ P, (m * L * u z) * min (k z) ((A z ∩ T).card) := by
    intro T
    rw [capE T]
    have := hle T
    rw [← sumN T] at this
    exact_mod_cast this
  have tight' : ∑ j, xN j = ∑ z ∈ P, (m * L * u z) * k z := by
    have e1 : ∑ z ∈ P, (m * L * u z) * k z = ∑ z ∈ P, m * L * u z * min (k z) ((A z ∩ univ).card) := by
      apply sum_congr rfl
      intro z hz
      rw [inter_univ, min_eq_left (kx z hz)]
    rw [e1, capE univ]
    have := heq
    rw [← sumN univ] at this
    exact_mod_cast this
  obtain ⟨g', hg', hgc⟩ := PEqualNP.Outside.L_meta_59385.Base.Flow.galeFlow P A
    (fun z => m * L * u z) k xN fits' tight'
  set Y : ζ → Fin c → ℕ := fun z j => L / u z * g' z j +
    L * (if z = z0 then (if j ∈ S then L else 0) else y0 z j) with hY
  have gb : ∀ z ∈ P, ∀ j, L / u z * g' z j ≤ (if j ∈ A z then m * L * L else 0) := by
    intro z hz j
    have hdu := Nat.div_mul_cancel (hdvd z hz)
    have b := (hg' z hz).2 j
    split_ifs at b ⊢ with hj
    · calc L / u z * g' z j ≤ L / u z * (m * L * u z) := Nat.mul_le_mul_left _ b
        _ = (L / u z * u z) * (m * L) := by ring
        _ = m * L * L := by rw [hdu]; ring
    · have : g' z j = 0 := by omega
      rw [this, mul_zero]
  have hSol : Sol P A k u d (m * L * L + L * L) Y := by
    refine ⟨fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
    · have hdu := Nat.div_mul_cancel (hdvd z hz)
      simp only [hY, sum_add_distrib, ← mul_sum, (hg' z hz).1]
      have e2 : ∑ j, (if z = z0 then (if j ∈ S then L else 0) else y0 z j) = L * k z := by
        by_cases hzz : z = z0
        · subst hzz
          simp only [eq_self_iff_true, if_true]
          rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, hS.2.1, mul_comm]
        · simp only [if_neg hzz]
          exact (hy0.1 z hz).1
      rw [e2]
      calc L / u z * (m * L * u z * k z) + L * (L * k z) =
          (L / u z * u z) * (m * L * k z) + L * (L * k z) := by ring
        _ = (m * L * L + L * L) * k z := by rw [hdu]; ring
    · have b1 := gb z hz j
      by_cases hj : j ∈ A z
      · rw [if_pos hj] at b1 ⊢
        have b2 : (if z = z0 then (if j ∈ S then L else 0) else y0 z j) ≤ L := by
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
          · exact sol_le hy0 hz j
        have b3 := Nat.mul_le_mul_left L b2
        simp only [hY]
        omega
      · rw [if_neg hj] at b1 ⊢
        have b2 : (if z = z0 then (if j ∈ S then L else 0) else y0 z j) = 0 := by
          split_ifs with hzz hjS
          · subst hzz; exact absurd (hS.1 hjS) hj
          · rfl
          · have := (hy0.1 z hz).2 j
            rw [if_neg hj] at this
            omega
        simp only [hY, b2]
        omega
    · have E0 : ∀ z ∈ P, u z * Y z j = L * g' z j +
          L * (u z * (if z = z0 then (if j ∈ S then L else 0) else y0 z j)) := by
        intro z hz
        have hdu := Nat.div_mul_cancel (hdvd z hz)
        simp only [hY]
        calc u z * (L / u z * g' z j + L * (if z = z0 then (if j ∈ S then L else 0) else y0 z j))
            = (L / u z * u z) * g' z j +
              L * (u z * (if z = z0 then (if j ∈ S then L else 0) else y0 z j)) := by ring
          _ = _ := by rw [hdu]
      rw [sum_congr rfl E0, sum_add_distrib, ← mul_sum, ← mul_sum, hgc j]
      rw [← add_sum_erase P _ hz0, if_pos rfl]
      have E1 : ∑ z ∈ P.erase z0, u z * (if z = z0 then (if j ∈ S then L else 0) else y0 z j) =
          ∑ z ∈ P.erase z0, u z * y0 z j := by
        apply sum_congr rfl
        intro z hz
        rw [if_neg (ne_of_mem_erase hz)]
      rw [E1]
      have E2 := hy0.2 j
      rw [← add_sum_erase P _ hz0] at E2
      zify at E2 ⊢
      rw [hxN' j, hx]
      by_cases hjS : j ∈ S
      · simp only [if_pos hjS]
        push_cast
        linear_combination (L:ℤ) * E2
      · simp only [if_neg hjS]
        push_cast
        linear_combination (L:ℤ) * E2
  refine ⟨m * L * L + L * L, Y, by positivity, ⟨m * L + L, by ring⟩, hSol, ?_, ?_⟩
  · intro j hj
    simp only [hY, eq_self_iff_true, if_true, if_pos hj]
    have : 1 ≤ L * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  · intro j hj
    have b1 := gb z0 hz0 j
    have b2 : L / u z0 * g' z0 j ≤ m * L * L := by split_ifs at b1 <;> omega
    simp only [hY, eq_self_iff_true, if_true, if_neg hj, mul_zero, add_zero]
    have : 1 ≤ L * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

theorem richAll (upos : ∀ z ∈ P, 0 < u z) (fits : ∀ T, ∑ j ∈ T, d j ≤ capF P A k u T)
    (tightU : ∑ j, d j = capF P A k u univ) {L : ℕ} (Lpos : 0 < L) (hdvd : ∀ z ∈ P, u z ∣ L)
    {y0 : ζ → Fin c → ℕ} (hy0 : Sol P A k u d L y0) :
    ∃ K y, 0 < K ∧ L ∣ K ∧ Sol P A k u d K y ∧
      ∀ z ∈ P, ∀ j ∈ Free P A k u d z, 1 ≤ y z j ∧ y z j + 1 ≤ K := by
  have key : ∀ Q : Finset (ζ × Fin c), (∀ p ∈ Q, p.1 ∈ P ∧ p.2 ∈ Free P A k u d p.1) →
      ∃ K y, 0 < K ∧ L ∣ K ∧ Sol P A k u d K y ∧ ∀ p ∈ Q, 1 ≤ y p.1 p.2 ∧ y p.1 p.2 + 1 ≤ K := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => intro _; exact ⟨L, y0, Lpos, dvd_refl L, hy0, by simp⟩
    | insert p Q hp ih =>
      intro hQ
      obtain ⟨K, y, hK, hLK, hy, hprop⟩ := ih (fun q hq => hQ q (mem_insert_of_mem hq))
      obtain ⟨hz, hj⟩ := hQ p (mem_insert_self p Q)
      obtain ⟨⟨S1, hS1, hjS1⟩, ⟨S2, hS2, hjS2⟩⟩ := (mem_filter.mp hj).2
      obtain ⟨K1, y1, hK1, hL1, hy1, p1, _⟩ := rich upos fits tightU Lpos hdvd hy0 hz hS1
      obtain ⟨K2, y2, hK2, hL2, hy2, _, q2⟩ := rich upos fits tightU Lpos hdvd hy0 hz hS2
      refine ⟨K + K1 + K2, fun z j => y z j + y1 z j + y2 z j, by omega,
        dvd_add (dvd_add hLK hL1) hL2, sol_add (sol_add hy hy1) hy2, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · have a1 := p1 _ hjS1
        have a2 := q2 _ hjS2
        have a3 := sol_le hy hz q.2
        have a4 := sol_le hy1 hz q.2
        dsimp only
        constructor <;> omega
      · obtain ⟨b1, b2⟩ := hprop q hq
        have hzq := (hQ q (mem_insert_of_mem hq)).1
        have a4 := sol_le hy1 hzq q.2
        have a5 := sol_le hy2 hzq q.2
        dsimp only
        constructor <;> omega
  obtain ⟨K, y, hK, hLK, hy, hprop⟩ :=
    key ((P ×ˢ univ).filter (fun p => p.2 ∈ Free P A k u d p.1))
      (by intro p hp; simp only [mem_filter, mem_product, mem_univ, and_true] at hp; exact hp)
  exact ⟨K, y, hK, hLK, hy, fun z hz j hj => hprop (z, j) (by simp [hz, hj])⟩

theorem solFixed (upos : ∀ z ∈ P, 0 < u z) {K : ℕ} {y : ζ → Fin c → ℕ} (hy : Sol P A k u d K y)
    {z : ζ} (hz : z ∈ P) {R : Finset (Fin c)} (hR : Allowed P A k u d z R) {j : Fin c}
    (hj : j ∉ Free P A k u d z) : y z j = if j ∈ R then K else 0 := by
  obtain ⟨S, hS, hcnt⟩ := rowAllowed upos hy hz
  rw [← hcnt j]
  simp only [Free, mem_filter, not_and] at hj
  split_ifs with hjR
  · have : ∀ i, j ∈ S i := by
      intro i; by_contra hn; exact hj (hR.1 hjR) ⟨R, hR, hjR⟩ ⟨S i, hS i, hn⟩
    simp [this]
  · have : ∀ i, j ∉ S i := by
      intro i hin; exact hj ((hS i).1 hin) ⟨S i, hS i, hin⟩ ⟨R, hR, hjR⟩
    simp [this]

end
end PEqualNP.Outside.L_meta_59385.Per

namespace PEqualNP.Outside.L_meta_59385.Per
open Finset Classical

noncomputable section

variable {ζ : Type} [Fintype ζ] {c : ℕ}
variable {P : Finset ζ} {A : ζ → Finset (Fin c)} {k u : ζ → ℕ} {d : Fin c → ℕ}

theorem latSol (upos : ∀ z ∈ P, 0 < u z) (hu : ∀ z, u z = 2^(k z - 1)) {L : ℕ}
    (hL : L = 2^(P.sup (fun z => k z - 1))) {y0 : ζ → Fin c → ℕ} (hy0 : Sol P A k u d L y0)
    {R : ζ → Finset (Fin c)} (hR : ∀ z ∈ P, Allowed P A k u d z (R z)) {g : ℕ}
    (hg : Passes P A k u d (P.sup (fun z => k z - 1)) R g) :
    ∃ X : ζ → Fin c → ℤ, (∀ z ∈ P, ∀ j, j ∉ Free P A k u d z → X z j = if j ∈ R z then (g:ℤ) else 0) ∧
      (∀ z ∈ P, ∑ j, X z j = g * k z) ∧ ∀ j, ∑ z ∈ P, (u z : ℤ) * X z j = g * d j := by
  set e := P.sup (fun z => k z - 1) with he
  set v : Fin c → ℤ := fun j => (g:ℤ) * d j - g * ∑ z ∈ P, (u z:ℤ) * (if j ∈ R z then 1 else 0)
    with hv
  have vT : ∀ T, ∑ j ∈ T, v j = ((g * ∑ j ∈ T, d j : ℕ) : ℤ) -
      ((g * ∑ z ∈ P, u z * (R z ∩ T).card : ℕ) : ℤ) := by
    intro T
    simp only [hv, sum_sub_distrib, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, boolSum]
    push_cast
    rfl
  have hlev : ∀ h, h ≤ e → ∀ T, Inv (P.filter (fun z => k z - 1 < h)) (Free P A k u d) T →
      (2:ℤ)^h ∣ ∑ j ∈ T, v j := by
    intro h hh T hT
    have hp := hg h hh T (by
      intro z hz hlt
      apply invAllowed (hR z hz)
      apply hT z (mem_filter.mpr ⟨hz, ?_⟩)
      rw [hu z] at hlt
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt)
    rw [vT]
    have := Nat.ModEq.dvd (Nat.ModEq.symm hp)
    push_cast at this ⊢
    exact this
  have Lpos : 0 < L := by rw [hL]; positivity
  have htop : ∀ T, Inv P (Free P A k u d) T → ∑ j ∈ T, v j = 0 := by
    intro T hT
    have e1 := weightedT hy0 T
    have e2 : ∑ z ∈ P, u z * ∑ j ∈ T, y0 z j = L * ∑ z ∈ P, u z * (R z ∩ T).card := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [rowInv upos hy0 hz (R z) T (invAllowed (hR z hz) (hT z hz))]
      ring
    have e3 : ∑ j ∈ T, d j = ∑ z ∈ P, u z * (R z ∩ T).card :=
      Nat.eq_of_mul_eq_mul_left Lpos (e1.trans e2)
    rw [vT, e3, sub_self]
  obtain ⟨la, l1, l2, l3⟩ := levels P (Free P A k u d) (fun z => k z - 1) e
    (fun z hz => le_sup (f := fun z => k z - 1) hz) v hlev htop
  have hu' : ∀ z, (u z : ℤ) = 2^(k z - 1) := by intro z; rw [hu z]; push_cast; rfl
  refine ⟨fun z j => (if j ∈ R z then (g:ℤ) else 0) + la z j, ?_, ?_, ?_⟩
  · intro z _ j hj
    simp [l1 z j hj]
  · intro z hz
    rw [sum_add_distrib, l2 z, add_zero, sum_ite_mem, univ_inter, sum_const, (hR z hz).2.1]
    simp [mul_comm]
  · intro j
    have h3 := l3 j
    simp only [hv] at h3
    simp only [mul_add, sum_add_distrib, hu']
    simp only [hu'] at h3
    have h4 : ∑ z ∈ P, (2:ℤ)^(k z - 1) * (if j ∈ R z then (g:ℤ) else 0) =
        g * ∑ z ∈ P, (2:ℤ)^(k z - 1) * (if j ∈ R z then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    rw [h4]
    linarith

theorem eventual (upos : ∀ z ∈ P, 0 < u z) {g K1 : ℕ} (gpos : 0 < g) (hgK : g ∣ K1) (K1pos : 0 < K1)
    {Ys : ζ → Fin c → ℕ} (hYs : Sol P A k u d K1 Ys)
    (hrich : ∀ z ∈ P, ∀ j ∈ Free P A k u d z, 1 ≤ Ys z j ∧ Ys z j + 1 ≤ K1)
    {R : ζ → Finset (Fin c)} (hR : ∀ z ∈ P, Allowed P A k u d z (R z)) {X : ζ → Fin c → ℤ}
    (hX1 : ∀ z ∈ P, ∀ j, j ∉ Free P A k u d z → X z j = if j ∈ R z then (g:ℤ) else 0)
    (hX2 : ∀ z ∈ P, ∑ j, X z j = g * k z) (hX3 : ∀ j, ∑ z ∈ P, (u z : ℤ) * X z j = g * d j) :
    ∃ N, ∀ K, N ≤ K → g ∣ K → ∃ y, Sol P A k u d K y := by
  obtain ⟨Pp, hPp⟩ := hgK
  have Pppos : 0 < Pp := by
    rcases Nat.eq_zero_or_pos Pp with h | h
    · rw [h, mul_zero] at hPp; omega
    · exact h
  set B := ∑ z ∈ P, ∑ j, (X z j).natAbs with hBdef
  have hB : ∀ z ∈ P, ∀ j, ((X z j).natAbs : ℤ) ≤ B := by
    intro z hz j
    have h1 : (X z j).natAbs ≤ ∑ j, (X z j).natAbs :=
      single_le_sum (f := fun j => (X z j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h2 : ∑ j, (X z j).natAbs ≤ B :=
      single_le_sum (f := fun z => ∑ j, (X z j).natAbs) (fun _ _ => Nat.zero_le _) hz
    exact_mod_cast h1.trans h2
  refine ⟨K1 * (Pp * B + 1), fun K hK hgK' => ?_⟩
  obtain ⟨s, hs⟩ := hgK'
  set t := s % Pp with ht
  set m := s / Pp with hm
  have hKdec : K = g * t + m * K1 := by
    rw [hs, hPp]
    have := Nat.mod_add_div s Pp
    calc g * s = g * (s % Pp + Pp * (s / Pp)) := by rw [this]
      _ = g * t + m * (g * Pp) := by rw [ht, hm]; ring
  have htlt : t < Pp := Nat.mod_lt _ Pppos
  have hm1 : Pp * B + 1 ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le Pppos]
    have h1 : g * (Pp * (Pp * B + 1)) ≤ g * s := by
      rw [← hs]; calc g * (Pp * (Pp * B + 1)) = K1 * (Pp * B + 1) := by rw [hPp]; ring
        _ ≤ K := hK
    have := Nat.le_of_mul_le_mul_left h1 gpos
    linarith
  have htB : t * B ≤ m := by
    have : t * B ≤ Pp * B := Nat.mul_le_mul_right _ htlt.le
    omega
  set Yi : ζ → Fin c → ℤ := fun z j => (t:ℤ) * X z j + m * Ys z j with hYi
  have bnd : ∀ z ∈ P, ∀ j, 0 ≤ Yi z j ∧ Yi z j ≤ if j ∈ A z then (K:ℤ) else 0 := by
    intro z hz j
    by_cases hf : j ∈ Free P A k u d z
    · have hjA : j ∈ A z := (mem_filter.mp hf).1
      obtain ⟨r1, r2⟩ := hrich z hz j hf
      have xb := hB z hz j
      have xa : |X z j| ≤ B := by rw [← Int.natCast_natAbs]; exact xb
      obtain ⟨xl, xu⟩ := abs_le.mp xa
      have htB' : (t:ℤ) * B ≤ m := by exact_mod_cast htB
      have r1' : (1:ℤ) ≤ Ys z j := by exact_mod_cast r1
      have r2' : (Ys z j : ℤ) + 1 ≤ K1 := by exact_mod_cast r2
      have t0 : (0:ℤ) ≤ t := by positivity
      have m0 : (0:ℤ) ≤ m := by positivity
      have g0 : (0:ℤ) ≤ g := by positivity
      have hK' : (K:ℤ) = g * t + m * K1 := by exact_mod_cast hKdec
      rw [if_pos hjA, hK']
      simp only [hYi]
      constructor
      · nlinarith
      · nlinarith
    · have h1 := hX1 z hz j hf
      have h2 := solFixed upos hYs hz (hR z hz) hf
      simp only [hYi, h1, h2]
      by_cases hjR : j ∈ R z
      · have hjA : j ∈ A z := (hR z hz).1 hjR
        simp only [if_pos hjR, if_pos hjA]
        have hK' : (K:ℤ) = g * t + m * K1 := by exact_mod_cast hKdec
        rw [hK']
        constructor
        · positivity
        · push_cast; nlinarith
      · simp only [if_neg hjR]
        constructor
        · simp
        · split_ifs <;> simp
  refine ⟨fun z j => (Yi z j).toNat, fun z hz => ⟨?_, fun j => ?_⟩, fun j => ?_⟩
  · have e1 : (((∑ j, (Yi z j).toNat : ℕ)) : ℤ) = ((K * k z : ℕ) : ℤ) := by
      push_cast
      rw [sum_congr rfl (fun j _ => Int.toNat_of_nonneg (bnd z hz j).1)]
      simp only [hYi, sum_add_distrib, ← mul_sum, hX2 z hz]
      have := (hYs.1 z hz).1
      have e2 : ((∑ j, Ys z j : ℕ) : ℤ) = ((K1 * k z : ℕ) : ℤ) := by rw [this]
      push_cast at e2
      rw [e2]
      have hK' : (K:ℤ) = g * t + m * K1 := by exact_mod_cast hKdec
      rw [hK']
      ring
    exact_mod_cast e1
  · have := (bnd z hz j).2
    dsimp only
    split_ifs at this ⊢
    · exact Int.toNat_le.mpr this
    · exact le_of_eq (Int.toNat_eq_zero.mpr this)
  · have e1 : ((∑ z ∈ P, u z * (Yi z j).toNat : ℕ) : ℤ) = ((K * d j : ℕ) : ℤ) := by
      push_cast
      rw [sum_congr rfl (fun z hz => by rw [Int.toNat_of_nonneg (bnd z hz j).1])]
      simp only [hYi, mul_add, sum_add_distrib]
      have e2 : ∑ z ∈ P, (u z : ℤ) * ((t:ℤ) * X z j) = t * (g * d j) := by
        rw [← hX3 j, mul_sum]; apply sum_congr rfl; intro z _; ring
      have e3 : ∑ z ∈ P, (u z : ℤ) * ((m:ℤ) * Ys z j) = m * (K1 * d j) := by
        have := hYs.2 j
        have e4 : ((∑ z ∈ P, u z * Ys z j : ℕ) : ℤ) = ((K1 * d j : ℕ) : ℤ) := by rw [this]
        push_cast at e4
        rw [← e4, mul_sum]; apply sum_congr rfl; intro z _; ring
      rw [e2, e3]
      have hK' : (K:ℤ) = g * t + m * K1 := by exact_mod_cast hKdec
      rw [hK']
      ring
    exact_mod_cast e1

theorem mainAbs (upos : ∀ z ∈ P, 0 < u z) (hu : ∀ z, u z = 2^(k z - 1))
    (fits : ∀ T, ∑ j ∈ T, d j ≤ capF P A k u T) (tightU : ∑ j, d j = capF P A k u univ)
    {y0 : ζ → Fin c → ℕ} (hy0 : Sol P A k u d (2^(P.sup (fun z => k z - 1))) y0) :
    (∃ R : ζ → Finset (Fin c), ∀ z ∈ P, Allowed P A k u d z (R z)) ∧
    ∀ R : ζ → Finset (Fin c), (∀ z ∈ P, Allowed P A k u d z (R z)) →
      ∃ g : ℕ, 0 < g ∧ g ∣ 2^(P.sup (fun z => k z - 1)) ∧
        (∀ K, Passes P A k u d (P.sup (fun z => k z - 1)) R K ↔ g ∣ K) ∧
        ∃ N : ℕ, ∀ K : ℕ, N ≤ K → 0 < K → ((∃ y, Sol P A k u d K y) ↔ g ∣ K) := by
  set e := P.sup (fun z => k z - 1) with he
  have Lpos : 0 < 2^e := by positivity
  have hdvd : ∀ z ∈ P, u z ∣ 2^e := fun z hz => by
    rw [hu z]; exact pow_dvd_pow 2 (le_sup (f := fun z => k z - 1) hz)
  constructor
  · have : ∀ z ∈ P, ∃ S, Allowed P A k u d z S := fun z hz => by
      obtain ⟨S, hS, _⟩ := rowAllowed upos hy0 hz
      exact ⟨S ⟨0, Lpos⟩, hS _⟩
    choose! R hR using this
    exact ⟨R, hR⟩
  · intro R hR
    obtain ⟨g, gpos, gL, hgQ⟩ := period (Passes P A k u d e R) (fun a b => passes_add)
      (fun a b hab => passes_sub hab) (2^e) Lpos passes_pow
    refine ⟨g, gpos, gL, hgQ, ?_⟩
    obtain ⟨X, hX1, hX2, hX3⟩ := latSol upos hu rfl hy0 hR ((hgQ g).mpr (dvd_refl g))
    obtain ⟨K1, Ys, K1pos, hLK1, hYs, hrich⟩ := richAll upos fits tightU Lpos hdvd hy0
    obtain ⟨N, hN⟩ := eventual upos gpos (gL.trans hLK1) K1pos hYs hrich hR hX1 hX2 hX3
    exact ⟨N, fun K hK _ => ⟨fun ⟨y, hy⟩ => (hgQ K).mp (passesOfSol upos hu hy),
      fun hgK => hN K hK hgK⟩⟩

end
end PEqualNP.Outside.L_meta_59385.Per

open Finset PEqualNP.Outside.L_meta_59385.Per

theorem PEqualNP.Outside.L_meta_59385 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
    let volume := fun z : W => 2^(axes z).card
    let r := fun z : W => min (M z % volume z) (volume z - M z % volume z)
    let base := fun j : Fin c => (occ.filter (fun z => j ∈ axes z)).sum (fun z => (M z-r z)/2)
    let active := occ.filter (fun z => 0 < r z)
    ∀ k : W → Nat, (∀ z ∈ active, 0 < k z ∧ r z = 2^(k z)) →
      let u := fun z : W => 2^(k z-1)
      let e := active.sup (fun z => k z-1)
      let L := 2^e
      let cap := fun T : Finset (Fin c) =>
        active.sum (fun z => u z * min (k z) ((axes z ∩ T).card))
      ∀ (D : Nat) (q : Fin c → Nat),
        let d := fun j : Fin c => max D (q j) - base j
        let columns := ∀ f g, comparable f g → D ≤ dist M f g
        let fits := ∀ T : Finset (Fin c), T.sum d ≤ cap T
        let stack := fun K : Nat =>
          ∃ B : Fin K → W → Nat, (∀ i, canonMass (B i) = M) ∧
            (∀ j, ∀ x ∈ low j,
              (∀ i, B i x ≤ B i (x ∪ comp j)) ∨ (∀ i, B i (x ∪ comp j) ≤ B i x)) ∧
            let w := fun x => ∑ i, B i x
            valid (K*D) w ∧ ∀ j, K*q j ≤ overlap w j
        (∑ j, d j) = cap Finset.univ →
        columns → fits →
        let tight := fun T : Finset (Fin c) => T.sum d = cap T
        let allowed := fun (z : W) (S : Finset (Fin c)) =>
          S ⊆ axes z ∧ S.card = k z ∧ ∀ T, tight T →
            (S ∩ T).card = min (k z) ((axes z ∩ T).card)
        let validRef := fun R : W → Finset (Fin c) => ∀ z ∈ active, allowed z (R z)
        (∃ R, validRef R) ∧ ∀ R, validRef R →
          let ref := fun T : Finset (Fin c) => active.sum (fun z => u z * ((R z ∩ T).card))
          let passes := fun K : Nat => ∀ h : Nat, h ≤ e → ∀ T : Finset (Fin c),
            (∀ z ∈ active, u z < 2^h → ∀ S, allowed z S →
              (S ∩ T).card = (R z ∩ T).card) →
            (K * T.sum d) % 2^h = (K * ref T) % 2^h
          ∃ g : Nat, 0 < g ∧ g ∣ L ∧ (∀ K : Nat, passes K ↔ g ∣ K) ∧
            (∃ N : Nat, ∀ K : Nat, N ≤ K → 0 < K → (stack K ↔ g ∣ K)) := by
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap Ax M hM occ volume r base active k hk u e L cap D q d columns fits stack htight hcol hfits tight allowed validRef
  have B := PEqualNP.Outside.L_meta_59385.Base n c E color sorted onto conn M hM k hk D q htight
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  have Hcap : ∀ T, cap T = capF active Ax k u T := by
    intro T
    simp only [cap, capF]
    congr!
  have HI : ∀ K y, Sol active Ax k u d K y ↔
      ((∀ z ∈ active, (∑ j, y z j) = K*k z ∧ ∀ j, y z j ≤ (if j ∈ Ax z then K else 0)) ∧
        ∀ j, active.sum (fun z => u z*y z j) = K*d j) := by
    intro K y
    simp only [Sol]
    congr!
  have HA : ∀ z S, Allowed active Ax k u d z S ↔ allowed z S := by
    intro z S
    simp only [Allowed, allowed, tight, Hcap]
    congr!
  have HP : ∀ R K, Passes active Ax k u d (active.sup (fun z => k z - 1)) R K ↔
      (∀ h : Nat, h ≤ e → ∀ T : Finset (Fin c),
            (∀ z ∈ active, u z < 2^h → ∀ S, allowed z S →
              (S ∩ T).card = (R z ∩ T).card) →
            (K * T.sum d) % 2^h = (K * active.sum (fun z => u z * ((R z ∩ T).card))) % 2^h) := by
    intro R K
    simp only [Passes, HA]
    congr!
  have Lpos : 0 < L := by positivity
  have hstackL : stack L := B.2.2.mp ⟨hcol, hfits⟩
  obtain ⟨y0, hy0⟩ := ((B.1 L Lpos).mp hstackL).2
  have upos : ∀ z ∈ active, 0 < u z := fun z _ => by positivity
  have M0 := mainAbs (P := active) (A := Ax) (k := k) (u := u) (d := d) upos (fun z => rfl)
    (fun T => by rw [← Hcap]; exact hfits T) (by rw [← Hcap]; exact htight) (y0 := y0) ((HI _ y0).mpr hy0)
  refine ⟨?_, ?_⟩
  · obtain ⟨R, hR⟩ := M0.1
    exact ⟨R, fun z hz => (HA z (R z)).mp (hR z hz)⟩
  intro R hR
  obtain ⟨g, gpos, gL, hpass, N, hN⟩ := M0.2 R (fun z hz => (HA z (R z)).mpr (hR z hz))
  refine ⟨g, gpos, gL, fun K => (HP R K).symm.trans (hpass K), N, fun K hK Kpos => ?_⟩
  refine ((B.1 K Kpos).trans ⟨fun h => h.2, fun h => ⟨hcol, h⟩⟩).trans (Iff.trans ?_ (hN K hK Kpos))
  exact ⟨fun ⟨y, hy⟩ => ⟨y, (HI K y).mpr hy⟩, fun ⟨y, hy⟩ => ⟨y, (HI K y).mp hy⟩⟩
