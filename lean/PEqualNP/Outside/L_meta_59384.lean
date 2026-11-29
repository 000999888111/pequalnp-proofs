import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59384.Sample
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
end PEqualNP.Outside.L_meta_59384.Sample

namespace PEqualNP.Outside.L_meta_59384.Sample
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
end PEqualNP.Outside.L_meta_59384.Sample

namespace PEqualNP.Outside.L_meta_59384.Sample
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
end PEqualNP.Outside.L_meta_59384.Sample

namespace PEqualNP.Outside.L_meta_59384.Cube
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

end PEqualNP.Outside.L_meta_59384.Cube

namespace PEqualNP.Outside.L_meta_59384.Cube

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

end PEqualNP.Outside.L_meta_59384.Cube

namespace PEqualNP.Outside.L_meta_59384.Cube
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
end PEqualNP.Outside.L_meta_59384.Cube

namespace PEqualNP.Outside.L_meta_59384.Cube
open Finset PEqualNP.Outside.L_meta_59384.Sample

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
end PEqualNP.Outside.L_meta_59384.Cube

namespace PEqualNP.Outside.L_meta_59384.Greedy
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube Classical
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Cube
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube Classical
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube Classical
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube Classical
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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Greedy
open Finset PEqualNP.Outside.L_meta_59384.Cube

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
end PEqualNP.Outside.L_meta_59384.Greedy

namespace PEqualNP.Outside.L_meta_59384.Tight
open Finset PEqualNP.Outside.L_meta_59384.Cube PEqualNP.Outside.L_meta_59384.Greedy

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

end PEqualNP.Outside.L_meta_59384.Tight

namespace PEqualNP.Outside.L_meta_59384.Tight
open Finset PEqualNP.Outside.L_meta_59384.Cube PEqualNP.Outside.L_meta_59384.Greedy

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

end PEqualNP.Outside.L_meta_59384.Tight

namespace PEqualNP.Outside.L_meta_59384.Gen
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube PEqualNP.Outside.L_meta_59384.Greedy Classical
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
end PEqualNP.Outside.L_meta_59384.Gen

namespace PEqualNP.Outside.L_meta_59384.Flow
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
end PEqualNP.Outside.L_meta_59384.Flow

namespace PEqualNP.Outside.L_meta_59384.Stk
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube
open PEqualNP.Outside.L_meta_59384.Greedy PEqualNP.Outside.L_meta_59384.Tight
open PEqualNP.Outside.L_meta_59384.Gen Classical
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
end PEqualNP.Outside.L_meta_59384.Stk

namespace PEqualNP.Outside.L_meta_59384.Stk
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube
open PEqualNP.Outside.L_meta_59384.Greedy PEqualNP.Outside.L_meta_59384.Tight
open PEqualNP.Outside.L_meta_59384.Gen Classical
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
end PEqualNP.Outside.L_meta_59384.Stk

namespace PEqualNP.Outside.L_meta_59384.Stk
open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube
open PEqualNP.Outside.L_meta_59384.Greedy PEqualNP.Outside.L_meta_59384.Tight
open PEqualNP.Outside.L_meta_59384.Gen Classical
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
end PEqualNP.Outside.L_meta_59384.Stk

open Finset PEqualNP.Outside.L_meta_59384.Sample PEqualNP.Outside.L_meta_59384.Cube PEqualNP.Outside.L_meta_59384.Greedy PEqualNP.Outside.L_meta_59384.Stk

theorem PEqualNP.Outside.L_meta_59384 : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,PEqualNP.Outside.L_meta_59384.Sample.val]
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
  have Hocc : occ0 = PEqualNP.Outside.L_meta_59384.Stk.occ M := by ext z; simp [occ0, PEqualNP.Outside.L_meta_59384.Stk.occ]
  have Hact : active = act color M := by ext z; simp [active, act, Hocc, Hres]
  have Hbase : base0 = PEqualNP.Outside.L_meta_59384.Stk.base color M := by
    funext j
    simp only [base0, PEqualNP.Outside.L_meta_59384.Stk.base, Hocc, Hres, hax]
    congr!
  have Hcap : cap0 = PEqualNP.Outside.L_meta_59384.Stk.cap color M k := by
    funext T
    simp only [cap0, PEqualNP.Outside.L_meta_59384.Stk.cap, Hact, hax, u]
    congr!
  have Hdd : d = dd color M D q := by
    funext j
    simp only [d, dd, Hbase]
  have HK : ∀ z ∈ act color M, 0 < k z ∧ res color M z = 2^(k z) := by
    rw [← Hact, ← Hres]; exact hk
  have Hcol : columns ↔ Seps color raw need M D := by
    simp only [columns, Seps, hcom, hd]
    exact Iff.rfl
  have Hfits : fits ↔ ∀ T, T.sum (dd color M D q) ≤ PEqualNP.Outside.L_meta_59384.Stk.cap color M k T := by
    simp only [fits, Hdd, Hcap]
  have Hstack : ∀ K, stack K ↔ Stack color M valid q D K := by
    intro K
    simp only [stack, Stack, hm, hlow, hcomp, hov]
    congr!
  have Hinc : ∀ K, incidence K ↔ Inc color M k D q K := by
    intro K
    simp only [incidence, Inc, Hact, hax, Hdd, u]
    congr!
  have Htight : ∑ j, dd color M D q j = PEqualNP.Outside.L_meta_59384.Stk.cap color M k univ := by
    rw [← Hdd, ← Hcap]; exact tight
  have HL : L = 2^((act color M).sup (fun z => k z - 1)) := by
    simp only [L, e, Hact]
    congr!
  have A := assemble color onto raw need hr M supp valid crit k HK q D Htight
  simp only [Hstack, Hinc, Hcol, Hfits, HL]
  exact A
