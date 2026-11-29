import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_58928.Graph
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
end PEqualNP.Outside.L_meta_58928.Graph

namespace PEqualNP.Outside.L_meta_58928.Graph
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
end PEqualNP.Outside.L_meta_58928.Graph

namespace PEqualNP.Outside.L_meta_58928.Graph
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
end PEqualNP.Outside.L_meta_58928.Graph

namespace PEqualNP.Outside.L_meta_58928
open Finset

def profile : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, m => profile d (m/2) + profile d ((m+1)/2) + m % 2

@[simp] lemma prof_even (d m : ℕ) : profile (d+1) (2*m) = 2*profile d m := by
  have e : (2*m+1)/2=m := by omega
  rw [profile,show (2*m)/2=m by omega,e,show (2*m) % 2=0 by omega]
  omega

@[simp] lemma prof_odd (d m : ℕ) : profile (d+1) (2*m+1) = profile d m + profile d (m+1)+1 := by
  have e : (2*m+1)/2=m := by omega
  have f : (2*m+1+1)/2=m+1 := by omega
  have g : (2*m+1) % 2 = 1 := by omega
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

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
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
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928

@[simp] lemma profile_zero (d : ℕ) : profile d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [profile,ih]

lemma profile_period (d m : ℕ) : profile d (m+2^d) = profile d m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ]
    have a : (m+2^d*2)/2=m/2+2^d := by omega
    have b : (m+2^d*2+1)/2=(m+1)/2+2^d := by omega
    have r : (m+2^d*2) % 2 = m % 2 := by omega
    simp only [profile,a,b,r,ih]

lemma profile_mul_period (d m q : ℕ) : profile d (m+q*2^d) = profile d m := by
  induction q with
  | zero => simp
  | succ q ih => simpa [Nat.succ_mul,←Nat.add_assoc,profile_period] using ih

lemma profile_residue (d m : ℕ) : profile d m = profile d (m % 2^d) := by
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

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
def near (d r m : ℕ) := m ≡ r [MOD 2^d] ∨ (m+r) ≡ 0 [MOD 2^d]

lemma near_weaken {a d r m : ℕ} (h : near a r m) (le : d ≤ a) : near d r m :=
  h.imp (Nat.ModEq.of_dvd (pow_dvd_pow _ le)) (Nat.ModEq.of_dvd (pow_dvd_pow _ le))

lemma profile_congr {d a b : ℕ} (e : a ≡ b [MOD 2^d]) :
    profile d a = profile d b := (profile_residue d a).trans ((congrArg (profile d) e).trans (profile_residue d b).symm)

lemma near_fold {d m r : ℕ} (le : r ≤ 2^d) (h : near d r m) : profile d m = profile d r := by
  rcases h with h|h
  · exact profile_congr h
  · have eq : 2^d-r+r=2^d := by omega
    have hm : m ≡ 2^d-r [MOD 2^d] := by
      apply Nat.ModEq.add_right_cancel' r
      rw [eq]
      exact h.trans (by simp [Nat.ModEq])
    exact (profile_congr hm).trans (profile_reflect d r le)

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset PEqualNP.Outside.L_meta_58928.Graph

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

def glue (a : Fin n → Fin c) (wz : Row n → Weight (Fin c)) (x : Row n) : ℕ :=
  wz (normal a x) (full a x)

theorem fiberWeight_glue {a : Fin n → Fin c} (onto : Function.Surjective a)
    (wz : Row n → Weight (Fin c))
    (supported : ∀ z S, ¬ (normal a z = z ∧ S ⊆ axes a z) → wz z S = 0) (z : Row n) :
    fiberWeight a (glue a wz) z = wz z := by
  funext S
  by_cases h : normal a z = z ∧ S ⊆ axes a z
  · obtain ⟨hn,hf⟩ := restore_faces onto h.1 h.2
    simp [fiberWeight, h, glue, hn, hf]
  · simp [fiberWeight, h, supported z S h]

end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset Classical
noncomputable section
variable {J Z : Type} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]
abbrev SlotLeft (J Z : Type) (d : J → ℕ) := (Σ j : J, Fin (d j)) ⊕ (Σ _ : Z, J)
abbrev SlotRight (J : Type) {Z : Type} (b : Z → ℕ) := Σ z, J ⊕ Fin (b z)
def slotAdjacent (e : J → Z → Prop) (b : Z → ℕ) (d : J → ℕ) : SlotLeft J Z d → SlotRight J b → Prop
  |  .inl ⟨j,_⟩,⟨z,.inl k⟩ => j=k ∧ e j z
  | .inl _,⟨_,.inr _⟩ => False
  | .inr ⟨z,j⟩,⟨y,.inl k⟩ => z=y ∧ j=k
  | .inr ⟨z,_⟩,⟨y,.inr _⟩ => z=y

theorem matchVariableSlots (e : J → Z → Prop) (b : Z → ℕ) (d : J → ℕ)
    (hall : ∀ T : Finset J, T.sum d ≤ ∑ z, min (b z) (T.filter (e · z)).card) :
    ∃ f : SlotLeft J Z d → SlotRight J b, Function.Injective f ∧ ∀ x, slotAdjacent e b d x (f x) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (slotAdjacent e b d)).mp
  intro B
  let T := B.toLeft.image Sigma.fst
  let P (z : Z) := univ.filter fun j : J => Sum.inr (Sigma.mk z j) ∈ B
  let A (z : Z) := T.filter (e · z)
  let slots (z : Z) : Finset (Fin (b z)) := if (P z).Nonempty then univ else ∅
  let Q (z : Z) := ((P z) ∪ (A z)).disjSum (slots z)
  have dummy : B.toRight = univ.sigma P := by ext ⟨z,j⟩; simp [P]
  have demand : B.toLeft.card ≤ T.sum d := by
    have sub : B.toLeft ⊆ T.sigma (fun j => (univ : Finset (Fin (d j)))) := by
      intro p hp
      exact mem_sigma.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    simpa [Finset.card_sigma] using card_le_card sub
  have localBound (z : Z) : min (b z) (A z).card + (P z).card ≤ (Q z).card := by
    by_cases hp : (P z).Nonempty
    · have le := Finset.card_le_card (Finset.subset_union_left (s₂:=A z) (s₁:=P z))
      simp [Q,slots,hp]
      omega
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hp
      simp [Q,slots,empty]
  have cut : T.sum d ≤ ∑ z, min (b z) (A z).card := hall T
  have bound := Finset.sum_le_sum (s:=univ) (fun z _ => localBound z)
  rw [Finset.sum_add_distrib] at bound
  have size : B.card ≤ (univ.sigma Q).card := by
    have eq := @Finset.card_toLeft_add_card_toRight _ _ B
    rw [dummy,card_sigma] at eq
    rw [card_sigma]
    omega
  apply size.trans
  apply card_le_card
  rintro ⟨z,j|k⟩ h
  · have hh : j ∈ P z ∨ j ∈ A z := by simpa [Q] using h
    obtain p|a := hh
    · exact mem_filter.mpr ⟨mem_univ _,Sum.inr ⟨z,j⟩, (mem_filter.mp p).2,by simp [slotAdjacent]⟩
    · obtain ⟨jt,jh⟩ := mem_filter.mp a
      obtain ⟨⟨l,k⟩,hm,rfl⟩ := mem_image.mp jt
      exact mem_filter.mpr ⟨mem_univ _,Sum.inl ⟨l,k⟩,by simpa using hm,by simpa [slotAdjacent] using jh⟩
  · have hh : k ∈ slots z := by simpa [Q] using h
    have p : (P z).Nonempty := by by_contra bad; simp [slots,bad] at hh
    obtain ⟨j,hj⟩ := p
    exact mem_filter.mpr ⟨mem_univ _,Sum.inr ⟨z,j⟩,(mem_filter.mp hj).2,rfl⟩
end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset Classical
noncomputable section
variable {J Z : Type} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]

theorem allocateVariable (e : J → Z → Prop) (b : Z → ℕ) (d : J → ℕ)
    (hall : ∀ T : Finset J, T.sum d ≤ ∑ z, min (b z) (T.filter (e · z)).card) :
    ∃ U : Z → Finset J, (∀ z, (U z).card ≤ b z) ∧
      (∀ z j, j∈U z → e j z) ∧ ∀ j, d j ≤ (univ.filter (fun z => j∈U z)).card := by
  classical
  obtain ⟨f,inj,ok⟩ := matchVariableSlots e b d hall
  let dest (j : J) (t : Fin (d j)) := (f (.inl ⟨j,t⟩)).1
  have demand (j : J) (t : Fin (d j)) : f (.inl ⟨j,t⟩) = ⟨dest j t,.inl j⟩ ∧ e j (dest j t) := by
    have h := ok (.inl ⟨j,t⟩)
    unfold dest
    cases he : f (.inl ⟨j,t⟩) with
    | mk z v =>
      rw [he] at h
      cases v with
      | inl k => obtain ⟨rfl,yes⟩ := h; exact ⟨rfl,yes⟩
      | inr k => exact False.elim h
  let U (z : Z) := univ.filter fun j : J => ∃ t, dest j t=z
  have slot (z : Z) (j : ↥(U z)) : ∃ k : Fin (b z), f (.inr ⟨z,j.val⟩) = ⟨z,.inr k⟩ := by
    obtain ⟨t,eq⟩ := (mem_filter.mp j.property).2
    have ds := (demand j.val t).1
    rw [eq] at ds
    have h := ok (.inr ⟨z,j.val⟩)
    cases he : f (.inr ⟨z,j.val⟩) with
    | mk y v =>
      rw [he] at h
      cases v with
      | inl k =>
        obtain ⟨rfl,hr⟩ := h
        subst k
        have clash := inj (ds.trans he.symm)
        contradiction
      | inr k =>
        change z=y at h
        subst y
        exact ⟨k,rfl⟩
  refine ⟨U,?_,?_,?_⟩
  · intro z
    choose g eq using slot z
    have hi : Function.Injective g := by
      intro a a' hh
      have same : f (.inr ⟨z,a.val⟩) = f (.inr ⟨z,a'.val⟩) := by rw [eq a,eq a',hh]
      have pairs := Sum.inr.inj (inj same)
      exact Subtype.ext (congrArg (fun p : (Σ _ : Z, J) => p.2) pairs)
    simpa using Fintype.card_le_of_injective g hi
  · intro z j hj
    obtain ⟨t,rfl⟩ := (mem_filter.mp hj).2
    exact (demand j t).2
  · intro j
    have hi : Function.Injective (dest j) := by
      intro s t st
      have e' : f (.inl ⟨j,s⟩) = f (.inl ⟨j,t⟩) := by rw [(demand j s).1,(demand j t).1,st]
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (inj e'))).2
    have sub : univ.image (dest j) ⊆ univ.filter (fun z => j∈U z) := by
      intro z hz
      obtain ⟨t,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,t,rfl⟩⟩
    simpa [Finset.card_image_of_injective _ hi] using card_le_card sub
end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset

private theorem bothTrue {a b : Bool} : (a=true ∧ b=true) → (a && b)=true := by simp

def allocations : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | c::cs => (List.range (c+1)).flatMap fun v =>
    (allocations cs).map fun p => (v::p.1,(c-v)::p.2)

theorem allocations_complete {I : Type*} (ix : List I) (C H : I→ℕ)
    (hb : ∀ i∈ix, H i≤C i) :
    (ix.map H,ix.map (fun i => C i-H i)) ∈ allocations (ix.map C) := by
  induction ix with
  | nil => simp [allocations]
  | cons i is ih =>
    apply List.mem_flatMap.mpr
    refine ⟨H i,List.mem_range.mpr (by have := hb i (by simp); omega),?_⟩
    exact List.mem_map.mpr ⟨_,ih (fun j hj => hb j (by simp [hj])),rfl⟩

def possible : ℕ → List ℕ → ℕ → Bool
  | 0,_,_ => true
  | _+1,[],_ => true
  | d+1,c::cs,m =>
    (c::cs).all (fun cap => decide (m % 2≤cap)) &&
    (List.range (c+1)).any fun p =>
      (List.range (2^d)).any fun v =>
        decide ((2*v+p) % (2^(d+1))=m) &&
        (allocations cs).any fun ab =>
          possible d ab.1 ((v+p) % 2^d) && possible d ab.2 v

variable {I : Type} [Fintype I] [DecidableEq I]

theorem parity_le_var (w : Weight I) (i : I) : total w % 2≤variation w i := by
  have := half_total w i
  have := half_difference w i
  omega

theorem possible_sound (w : Weight I) (ix : List I) (C : I→ℕ)
    (uniq : ix.Nodup) (bound : ∀ i∈ix, variation w i≤C i) :
    possible ix.length (ix.map C) (total w % 2^ix.length)=true := by
  induction ix generalizing w C with
  | nil => rfl
  | cons i is ih =>
    let v := total (half w i false)
    let p := variation w i
    let N := 2^is.length
    have pos : 0<N := Nat.two_pow_pos _
    have big : 2^(i::is).length=2*N := by simp [N,pow_succ,Nat.mul_comm]
    have low := half_total w i
    have high := half_difference w i
    have eq : total w=2*v+p := by dsimp [v,p]; omega
    unfold possible
    apply bothTrue
    constructor
    · apply List.all_eq_true.mpr
      intro c hc
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show c∈(i::is).map C from hc)
      rw [big,Nat.mod_mod_of_dvd _ (dvd_mul_right 2 N)]
      exact decide_eq_true ((parity_le_var w j).trans (bound j hj))
    · apply List.any_eq_true.mpr
      refine ⟨p,List.mem_range.mpr (Nat.lt_succ_of_le (bound i (by simp))),?_⟩
      apply List.any_eq_true.mpr
      refine ⟨v % N,List.mem_range.mpr (Nat.mod_lt _ pos),bothTrue ⟨?_,?_⟩⟩
      · apply decide_eq_true
        change (2*(v % N)+p) % (2^(i::is).length)=_
        rw [eq,big]
        have same : 2*(v % N) ≡ 2*v [MOD 2*N] := (Nat.mod_modEq v N).mul_left' 2
        exact same.add_right p
      · let H := fun j => variation (half w i true) j
        have hb (j) (hj : j∈is) :
            H j+variation (half w i false) j ≤ C j :=
          (half_other w (by intro e; subst j; exact (List.nodup_cons.mp uniq).1 hj)).trans
            (bound j (by simp [hj]))
        apply List.any_eq_true.mpr
        refine ⟨_,allocations_complete is C H (fun j hj => by have := hb j hj; omega),
          bothTrue ⟨?_,?_⟩⟩
        · have e : (v % N+p) % N=total (half w i true) % N := by
            rw [Nat.mod_add_mod,high]
          rw [e]
          exact ih _ _ (List.nodup_cons.mp uniq).2 (fun j _ => le_rfl)
        · exact ih _ _ (List.nodup_cons.mp uniq).2 (fun j hj => by have := hb j hj; omega)
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset

def residual (d m : ℕ) := min (m % 2^d) (2^d-m % 2^d)

theorem folded_le_profile (d m : ℕ) : residual d m≤profile d m := by
  cases d with
  | zero => simp [residual,profile,Nat.mod_one]
  | succ d =>
    let N := 2^d
    have p : 0<N := Nat.two_pow_pos _
    let u := m % (2*N)
    have uLt : u < 2*N := Nat.mod_lt _ (by omega)
    rw [profile_residue]
    simp only [residual,pow_succ']
    change min u (2*N-u) ≤ profile (d+1) u
    by_cases h : u≤N
    · rw [min_eq_left (by omega),profile_step d u h]; omega
    · rw [min_eq_right (by omega),←profile_reflect (d+1) u (by rw [pow_succ']; exact uLt.le)]
      simp only [pow_succ']
      change 2*N-u≤profile (d+1) (2*N-u)
      rw [profile_step d _ (by change 2*N-u≤N;omega)]; omega

theorem gap_dim {d : ℕ} (h : 5≤d) : 3*(d+1)+3 < 2^d := by
  induction d,h using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ]; omega

theorem folded_descend {d m : ℕ} (hd : 5≤d) (last : residual d m≤3)
    (cap : residual (d+1) m≤3*(d+1)) : residual (d+1) m ≤ 3 := by
  let N := 2^d
  have pos : 0<N := Nat.two_pow_pos _
  let v := m % (2*N)
  have vlt : v<2*N := Nat.mod_lt _ (by omega)
  have red : v % N = m % N := Nat.mod_mod_of_dvd _ (dvd_mul_left N 2)
  have big : 3*(d+1)+3<N := gap_dim hd
  simp only [residual,pow_succ'] at cap ⊢
  change min v (2*N-v)≤3*(d+1) at cap
  change min v (2*N-v)≤3
  change min (m % N) (N-m % N)≤3 at last
  rw [←red] at last
  by_cases hv : v<N
  · rw [Nat.mod_eq_of_lt hv] at last
    omega
  · have eq : v % N=v-N := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [eq] at last
    omega

variable {I : Type} [Fintype I] [DecidableEq I]
theorem large_residues (five : ∀ (w : Weight I) (J : Finset I), J.card=5 →
    (∀ j∈J, variation w j≤3) → residual 5 (total w)≤3)
    (w : Weight I) (J : Finset I) (size : 5≤J.card)
    (caps : ∀ j∈J, variation w j≤3) : residual J.card (total w)≤3 := by
  generalize e : J.card = d at *
  induction d,size using Nat.le_induction generalizing J with
  | base => exact five w J e caps
  | succ d hd ih =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<J.card by omega)
    have sz : (J.erase j).card=d := by rw [card_erase_of_mem hj]; omega
    apply folded_descend hd (ih _ (fun i hi => caps i (mem_of_mem_erase hi)) sz)
    have sum := Finset.sum_le_sum (s:=J) caps
    simp only [sum_const,nsmul_eq_mul,e] at sum
    have p := (folded_le_profile J.card (total w)).trans (cut_profile w J)
    simpa [e,Nat.mul_comm] using p.trans sum

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

lemma near_radius (m a : ℕ) : near a (residual a m) m := by
  let v := 2^a
  have lt : m % v < v := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases small : m % v ≤ v-m % v
  · left
    change m % v = (min (m % v) (v-m % v)) % v
    rw [min_eq_left small,Nat.mod_mod]
  · right
    have e : m % v+residual a m = v := by change m % v+min (m % v) (v-m % v) = v; omega
    have x : m ≡ m % v [MOD v] := by simp [Nat.ModEq]
    have y := x.add_right (residual a m)
    rw [e] at y
    exact y.trans (by simp [Nat.ModEq])

lemma overlap_variation_total (w : Weight I) (j : I) :
    2*(∑ s, if j∈s then 0 else min (w s) (w (insert j s))) + variation w j = total w := by
  have eq : (∑ s, if j∈s then 0 else min (w s) (w (insert j s))) = total (half w j false) := by
    unfold total half
    simp
  rw [eq,←half_total w j,half_difference (w:=w) (i:=j)]
  omega

end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928

def nearAdmissible (d r : ℕ) : Prop :=
  r≤3 ∨ (d=3 ∧ r=4) ∨ (d=4 ∧ (r=5 ∨ r=7))
instance (d r : ℕ) : Decidable (nearAdmissible d r) := by unfold nearAdmissible; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row0 (u : Fin 1) :
    possible 0 (List.replicate 0 3) u.val=true → nearAdmissible 0 (residual 0 u.val) := by
  fin_cases u; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row1 (u : Fin 2) :
    possible 1 (List.replicate 1 3) u.val=true → nearAdmissible 1 (residual 1 u.val) := by
  fin_cases u <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row2 (u : Fin 4) :
    possible 2 (List.replicate 2 3) u.val=true → nearAdmissible 2 (residual 2 u.val) := by
  fin_cases u <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row3 (u : Fin 8) :
    possible 3 (List.replicate 3 3) u.val=true → nearAdmissible 3 (residual 3 u.val) := by
  fin_cases u <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row4 (u : Fin 16) :
    possible 4 (List.replicate 4 3) u.val=true → nearAdmissible 4 (residual 4 u.val) := by
  fin_cases u <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem row5 (u : Fin 32) :
    possible 5 (List.replicate 5 3) u.val=true → nearAdmissible 5 (residual 5 u.val) := by
  fin_cases u <;> decide +kernel

theorem finiteAdmissible (d u : ℕ) (hd : d≤5) (hu : u<2^d)
    (ok : possible d (List.replicate d 3) u=true) : nearAdmissible d (residual d u) := by
  interval_cases d
  · exact row0 ⟨u,hu⟩ ok
  · exact row1 ⟨u,hu⟩ ok
  · exact row2 ⟨u,hu⟩ ok
  · exact row3 ⟨u,hu⟩ ok
  · exact row4 ⟨u,hu⟩ ok
  · exact row5 ⟨u,hu⟩ ok

set_option maxRecDepth 100000 in
theorem exceptThree (u : Fin 8) :
    residual 3 u.val=4 → possible 3 [3,3,0] u.val=false := by fin_cases u <;> decide +kernel

set_option maxRecDepth 100000 in
theorem exceptFour (u : Fin 16) :
    (residual 4 u.val=5 ∨ residual 4 u.val=7) → possible 4 [3,3,3,1] u.val=false := by fin_cases u <;> decide +kernel
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def nearCharge (d r : ℕ) := if r≤3 then r else if d=3 then 2 else 3
def nearSlots (r : ℕ) := if r≤3 then r-1 else 0

theorem nearAdmissible_of_weight (w : Weight I) (J : Finset I) (hc : ∀j∈J, variation w j≤3) :
    nearAdmissible J.card (residual J.card (total w)) := by
  have small (A : Finset I) (hA : A.card≤5) (hb : ∀j∈A, variation w j≤3) :
      nearAdmissible A.card (residual A.card (total w)) := by
    have p := possible_sound w A.toList (fun _ => 3) A.nodup_toList (by simpa using hb)
    simp only [length_toList,List.map_const'] at p
    have e := finiteAdmissible _ _ hA (Nat.mod_lt _ (Nat.two_pow_pos _)) p
    simpa [residual] using e
  by_cases h : J.card≤5
  · exact small J h hc
  · apply Or.inl
    apply large_residues (w:=w) (J:=J) _ (by omega) hc
    intro v A hs hb
    have p := possible_sound v A.toList (fun _ => 3) A.nodup_toList (by simpa using hb)
    simp only [length_toList,List.map_const',hs] at p
    have e := finiteAdmissible 5 _ (by decide) (Nat.mod_lt _ (Nat.two_pow_pos _)) p
    simpa [nearAdmissible,residual] using e

theorem possible_last (w : Weight I) {J : Finset I} {j : I} (hj : j∈J)
    (hc : ∀i∈J, variation w i≤3) (p : ℕ) (hp : variation w j≤p) :
    possible J.card (List.replicate (J.card-1) 3 ++ [p]) (total w % 2^J.card)=true := by
  let xs := (J.erase j).toList
  let C (i : I) := if i=j then p else 3
  have hxs : ∀ i∈xs, i≠j := by intro i hi; exact (mem_erase.mp (mem_toList.mp hi)).1
  have hlist : xs.map C = List.replicate xs.length 3 := by
    calc xs.map C = xs.map (fun _ => 3) := List.map_congr_left (fun i hi => by simp [C,hxs i hi])
         _ = _ := by simp
  have uniq : (xs++[j]).Nodup := by
    rw [List.nodup_append]; exact ⟨(J.erase j).nodup_toList,by simp,by simpa using hxs⟩
  have hb (i : I) (hi : i ∈ xs++[j]) : variation w i≤C i := by
    by_cases e : i=j
    · simpa [e,C] using hp
    · have his : i∈xs := by simpa [e] using hi
      simpa [C,e] using hc i (mem_of_mem_erase (mem_toList.mp his))
  have out := possible_sound w (xs++[j]) C uniq hb
  have len : xs.length=J.card-1 := by simp [xs,card_erase_of_mem hj]
  have n : 1≤J.card := card_pos.mpr ⟨j,hj⟩
  simpa [List.map_append,hlist,len,C,Nat.sub_add_cancel n] using out

theorem except_charge_le (w : Weight I) (J : Finset I) (caps : ∀j∈J, variation w j≤3)
    (big : 3<residual J.card (total w)) {j : I} (hj : j∈J) :
    nearCharge J.card (residual J.card (total w)) ≤ variation w j := by
  have adm := nearAdmissible_of_weight w J caps
  obtain small | ⟨d,r⟩ | ⟨d,r⟩ := adm
  · omega
  · have all := possible_last w hj caps 0
    rw [d] at r all ⊢
    simp [nearCharge,r]
    have exc := exceptThree ⟨total w % 8,Nat.mod_lt _ (by decide)⟩ (by simpa [residual] using r)
    have parity := half_difference w j
    have mass := half_total w j
    have even : total w % 2 = 0 := by unfold residual at r; norm_num at r; omega
    by_contra! e
    have := all (by omega)
    simp_all
  · have all := possible_last w hj caps 1
    rw [d] at r all ⊢
    simp [nearCharge,show ¬ residual 4 (total w)≤3 by simpa [d] using big]
    have exc := exceptFour ⟨total w % 16,Nat.mod_lt _ (by decide)⟩ (by simpa [residual] using r)
    have parity := half_difference w j
    have mass := half_total w j
    have odd : total w % 2 = 1 := by unfold residual at r; norm_num at r; omega
    by_contra! e
    have := all (by omega)
    simp_all
theorem nearLocal (w : Weight I) (J : Finset I) (caps : ∀ j∈J, variation w j≤3) :
    let r := residual J.card (total w)
    let cost := nearCharge J.card r
    let B := J.filter (fun j => variation w j<cost)
    nearAdmissible J.card r ∧ B.card≤nearSlots r ∧
    ∀ j∈J, cost≤variation w j+(if j∈B then 2 else 0) := by
  intro r cost B
  refine ⟨nearAdmissible_of_weight w J caps,?_,?_⟩
  · by_cases big : 3<r
    · have empty : B=∅ := filter_eq_empty_iff.mpr (fun j hj => Nat.not_lt.mpr (except_charge_le w J caps big hj))
      simp [empty]
    · have small : r≤3 := by omega
      have costEq : cost=r := ite_eq_left small
      have sup : B ⊆ J := filter_subset _ _
      by_contra! excess
      have le : r≤B.card := by
        simp only [nearSlots,ite_eq_left small] at excess
        omega
      by_cases zero : r=0
      · have empty : B=∅ := filter_eq_empty_iff.mpr (by intro j _; rw [costEq,zero]; omega)
        simp [empty,nearSlots,zero] at excess
      obtain ⟨P,PB,sz⟩ := Finset.exists_subset_card_eq le
      have hnf := near_weaken (near_radius (total w) J.card) (card_le_card (PB.trans sup))
      rw [sz] at hnf
      change near r r (total w) at hnf
      have foldEq : profile r (total w)=profile r r :=
        near_fold (@Nat.lt_two_pow_self r).le hnf
      have pro := cut_profile w P
      rw [sz,foldEq] at pro
      have par : total w % 2=r % 2 := by
        have e := near_weaken hnf (by omega : 1≤r)
        rcases e with e|e <;> simp [Nat.ModEq] at e <;> omega
      have upper : ∀ j∈P, variation w j ≤ r-2 := by
        intro j hj
        have m := (mem_filter.mp (PB hj)).2
        have := half_total w j
        have := half_difference w j
        omega
      have sum := sum_le_sum upper
      simp [sz] at sum
      have strict (a : Fin 4) : 0<a.val → a.val*(a.val-2)<profile a.val a.val := by fin_cases a <;> decide
      exact (strict ⟨r,Nat.lt_succ_of_le small⟩ (Nat.pos_of_ne_zero zero)).not_ge (pro.trans sum)
  · intro j hj
    by_cases inB : j∈B
    · have less := (mem_filter.mp inB).2
      have notBig : r≤3 := by
        by_contra! h
        exact (Nat.not_lt.mpr (except_charge_le w J caps h hj)) less
      have ce : cost=r := ite_eq_left notBig
      simp only [inB,ite_true]
      by_cases h : r=3
      · have p : 1≤J.card := card_pos.mpr ⟨j,hj⟩
        have ne := near_weaken (near_radius (total w) J.card) p
        change near 1 r (total w) at ne
        rw [h] at ne
        have v := parity_le_var w j
        rcases ne with ne|ne <;> simp [Nat.ModEq] at ne <;> omega
      · omega
    · simp only [inB,ite_false,Nat.add_zero]
      exact Nat.le_of_not_gt (fun h => inB (mem_filter.mpr ⟨hj,h⟩))
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset PEqualNP.Outside.L_meta_58928.Graph
noncomputable section
variable {n c : ℕ}
def axisSet (a : Fin n→Fin c) (j : Fin c) := univ.filter (fun z : Row n => j∈axes a z)
def neutralAt (a : Fin n→Fin c) (M : Row n→ℕ) (j : Fin c) := (axisSet a j).sum M
def occupied {k : ℕ} (M : Row k→ℕ) := univ.filter (fun z => 0<M z)
def axisOcc (a : Fin n→Fin c) (M : Row n→ℕ) (j : Fin c) :=
  (occupied M).filter (fun z => j∈axes a z)

theorem neutral_axisOcc (a : Fin n→Fin c) (M : Row n→ℕ) (j : Fin c) :
    (axisOcc a M j).sum M=neutralAt a M j := by
  unfold neutralAt
  apply sum_subset
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  · intro z hz out
    by_contra! pos
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,(mem_filter.mp hz).2⟩)

theorem axisBalance (a : Fin n→Fin c) (onto : Function.Surjective a) (M w : Row n→ℕ)
    (hm : canon a w=M) (j : Fin c) :
    2*flipMass a w j+(axisOcc a M j).sum (fun z => variation (fiberWeight a w z) j)=neutralAt a M j := by
  let O := axisOcc a M j
  let V := fiberWeight a w
  have masses z : total (V z)=M z := (fiberWeight_total onto w z).trans (congrFun hm z)
  have sumO : flipMass a w j = O.sum (fun z => localOverlap (V z) j) := by
    rw [flipMass_split onto w]
    symm
    apply sum_subset (subset_univ _)
    intro z _ hz
    by_cases ax : j∈axes a z
    · have m0 : M z=0 := by by_contra! h; exact hz (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ax⟩)
      have e := (overlap_variation_total (V z) j).trans (masses z)
      change 2*localOverlap (V z) j+_=M z at e
      omega
    · apply sum_eq_zero
      intro S _
      have bad : ¬insert j S⊆axes a z := fun h => ax (h (mem_insert_self ..))
      simp [V,fiberWeight,bad]
  rw [sumO,Finset.mul_sum,←sum_add_distrib,←neutral_axisOcc]
  exact sum_congr rfl (fun z _ => (overlap_variation_total (V z) j).trans (masses z))

theorem looseVariation (a : Fin n→Fin c) (onto : Function.Surjective a) (M w : Row n→ℕ)
    (j : Fin c) (smooth : ∀ z∈axisOcc a M j, ∀ S, Nat.dist (fiberWeight a w z S)
       (fiberWeight a w z (insert j S))≤1) :
    (axisOcc a M j).sum (fun z => variation (fiberWeight a w z) j) ≤
      ((axisSet a j).filter (fun x => 0<M (normal a x))).card := by
  let low := (axisSet a j).filter (fun x => 0<M (normal a x))
  let one (x : Row n) : ℕ := if x∈low then 1 else 0
  have per z (hz : z∈axisOcc a M j) : variation (fiberWeight a w z) j≤total (fiberWeight a one z) := by
    apply sum_le_sum
    intro S _
    by_cases hj : j∈S
    · simp [jump,hj]
    by_cases hn : normal a z=z
    · by_cases hS : S⊆axes a z
      · obtain ⟨norm,_⟩ := restore_faces onto hn hS
        have dj := (restore_disjoint_iff onto z S j).mpr ⟨mem_axes.mp (mem_filter.mp hz).2,hj⟩
        have hmem : restore a z S∈low := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,mem_axes.mpr dj⟩,by
          rw [norm]; exact (mem_filter.mp (mem_filter.mp hz).1).2⟩
        simpa [jump,hj,fiberWeight,hn,hS,one,hmem] using smooth z hz S
      · have hS' : ¬insert j S⊆axes a z := fun h => hS ((subset_insert ..).trans h)
        simp [jump,hj,fiberWeight,hS,hS']
    · simp [jump,hj,fiberWeight,hn]
  calc
    _ ≤ ∑ z∈axisOcc a M j, total (fiberWeight a one z) := sum_le_sum per
    _ ≤ ∑ z,total (fiberWeight a one z) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ x, one x := by simp_rw [fiberWeight_total onto]; exact sum_fiberwise_of_maps_to (g:=normal a) (fun _ _ => mem_univ _) one
    _ = _ := by change (∑ x,if x∈low then 1 else 0)=low.card; simp
end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset PEqualNP.Outside.L_meta_58928.Graph
noncomputable section
variable {n c : ℕ}
def tightSet (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) := univ.filter (fun j => neutralAt a M j≤2*D+3)
def tightAxes (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) (z : Row n) :=
  (tightSet a M D).filter (fun j => j∈axes a z)
def radAt (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) (z : Row n) :=
  residual (tightAxes a M D z).card (M z)
def chargeAt (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) (z : Row n) :=
  nearCharge (tightAxes a M D z).card (radAt a M D z)
def slotsAt (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) (z : Row n) := nearSlots (radAt a M D z)
def demandAt (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) (j : Fin c) :=
  (((occupied M).filter (fun z => j∈tightAxes a M D z)).sum (chargeAt a M D) - (neutralAt a M j-2*D)+1)/2
def hallAt (a : Fin n→Fin c) (M : Row n→ℕ) (D : ℕ) :=
  ∀ T⊆tightSet a M D,T.sum (demandAt a M D) ≤ (occupied M).sum (fun z => min (slotsAt a M D z) ((tightAxes a M D z∩T).card))
theorem tightOcc {a : Fin n→Fin c} {M : Row n→ℕ} {D : ℕ} {j : Fin c} (hj : j∈tightSet a M D) :
    (occupied M).filter (fun z => j∈tightAxes a M D z) = axisOcc a M j := by
  ext z; simp [tightAxes,axisOcc,hj]

private theorem incidence {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (O : Finset Z) (U : Z→Finset I) (T : Finset I) :
    (∑ i∈T,(O.filter (fun z => i∈U z)).card) = ∑ z∈O,(U z∩T).card := by
  have eq (z : Z) : U z ∩ T = T.filter (· ∈ U z) := by ext i; simp [and_comm]
  simp only [eq,Finset.card_eq_sum_ones,sum_filter]
  rw [sum_comm]

theorem required {a : Fin n→Fin c} (onto : Function.Surjective a) {M w : Row n→ℕ} {D : ℕ}
    (mass : canon a w=M) (valid : ∀ j,D≤flipMass a w j) :
    (∀ j, 2*D≤neutralAt a M j) ∧
    (∀ z∈occupied M,nearAdmissible (tightAxes a M D z).card (radAt a M D z)) ∧ hallAt a M D := by
  let V := fiberWeight a w
  let A := tightAxes a M D
  let O := occupied M
  let C := chargeAt a M D
  let U z := (A z).filter (fun j => variation (V z) j<C z)
  have bound j : (axisOcc a M j).sum (fun z => variation (V z) j) ≤ neutralAt a M j-2*D := by
    have := axisBalance a onto M w mass j; have := valid j
    change 2*flipMass a w j+ (axisOcc a M j).sum (fun z => variation (V z) j)=_ at ‹2*flipMass a w j+_= _›
    omega
  have localFact z (hz : z∈O) : nearAdmissible (A z).card (radAt a M D z) ∧
      (U z).card ≤ slotsAt a M D z ∧ ∀ j∈A z, C z≤variation (V z) j+(if j∈U z then 2 else 0) := by
    have lim j (hj : j∈A z) : variation (V z) j≤3 := by
      obtain ⟨jt,ax⟩ := mem_filter.mp hj
      have h := single_le_sum (f:=fun z => variation (V z) j) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hz,ax⟩ : z∈axisOcc a M j)
      change variation (V z) j ≤ (axisOcc a M j).sum (fun z => variation (V z) j) at h
      have := bound j
      have := (mem_filter.mp jt).2
      omega
    have e : total (V z)=M z := (fiberWeight_total onto w z).trans (congrFun mass z)
    simpa only [e,radAt,chargeAt,slotsAt,A,U,C] using nearLocal (V z) (A z) lim
  refine ⟨fun j => by have := axisBalance a onto M w mass j; have := valid j; omega,fun z hz => (localFact z hz).1,?_⟩
  intro T sub
  have need j (hj : j∈T) : demandAt a M D j ≤ (O.filter (fun z => j∈U z)).card := by
    have jJ := sub hj
    let X := axisOcc a M j
    have val (z) (hz : z∈X) := (localFact z (mem_filter.mp hz).1).2.2 j
      (mem_filter.mpr ⟨jJ,(mem_filter.mp hz).2⟩)
    have sum := sum_le_sum val
    rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at sum
    have ex : X.filter (fun z => j∈U z)=O.filter (fun z => j∈U z) := by
      ext z
      simp only [X,axisOcc,mem_filter,O]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp (mem_filter.mp h.2).1).2⟩,h.2⟩⟩
    rw [ex] at sum
    unfold demandAt
    rw [tightOcc jJ]
    have b := bound j
    change X.sum C ≤ X.sum (fun z => variation (V z) j) + _ at sum
    change X.sum (fun z => variation (V z) j) ≤ _ at b
    change (X.sum C-(neutralAt a M j-2*D)+1)/2 ≤ _
    simp only [Nat.cast_id] at sum
    omega
  calc
    _ ≤ _ := sum_le_sum need
    _ = _ := incidence O U T
    _ ≤ _ := sum_le_sum (fun z hz => by
      apply le_min
      · exact (card_le_card inter_subset_left).trans (localFact z hz).2.1
      · exact card_le_card (inter_subset_inter (filter_subset _ _) Subset.rfl))
end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset PEqualNP.Outside.L_meta_58928.Graph
noncomputable section
variable {n c : ℕ}

def nearRecipeType (c : ℕ) := ∀ (A T U : Finset (Fin c)) (m : Nat), T⊆A → U⊆T →
    U.card≤nearSlots (residual T.card m) → nearAdmissible T.card (residual T.card m) →
    ∃ w : Weight (Fin c), total w=m ∧ (∀ S, ¬S⊆A → w S=0) ∧
      (∀ j∈T, variation w j+(if j∈U then 2 else 0)≤nearCharge T.card (residual T.card m)) ∧
      ∀ j∈A, j∉T → ∀ S, Nat.dist (w S) (w (insert j S))≤1

theorem allocationsNear {a : Fin n→Fin c} {M : Row n→ℕ} {D : ℕ} (hall : hallAt a M D) :
    ∃ U : Row n→Finset (Fin c), (∀ z,U z⊆tightAxes a M D z) ∧
      (∀ z,(U z).card≤ slotsAt a M D z) ∧
      ∀ j∈tightSet a M D,demandAt a M D j ≤ ((occupied M).filter (fun z => j∈U z)).card := by
  let O := occupied M
  let A := tightAxes a M D
  let J := tightSet a M D
  let d j := if j∈J then demandAt a M D j else 0
  let b z := if z∈O then slotsAt a M D z else 0
  have fit (T : Finset (Fin c)) : T.sum d ≤ ∑ z,min (b z) (T.filter (·∈A z)).card := by
    have s := hall (T∩J) inter_subset_right
    have lhs : T.sum d = (T∩J).sum (demandAt a M D) := by simp [d]
    have eq z : T.filter (·∈A z)=A z ∩ (T∩J) := by
      ext j; simp only [A,tightAxes,mem_filter,mem_inter,J]; tauto
    rw [lhs]
    refine s.trans_eq ?_
    simp only [b,eq]
    have move z : min (if z∈O then slotsAt a M D z else 0) (A z∩(T∩J)).card =
        if z∈O then min (slotsAt a M D z) (A z∩(T∩J)).card else 0 := by split <;> simp_all
    simp_rw [move]
    rw [←sum_filter]
    simp [O,A]
  obtain ⟨U,sz,sub,cov⟩ := allocateVariable (fun j z => j∈A z) b d (fun T => by convert fit T using 1; congr!)
  refine ⟨U,fun z j h => sub z j h,fun z => (sz z).trans (by dsimp [b]; split <;> omega),?_⟩
  intro j hj
  have eq : univ.filter (fun z => j∈U z)=O.filter (fun z => j∈U z) := by
    ext z
    simp only [mem_filter,mem_univ,true_and]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    by_contra bad
    have zero : (U z).card≤0 := by simpa [b,bad] using sz z
    have pos := card_pos.mpr ⟨j,h⟩
    omega
  change j∈J at hj
  simpa only [d,ite_eq_left hj,eq,O] using cov j

theorem sufficient (recipe : nearRecipeType c) {a : Fin n→Fin c} (onto : Function.Surjective a)
    (M : Row n→ℕ) {D : ℕ} (fixed : ∀ z,normal a z≠z → M z=0)
    (neut : ∀ j,2*D≤neutralAt a M j) (shape : ∀z∈occupied M,nearAdmissible (tightAxes a M D z).card (radAt a M D z))
    (hall : hallAt a M D) (loose : ∀ j,j∉tightSet a M D →
      ((axisSet a j).filter (fun x => 0<M (normal a x))).card≤neutralAt a M j-2*D) :
    ∃ w,canon a w=M ∧ ∀ j,D≤flipMass a w j := by
  let O := occupied M
  let A := tightAxes a M D
  obtain ⟨U,us,sz,cover⟩ := allocationsNear hall
  have shapes z : nearAdmissible (A z).card (radAt a M D z) := by
    by_cases hz : z∈O
    · exact shape z hz
    · have eq : M z=0 := by by_contra! h; exact hz (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      left; simp [radAt,residual,eq]
  choose W mass supp sharp smooth using (fun z => recipe (axes a z) (A z) (U z) (M z)
    (fun j hj => (mem_filter.mp hj).2) (us z) (sz z) (shapes z))
  have support z S (bad : ¬(normal a z=z ∧ S⊆axes a z)) : W z S=0 := by
    by_cases h : normal a z=z
    · exact supp z S (fun s => bad ⟨h,s⟩)
    · have zero := (mass z).trans (fixed z h)
      have q : W z S ≤ total (W z) := single_le_sum (f:=W z) (fun _ _ => Nat.zero_le _) (mem_univ _)
      omega
  let w := glue a W
  have fw z : fiberWeight a w z=W z := fiberWeight_glue onto W support z
  have hm : canon a w=M := funext (fun z => ((fiberWeight_total onto w z).symm.trans (by rw [fw]; exact mass z)))
  refine ⟨w,hm,?_⟩
  intro j
  let X := axisOcc a M j
  have bal := axisBalance a onto M w hm j
  have nle := neut j
  by_cases jt : j∈tightSet a M D
  · have cost z (hz : z∈X) := sharp z j (mem_filter.mpr ⟨jt,(mem_filter.mp hz).2⟩)
    have sum := sum_le_sum cost
    rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at sum
    have eq : X.filter (fun z => j∈U z)=O.filter (fun z => j∈U z) := by
      ext z; simp only [X,axisOcc,O,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp (us z h.2)).2⟩,h.2⟩⟩
    rw [eq] at sum
    have cov := cover j jt
    unfold demandAt at cov
    rw [tightOcc jt] at cov
    simp_rw [fw] at bal
    change 2*flipMass a w j+X.sum (fun z => variation (W z) j)=neutralAt a M j at bal
    change (X.sum (chargeAt a M D)-(neutralAt a M j-2*D)+1)/2 ≤ _ at cov
    change X.sum (fun z => variation (W z) j)+_ ≤ X.sum (chargeAt a M D) at sum
    simp only [Nat.cast_id,O] at sum
    omega
  · have cap := looseVariation a onto M w j (fun z hz S => by
      rw [fw]
      exact smooth z j (mem_filter.mp hz).2 (fun h => jt (mem_filter.mp h).1) S)
    have low := cap.trans (loose j jt)
    omega
end
end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private def balanced (w : Weight I) (i : I) : Weight I :=
  fun S => if i ∈ S then (w (S.erase i)+1)/2 else w S/2

private lemma balanced_mass {B : Finset I} {i : I} (ni : i∉B) (w : Weight I)
    (out : ∀ S, ¬ S ⊆ B → w S = 0) : total (balanced w i) = total w := by
  unfold total
  rw [splitCube i (balanced w i), splitCube i w]
  apply sum_congr rfl
  intro S hs
  have hi := absent hs
  have ex : w (insert i S)=0 := out _ (by simp [insert_subset_iff,ni])
  simp [balanced, hi, ex]
  omega

omit [Fintype I] in
private lemma balanced_support {B : Finset I} (i : I) (w : Weight I)
    (out : ∀ S, ¬ S ⊆ B → w S = 0) (S : Finset I) (hs : ¬ S ⊆ insert i B) :
    balanced w i S = 0 := by
  by_cases hi : i ∈ S
  · have nb : ¬ S.erase i ⊆ B := by
      intro h
      apply hs
      rw [← insert_erase hi]
      exact insert_subset_iff.mpr ⟨mem_insert_self _ _, h.trans (subset_insert _ _)⟩
    simp [balanced, hi, out _ nb]
  · have nb : ¬ S ⊆ B := fun h => hs (h.trans (subset_insert _ _))
    simp [balanced,hi,out _ nb]

private lemma split_dist (a b : Nat) :
    Nat.dist (a/2) (b/2) + Nat.dist ((a+1)/2) ((b+1)/2) = Nat.dist a b := by
  rcases le_total a b with h | h <;> simp only [Nat.dist] <;> omega

private lemma balanced_var {B : Finset I} {i j : I} (ni : i∉B) (ne : j≠i)
    (w : Weight I) (out : ∀ S, ¬ S ⊆ B → w S = 0) :
    variation (balanced w i) j = variation w j := by
  unfold variation
  rw [splitCube i _, splitCube i (jump w j)]
  apply sum_congr rfl
  intro S hs
  have hi := absent hs
  by_cases hj : j∈S
  · simp [jump,hj]
  · have hj' : j∉insert i S := by simp [ne,hj]
    have hi' : i∉insert j S := by simp [ne.symm,hi]
    have zero (Q : Finset I) : w (insert i Q)=0 := out _ (by simp [insert_subset_iff,ni])
    simp only [jump,hj,hj',ite_false]
    rw [insert_comm j i]
    simp [balanced,hi,hi',zero,split_dist]

omit [Fintype I] in
private lemma balanced_new (i : I) (w : Weight I) (S : Finset I) :
    Nat.dist (balanced w i S) (balanced w i (insert i S)) ≤ 1 := by
  by_cases hi : i∈S
  · simp [insert_eq_of_mem hi]
  · simp [balanced,hi,Nat.dist]
    omega

omit [Fintype I] in
private lemma balanced_old {i j : I} (ne : j≠i) (w : Weight I)
    (lip : ∀ S, Nat.dist (w S) (w (insert j S)) ≤ 1) (S : Finset I) :
    Nat.dist (balanced w i S) (balanced w i (insert j S)) ≤ 1 := by
  by_cases hi : i∈S
  · have hi' : i∈insert j S := mem_insert_of_mem hi
    have eq : (insert j S).erase i=insert j (S.erase i) := by
      ext x
      simp only [mem_erase,mem_insert]
      aesop
    have bound := lip (S.erase i)
    simp only [balanced,hi,hi',ite_true,eq,Nat.dist] at bound ⊢
    omega
  · have hi' : i∉insert j S := by simp [ne.symm,hi]
    have bound := lip S
    simp only [balanced,hi,hi',ite_false,Nat.dist] at bound ⊢
    omega

theorem extendNearRecipe (A T : Finset I) (hT : T⊆A) (w : Weight I)
    (out : ∀ S, ¬ S⊆T → w S=0) :
    ∃ v : Weight I, total v=total w ∧ (∀ S, ¬ S⊆A → v S=0) ∧
      (∀ j∈T, variation v j=variation w j) ∧
      (∀ j∈A, j∉T → ∀ S, Nat.dist (v S) (v (insert j S)) ≤ 1) := by
  have extend (D : Finset I) (dis : Disjoint T D) :
      ∃ v : Weight I, total v=total w ∧ (∀ S, ¬ S⊆T∪D → v S=0) ∧
        (∀ j∈T, variation v j=variation w j) ∧
        (∀ j∈D, ∀ S, Nat.dist (v S) (v (insert j S)) ≤ 1) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨w,rfl,by simpa using out,by simp,by simp⟩
    | @insert i D ni ih =>
      have dOld : Disjoint T D := dis.mono_right (subset_insert _ _)
      have niT : i∉T := fun h => disjoint_left.mp dis h (mem_insert_self _ _)
      have niB : i∉T∪D := by simp [ni,niT]
      obtain ⟨v, mass, support, keep, lip⟩ := ih dOld
      refine ⟨balanced v i,(balanced_mass niB v support).trans mass,?_,?_,?_⟩
      · simpa [union_insert] using balanced_support i v support
      · intro j hj
        have ne : j≠i := fun eq => niT (eq ▸ hj)
        exact (balanced_var niB ne v support).trans (keep j hj)
      · intro j hj S
        rcases mem_insert.mp hj with rfl | hj
        · exact balanced_new j v S
        · exact balanced_old (show j≠i from fun eq => ni (eq ▸ hj)) v (lip j hj) S
  obtain ⟨v,mass,sup,keep,lip⟩ := extend (A\T) disjoint_sdiff
  have eq : T∪(A\T)=A := by
    ext j
    by_cases h : j∈T
    · simp [h,hT h]
    · simp [h]
  rw [eq] at sup
  exact ⟨v,mass,sup,keep,fun j hj nj => lip j (mem_sdiff.mpr ⟨hj,nj⟩)⟩

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private def maskWeight (F : Finset (Finset I)) : Weight I :=
  fun S => if S∈F then 1 else 0

private def chargedWeight (T : Finset I) (F : Finset (Finset I))
    (b : Nat) (plus : Bool) : Weight I :=
  fun S => if S ⊆ T then
    if plus then b + maskWeight F S else b+1-maskWeight F S
    else 0

private lemma mask_total (F : Finset (Finset I)) : total (maskWeight F)=F.card := by
  unfold total maskWeight
  rw [← sum_filter]
  simp

private lemma cube_total (T : Finset I) (b : Nat) :
    (∑ S : Finset I, if S⊆T then b else 0) = b * 2^T.card := by
  rw [← sum_filter]
  have eq : (univ.filter fun S : Finset I => S⊆T) = T.powerset := by ext S; simp
  rw [eq]
  simp [card_powerset,Nat.mul_comm]

private lemma charged_mass_pos {T : Finset I} {F : Finset (Finset I)}
    (sub : F⊆T.powerset) (b : Nat) :
    total (chargedWeight T F b true) = b*2^T.card+F.card := by
  rw [← cube_total T b,← mask_total F]
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hS : S⊆T
  · simp [chargedWeight,hS]
  · have no : S∉F := fun h => hS (mem_powerset.mp (sub h))
    simp [chargedWeight,maskWeight,hS,no]

private lemma charged_mass_neg {T : Finset I} {F : Finset (Finset I)}
    (sub : F⊆T.powerset) (b : Nat) :
    total (chargedWeight T F b false)+F.card = (b+1)*2^T.card := by
  rw [← cube_total T (b+1), ← mask_total F]
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hS : S⊆T
  · by_cases s : S∈F <;> simp [chargedWeight,maskWeight,hS,s]
  · have no : S∉F := fun h => hS (mem_powerset.mp (sub h))
    simp [chargedWeight,maskWeight,hS,no]

private lemma charged_var {T : Finset I} {F : Finset (Finset I)}
    (sub : F⊆T.powerset) (b : Nat) (plus : Bool) {j : I} (hj : j∈T) :
    variation (chargedWeight T F b plus) j = variation (maskWeight F) j := by
  unfold variation
  apply sum_congr rfl
  intro S _
  by_cases h : S⊆T
  · have hi : insert j S ⊆ T := insert_subset_iff.mpr ⟨hj,h⟩
    by_cases a : S∈F <;> by_cases d : insert j S∈F <;> cases plus <;>
      simp [jump,chargedWeight,maskWeight,h,hi,a,d,Nat.dist]
  · have hh : ¬ insert j S ⊆ T := fun e => h ((subset_insert _ _).trans e)
    have ns : S∉F := fun H => h (mem_powerset.mp (sub H))
    have ni : insert j S∉F := fun H => hh (mem_powerset.mp (sub H))
    simp [jump,chargedWeight,maskWeight,h,hh,ns,ni]

private lemma mask_lower_count (F : Finset (Finset I))
    (down : ∀ S∈F, ∀ Q⊆S, Q∈F) (j : I) :
    total (half (maskWeight F) j false) = (F.filter fun S => j∈S).card := by
  have right : (F.filter fun S => j∈S).card =
      ∑ S : Finset I, if S∈F ∧ j∈S then 1 else 0 := by
    rw [← sum_filter]
    have eq : F.filter (fun S => j∈S) = univ.filter (fun S => S∈F ∧ j∈S) := by
      ext S
      simp
    rw [eq]
    simp
  rw [right]
  unfold total
  rw [splitCube j (half (maskWeight F) j false),
     splitCube j (fun S => if S∈F ∧ j∈S then 1 else 0)]
  apply sum_congr rfl
  intro S hs
  have no := absent hs
  by_cases h : insert j S∈F
  · have hs' := down _ h _ (subset_insert _ _)
    simp [half,maskWeight,no,h,hs']
  · simp [half,maskWeight,no,h]

theorem nearBaseFromMasks (T U : Finset I) (m : Nat) (F : Finset (Finset I))
    (sub : F⊆T.powerset) (down : ∀ S∈F, ∀ Q⊆S, Q∈F)
    (size : F.card=residual T.card m)
    (bounds : ∀ j∈T, F.card+(if j∈U then 2 else 0) ≤
      nearCharge T.card (residual T.card m)+2*(F.filter fun S => j∈S).card) :
    ∃ w : Weight I, total w=m ∧ (∀ S, ¬ S⊆T → w S=0) ∧
      ∀ j∈T, variation w j+(if j∈U then 2 else 0) ≤
        nearCharge T.card (residual T.card m) := by
  let V := 2^T.card
  let p := m % V
  let b := m / V
  have p_lt : p<V := Nat.mod_lt _ (Nat.two_pow_pos _)
  have mass : b*V+p=m := by
    simpa [b,p,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div m V
  have sizeEq : F.card = min p (V-p) := size
  let side := decide (p ≤ V-p)
  let w := chargedWeight T F b side
  refine ⟨w,?_,?_,?_⟩
  · by_cases h : p ≤ V-p
    · have eq : total w = b*V+F.card := by
        simpa [w,side,h,V] using charged_mass_pos sub b
      omega
    · have eq : total w+F.card=(b+1)*V := by
        simpa [w,side,h,V] using charged_mass_neg sub b
      rw [Nat.add_mul,Nat.one_mul] at eq
      omega
  · intro S hs
    simp [w,chargedWeight,hs]
  · intro j hj
    change variation (chargedWeight T F b side) j + _ ≤ _
    rw [charged_var sub b side hj]
    have e₁ := half_total (maskWeight F) j
    have e₂ := half_difference (maskWeight F) j
    rw [mask_total,mask_lower_count F down] at e₁
    rw [mask_lower_count F down] at e₂
    have h := bounds j hj
    omega

end PEqualNP.Outside.L_meta_58928

namespace PEqualNP.Outside.L_meta_58928
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

private def singletonStar (H : Finset I) : Finset (Finset I) :=
  insert ∅ (H.image fun j => {j})

omit [Fintype I] in
private lemma star_card (H : Finset I) : (singletonStar H).card=H.card+1 := by
  have no : (∅ : Finset I) ∉ H.image (fun j => {j}) := by simp
  rw [singletonStar,card_insert_of_notMem no,card_image_of_injective]
  intro j k h
  simpa using h

omit [Fintype I] in
private lemma star_supported {H T : Finset I} (ht : H⊆T) : singletonStar H⊆T.powerset := by
  intro S hs
  rcases mem_insert.mp hs with rfl | hs
  · simp
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    simpa using ht hj

omit [Fintype I] in
private lemma star_singleton {H : Finset I} {j : I} (hj : j∈H) : {j}∈singletonStar H :=
  mem_insert_of_mem (mem_image_of_mem _ hj)

omit [Fintype I] in
private lemma small_in_star {H Q : Finset I} (sub : Q⊆H) (sz : Q.card≤1) : Q∈singletonStar H := by
  by_cases e : Q=∅
  · simp [e,singletonStar]
  · obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr e
    have eq : ({j} : Finset I)=Q :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa using sz)
    exact eq ▸ star_singleton (sub hj)

omit [Fintype I] in
private lemma star_down (H : Finset I) : ∀ S∈singletonStar H, ∀ Q⊆S, Q∈singletonStar H := by
  intro S hs Q hq
  have m := mem_powerset.mp (star_supported (Subset.rfl : H⊆H) hs)
  have sz : S.card≤1 := by
    rcases mem_insert.mp hs with rfl | hs
    · simp
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hs
      simp
  exact small_in_star (hq.trans m) ((card_le_card hq).trans sz)

omit [Fintype I] in
private lemma count_singleton {H : Finset I} {j : I} (hj : j∈H) :
    1≤((singletonStar H).filter fun S => j∈S).card :=
  card_pos.mpr ⟨{j},mem_filter.mpr ⟨star_singleton hj,by simp⟩⟩

omit [Fintype I] in
private lemma residual_small_axes (d m : Nat) (hr : residual d m≤3) :
    residual d m-1≤d := by
  by_contra! h
  have dCases : d=0 ∨ d=1 := by omega
  rcases dCases with rfl | rfl
  · simp [residual] at h
  · have p := Nat.mod_lt m (by decide : 0<2)
    simp only [residual,Nat.pow_one] at h
    omega

omit [Fintype I] in
private lemma small_masks (T U : Finset I) (m : Nat) (hU : U⊆T)
    (sz : U.card≤nearSlots (residual T.card m)) (hr : residual T.card m≤3) :
    ∃ F : Finset (Finset I), F⊆T.powerset ∧ (∀ S∈F, ∀ Q⊆S, Q∈F) ∧
      F.card=residual T.card m ∧
      ∀ j∈T, F.card+(if j∈U then 2 else 0) ≤
        nearCharge T.card (residual T.card m)+2*(F.filter fun S => j∈S).card := by
  simp only [nearSlots,ite_eq_left hr] at sz
  have cost : nearCharge T.card (residual T.card m)=residual T.card m := ite_eq_left hr
  by_cases zero : residual T.card m=0
  · have e : U=∅ := card_eq_zero.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp [zero],by simp [e]⟩
  · obtain ⟨H,uh,ht,hcard⟩ := exists_subsuperset_card_eq hU sz (residual_small_axes T.card m hr)
    refine ⟨singletonStar H,star_supported ht,star_down H,?_,?_⟩
    · rw [star_card,hcard]
      omega
    · intro j _
      rw [star_card,hcard,cost]
      by_cases hj : j∈U
      · have cnt := count_singleton (uh hj)
        simp only [hj,ite_true]
        omega
      · simp only [hj,ite_false]
        omega

omit [Fintype I] in
private lemma large_star_masks (T U : Finset I) (m : Nat) (hU : U=∅)
    (size : T.card+1=residual T.card m)
    (cost : residual T.card m≤nearCharge T.card (residual T.card m)+2) :
    ∃ F : Finset (Finset I), F⊆T.powerset ∧ (∀ S∈F, ∀ Q⊆S, Q∈F) ∧
      F.card=residual T.card m ∧
      ∀ j∈T, F.card+(if j∈U then 2 else 0) ≤
        nearCharge T.card (residual T.card m)+2*(F.filter fun S => j∈S).card := by
  refine ⟨singletonStar T,star_supported Subset.rfl,star_down T,(star_card T).trans size,?_⟩
  intro j hj
  have cnt := count_singleton hj
  rw [star_card,size]
  simp only [hU,notMem_empty,ite_false]
  omega

omit [Fintype I] in
private lemma disjoint_pair_masks (T U : Finset I) (m : Nat) (hU : U=∅)
    (ht : T.card=4) (hr : residual T.card m=7) :
    ∃ F : Finset (Finset I), F⊆T.powerset ∧ (∀ S∈F, ∀ Q⊆S, Q∈F) ∧
      F.card=residual T.card m ∧
      ∀ j∈T, F.card+(if j∈U then 2 else 0) ≤
        nearCharge T.card (residual T.card m)+2*(F.filter fun S => j∈S).card := by
  obtain ⟨P,pt,p2⟩ := exists_subset_card_eq (show 2≤T.card by omega)
  let Q := T\P
  have qt : Q⊆T := sdiff_subset
  have q2 : Q.card=2 := by simp [Q,card_sdiff_of_subset pt,ht,p2]
  have neq : P≠Q := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0<P.card by omega)
    intro e
    have hq : j∈Q := e ▸ hj
    exact (mem_sdiff.mp hq).2 hj
  have starSz : ∀ S∈singletonStar T, S.card≤1 := by
    intro S hs
    rcases mem_insert.mp hs with rfl | hs
    · simp
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hs
      simp
  have np : P∉singletonStar T := fun h => by have := starSz _ h; omega
  have nq : Q∉singletonStar T := fun h => by have := starSz _ h; omega
  let F := insert P (insert Q (singletonStar T))
  have f7 : F.card=7 := by
    change (insert P (insert Q (singletonStar T))).card=7
    rw [card_insert_of_notMem (by simp [neq,np]),card_insert_of_notMem nq,star_card,ht]
  have sub : F⊆T.powerset := by
    intro S hs
    simp only [F,mem_insert] at hs
    rcases hs with rfl | rfl | hs
    · exact mem_powerset.mpr pt
    · exact mem_powerset.mpr qt
    · exact star_supported Subset.rfl hs
  have down : ∀ S∈F, ∀ R⊆S, R∈F := by
    intro S hs R rs
    have rt := rs.trans (mem_powerset.mp (sub hs))
    simp only [F,mem_insert] at hs ⊢
    rcases hs with rfl | rfl | hs
    · by_cases rd : R.card≤1
      · exact Or.inr (Or.inr (small_in_star rt rd))
      · exact Or.inl (eq_of_subset_of_card_le rs (by omega))
    · by_cases rd : R.card≤1
      · exact Or.inr (Or.inr (small_in_star rt rd))
      · exact Or.inr (Or.inl (eq_of_subset_of_card_le rs (by omega)))
    · exact Or.inr (Or.inr (star_down T _ hs _ rs))
  have pairCover (j : I) (hj : j∈T) : ∃ S∈F, S.card=2 ∧ j∈S := by
    by_cases p : j∈P
    · exact ⟨P,mem_insert_self _ _,p2,p⟩
    · exact ⟨Q,mem_insert_of_mem (mem_insert_self _ _),q2,mem_sdiff.mpr ⟨hj,p⟩⟩
  refine ⟨F,sub,down,f7.trans hr.symm,?_⟩
  intro j hj
  obtain ⟨S,fs,s2,js⟩ := pairCover j hj
  have hs : ({j} : Finset I)≠S := by
    intro e
    rw [← e,card_singleton] at s2
    contradiction
  have bound : 2≤(F.filter fun R => j∈R).card := by
    have hf : ({j} : Finset I)∈F := mem_insert_of_mem (mem_insert_of_mem (star_singleton hj))
    have eq : ({({j} : Finset I),S} : Finset (Finset I)).card=2 := by simp [hs]
    rw [← eq]
    apply card_le_card
    intro R r
    rcases mem_insert.mp r with rfl | r
    · exact mem_filter.mpr ⟨hf,by simp⟩
    · rw [mem_singleton.mp r]
      exact mem_filter.mpr ⟨fs,js⟩
  rw [hr,ht]
  norm_num [f7,hU,nearCharge]
  omega

theorem nearRecipe (A T U : Finset I) (m : Nat) (hT : T⊆A) (hU : U⊆T)
    (sz : U.card≤nearSlots (residual T.card m)) (ad : nearAdmissible T.card (residual T.card m)) :
    ∃ w : Weight I, total w=m ∧ (∀ S, ¬ S⊆A → w S=0) ∧
      (∀ j∈T, variation w j+(if j∈U then 2 else 0) ≤ nearCharge T.card (residual T.card m)) ∧
      (∀ j∈A, j∉T → ∀ S, Nat.dist (w S) (w (insert j S)) ≤ 1) := by
  have masks : ∃ F : Finset (Finset I), F⊆T.powerset ∧ (∀ S∈F, ∀ Q⊆S, Q∈F) ∧
      F.card=residual T.card m ∧
      ∀ j∈T, F.card+(if j∈U then 2 else 0) ≤
        nearCharge T.card (residual T.card m)+2*(F.filter fun S => j∈S).card := by
    by_cases small : residual T.card m≤3
    · exact small_masks T U m hU sz small
    have empty : U=∅ := card_eq_zero.mp (by simpa [nearSlots,small] using sz)
    obtain tiny | ⟨d,r⟩ | ⟨d,r|r⟩ := ad
    · exact (small tiny).elim
    · apply large_star_masks T U m empty
      · omega
      · rw [r,d]
        norm_num [nearCharge]
    · apply large_star_masks T U m empty
      · omega
      · rw [r,d]
        norm_num [nearCharge]
    · exact disjoint_pair_masks T U m empty d r
  obtain ⟨F,sub,down,size,bounds⟩ := masks
  obtain ⟨v,mass,out,charge⟩ := nearBaseFromMasks T U m F sub down size bounds
  obtain ⟨w,eq,support,keep,inactive⟩ := extendNearRecipe A T hT v out
  exact ⟨w,eq.trans mass,support,fun j hj => keep j hj ▸ charge j hj,inactive⟩

end PEqualNP.Outside.L_meta_58928

open Finset PEqualNP.Outside.L_meta_58928 PEqualNP.Outside.L_meta_58928.Graph

theorem PEqualNP.Outside.L_meta_58928 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  let neutral := fun (M : W → Nat) (j : Fin c) => (low j).sum M
  ∀ (M : W → Nat) (D : Nat), (∀ z, norm z ≠ z → M z = 0) →
    let J := Finset.univ.filter (fun j : Fin c => neutral M j ≤ 2*D+3)
    let occ := Finset.univ.filter (fun z : W => 0 < M z)
    let axes := fun z : W => J.filter (fun j => Disjoint z (comp j))
    let t := fun z : W => (axes z).card
    let modulus := fun z : W => 2^(t z)
    let r := fun z : W => min (M z % modulus z) (modulus z - M z % modulus z)
    let admissible := fun z : W => r z ≤ 3 ∨ (t z = 3 ∧ r z = 4) ∨
      (t z = 4 ∧ (r z = 5 ∨ r z = 7))
    let charge := fun z : W => if r z ≤ 3 then r z else if t z = 3 then 2 else 3
    let slots := fun z : W => if r z ≤ 3 then r z-1 else 0
    let demand := fun j : Fin c =>
      ((occ.filter (fun z => j ∈ axes z)).sum charge - (neutral M j-2*D) + 1)/2
    (∀ j, j ∉ J →
      ((low j).filter (fun x => 0 < M (norm x))).card ≤ neutral M j-2*D) →
    ((∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
      (∀ j, 2*D ≤ neutral M j) ∧
      (∀ f g, comparable f g → D ≤ dist M f g) ∧
      (∀ z ∈ occ, admissible z) ∧
      ∀ T ⊆ J, T.sum demand ≤ occ.sum (fun z => min (slots z) ((axes z ∩ T).card)))) := by
  classical
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low neutral M D fixed J occ axes' t modulus r admissible charge slots demand outside
  have hcomp : comp = fiber color := by funext j; ext i; simp [comp]
  have hnorm : norm = normal color := by funext x; ext i; simp [norm,hcomp]
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,PEqualNP.Outside.L_meta_58928.Graph.val]
  have hm : canonMass = canon color := by funext w z; dsimp only [canonMass,canon]; rw [hnorm]; congr!
  have hc : comparable = fun f g => compared raw need f g ∧ changeAt color f=changeAt color g := by
    funext f g; simp only [comparable,compared,hdelta,and_assoc]
  have hd : dist = distance := by funext w f g; dsimp only [dist,distance]; congr!
  have lowEq : low = axisSet color := by funext j; ext x; simp [low,axisSet,hcomp]
  have neutEq : neutral = neutralAt color := by funext Q j; dsimp only [neutral,neutralAt]; rw [lowEq]
  have setEq : J = tightSet color M D := by ext j; simp [J,tightSet,neutEq]
  have occEq : occ = occupied M := by ext z; simp [occ,occupied]
  have axesEq : axes' = tightAxes color M D := by funext z; ext j; simp [axes',tightAxes,setEq,hcomp]
  have radEq : r = radAt color M D := by funext z; simp only [r,modulus,t,axesEq,radAt,PEqualNP.Outside.L_meta_58928.residual]
  have adEq z : admissible z ↔ nearAdmissible (tightAxes color M D z).card (radAt color M D z) := by simp only [admissible,nearAdmissible,t,axesEq,radEq]
  have chEq : charge = chargeAt color M D := by funext z; simp only [charge,chargeAt,nearCharge,t,radEq,axesEq]
  have slEq : slots = slotsAt color M D := by funext z; simp only [slots,slotsAt,nearSlots,radEq]
  have demEq : demand = demandAt color M D := by funext j; simp only [demand,demandAt,occEq,axesEq,chEq,neutEq]; congr!
  have fixed' : ∀ z,normal color z≠z → M z=0 := by simpa only [hnorm] using fixed
  have loose : ∀ j,j∉tightSet color M D → ((axisSet color j).filter (fun x => 0<M (normal color x))).card≤neutralAt color M j-2*D := by
    simpa only [setEq,lowEq,hnorm,neutEq] using outside
  have varg (w : W → ℕ) : valid D w ↔ (∀ j,D≤flipMass color w j) ∧
      ∀ f g,compared raw need f g → D≤distance w f g := valid_iff_distanceBounds E color sorted onto conn D w
  have hr : ∀ f∈raw∪need,regular color f := by convert graph_regular E color conn using 1; congr!
  have regs {f g} (h : compared raw need f g) : regular color f ∧ regular color g :=
    ⟨hr _ (mem_union_right _ h.1),hr _ (mem_union.mpr (h.2.imp_right And.left))⟩
  simp only [hm,varg,hc,hd,neutEq,adEq,occEq,axesEq,slEq,setEq,demEq]
  constructor
  · rintro ⟨w,hw,hj,hfg⟩
    obtain ⟨neut,ad,cut⟩ := required onto hw hj
    refine ⟨neut,?_,ad,fun T h => by convert cut T h using 1; congr!⟩
    rintro f g ⟨cmp,eq⟩
    rw [←hw,distanceTransport color w (regs cmp).1 (regs cmp).2 eq]
    exact hfg f g cmp
  · rintro ⟨neut,hfg,ad,cut⟩
    obtain ⟨w,hw,hj⟩ := sufficient nearRecipe onto M fixed' neut ad (fun T h => by convert cut T h using 1; congr!) loose
    refine ⟨w,hw,hj,?_⟩
    intro f g cmp
    by_cases eq : changeAt color f=changeAt color g
    · rw [←distanceTransport color w (regs cmp).1 (regs cmp).2 eq,hw]
      exact hfg f g ⟨cmp,eq⟩
    · obtain ⟨j,ne⟩ := Function.ne_iff.mp eq
      exact (hj j).trans (distanceOfDelta color onto w (regs cmp).1 (regs cmp).2 j ne)
