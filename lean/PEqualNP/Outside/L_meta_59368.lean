import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_59368.Graph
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
end PEqualNP.Outside.L_meta_59368.Graph

namespace PEqualNP.Outside.L_meta_59368.Graph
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
end PEqualNP.Outside.L_meta_59368.Graph

namespace PEqualNP.Outside.L_meta_59368.Graph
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
end PEqualNP.Outside.L_meta_59368.Graph

namespace PEqualNP.Outside.L_meta_59368
open Finset
noncomputable section

private def sample {ι : Type*} [Fintype ι] [DecidableEq ι] (a t : ι) : Finset (Finset ι) :=
  insert ({a,t} : Finset ι) (((univ.erase t).powerset).erase ∅)

private lemma mem_sample {ι : Type*} [Fintype ι] [DecidableEq ι] (a t : ι) (x : Finset ι) :
    x ∈ sample a t ↔ x = {a,t} ∨ x ≠ ∅ ∧ t ∉ x := by
  have sub : x ⊆ univ.erase t ↔ t ∉ x := by simp [Finset.subset_erase]
  simp [sample,sub]

private lemma last_edges {ι : Type*} [Fintype ι] [DecidableEq ι] (a t : ι) (h : a ≠ t) :
    (sample a t).filter (fun x => t ∉ x ∧ insert t x ∈ sample a t) = {{a}} := by
  ext x
  simp only [mem_filter,mem_sample,mem_singleton]
  constructor
  · rintro ⟨_,miss,top|⟨_,bad⟩⟩
    · have e := congrArg (fun q : Finset ι => q.erase t) top
      have pt : ({a,t} : Finset ι).erase t = {a} := by ext z; simp; grind
      simpa [miss,pt] using e
    · exact (bad (mem_insert_self ..)).elim
  · rintro rfl
    simp [Ne.symm h, Finset.pair_comm]

private lemma other_edges {ι : Type*} [Fintype ι] [DecidableEq ι] (a t j : ι) (hj : j ≠ t) :
    (sample a t).filter (fun x => j ∉ x ∧ insert j x ∈ sample a t) =
      (((univ.erase t).erase j).powerset).erase ∅ := by
  ext x
  have sub : x ⊆ (univ.erase t).erase j ↔ j ∉ x ∧ t ∉ x := by simp [Finset.subset_erase,and_comm]
  simp only [mem_filter, mem_sample, mem_erase, mem_powerset, sub]
  constructor
  · rintro ⟨low,miss,up⟩
    have nod : t ∉ x := by
      intro ht
      have lx : x = {a,t} := low.resolve_right (fun hh => hh.2 ht)
      have ux : insert j x = {a,t} := up.resolve_right (fun hh => hh.2 (mem_insert_of_mem ht))
      exact miss ((ux.trans lx.symm) ▸ mem_insert_self j x)
    refine ⟨?_,miss,nod⟩
    rintro rfl
    rcases low with hp|ne
    · have : t ∈ ({a,t} : Finset ι) := by simp
      rw [←hp] at this
      simp at this
    · exact ne.1 rfl
  · rintro ⟨ne,miss,nod⟩
    exact ⟨Or.inr ⟨ne,nod⟩,miss,Or.inr ⟨by simp,by simp [hj.symm,nod]⟩⟩

theorem sharp (k : ℕ) (hk : 2 ≤ k) :
  let W := Finset (Fin (k+1))
  let unit := 2^(k-1)
  let q := fun j : Fin (k+1) => if j.val = k then 1 else unit-1
  ∃ A : Finset W, A.card = 2^k ∧
    (∀ j : Fin (k+1), (A.filter (fun x => j ∉ x ∧ insert j x ∈ A)).card = q j) ∧
    (∑ j, q j) + (k-1) = k*unit ∧
    k < ∑ j : Fin (k+1), (q j+unit-1)/unit := by
  classical
  let a : Fin (k+1) := 0
  let t := Fin.last k
  have hat : a ≠ t := by intro h; have e := congrArg Fin.val h; simp [a,t] at e; omega
  let u := 2^(k-1)
  let q := fun j : Fin (k+1) => if j=t then 1 else u-1
  have eql (j : Fin (k+1)) : (j.val = k) ↔ j = t := by constructor <;> intro h; exact Fin.ext h; simp [h,t]
  simp_rw [eql]
  change ∃ A : Finset (Finset (Fin (k+1))), A.card = 2^k ∧
    (∀ j, (A.filter (fun x => j ∉ x ∧ insert j x ∈ A)).card = q j) ∧
    (∑ j, q j) + (k-1) = k*u ∧ k < ∑ j, (q j+u-1)/u
  refine ⟨sample a t,?_,?_,?_,?_⟩
  · have miss : ({a,t} : Finset (Fin (k+1))) ∉ (((univ.erase t).powerset).erase ∅) := by
      simp [Finset.subset_erase]
    rw [sample, card_insert_of_notMem miss,card_erase_of_mem (by simp), card_powerset]
    simp
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  · intro j
    by_cases eq : j=t
    · subst j
      simp [last_edges a t hat,q]
    · rw [other_edges a t j eq,card_erase_of_mem (by simp), card_powerset,card_erase_of_mem (by simp [eq]),card_erase_of_mem (mem_univ t)]
      simp [q,eq,u]
  · have uq : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
    have one : univ.filter (fun j : Fin (k+1) => j=t) = {t} := by ext; simp
    have s : (∑ j, q j) = 1+k*(u-1) := by simp [q,Finset.sum_ite,Finset.filter_ne',one]
    rw [s]
    have hmul := congrArg (k*·) (Nat.sub_add_cancel uq)
    simp only [Nat.mul_add,Nat.mul_one] at hmul
    omega
  · have uq : 2 ≤ u := by
      dsimp [u]
      calc 2 = 2^1 := by decide
           _ ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have each (j) : (q j+u-1)/u = 1 := by
      apply Nat.div_eq_of_lt_le
      · dsimp [q]; split <;> omega
      · dsimp [q]; split <;> omega
    simp [each]
end
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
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

end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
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
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368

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

lemma profile_lift {k d m : ℕ} (hd : k ≤ d) (hm : m ≤ 2^k) :
    profile d m = profile k m + (d-k)*m := by
  induction d,hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [profile_step _ _ (hm.trans (Nat.pow_le_pow_right (by decide) hd)), ih,
      show d+1-k = d-k+1 by omega,Nat.add_one_mul]
    omega

lemma profile_gap {d m : ℕ} (hm : 0 < m) (hlt : m < 2^d) : d ≤ profile d m := by
  induction d generalizing m with
  | zero => omega
  | succ d ih =>
    have small (x : ℕ) (hx : 0<x) (hle : x ≤ 2^d) : d+1 ≤ profile (d+1) x := by
      rw [profile_step _ _ hle]
      by_cases he : x=2^d
      · have hh := @Nat.lt_two_pow_self d
        omega
      · have hh := ih hx (by omega)
        omega
    by_cases lo : m ≤ 2^d
    · exact small _ hm lo
    · rw [←profile_reflect _ _ hlt.le]
      apply small <;> rw [pow_succ] at * <;> omega

lemma profile_partial {h d t : ℕ} (hd : h+1 ≤ d) (ht : t ≤ 2^h) :
    profile d (2^h+t) + profile d (2^h-t) + 2*t =
      (d-h)*(2*2^h) + 2*profile h t := by
  have u0 : 2^h-t ≤ 2^h := Nat.sub_le ..
  have u1 : 2^h+t ≤ 2^(h+1) := by rw [pow_succ]; omega
  rw [profile_lift hd u1, profile_reflect (h+1) (2^h+t) u1 |>.symm]
  rw [show 2^(h+1)-(2^h+t)=2^h-t by rw [pow_succ]; omega, profile_step _ _ u0,
    profile_lift (by omega : h≤d) u0, profile_reflect h t ht]
  have sub : d-h = (d-(h+1))+1 := by omega
  rw [sub]
  have mulsum : ((d-(h+1))*(2^h+t))+((d-(h+1))*(2^h-t)) = (d-(h+1))*(2*2^h) := by
    rw [←Nat.mul_add]
    congr 1
    omega
  rw [Nat.add_one_mul (d-(h+1)) (2^h-t),Nat.add_one_mul (d-(h+1)) (2*2^h)]
  omega
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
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

lemma near_profile {d k m : ℕ} (le : k ≤ d) (h : near d (2^k) m) :
    profile d m = (d-k)*2^k := by
  rw [near_fold (Nat.pow_le_pow_right (by decide) le) h, profile_lift le le_rfl]
  have eq := profile_period k 0
  simpa using congrArg (fun a => a + (d-k)*2^k) eq

lemma pairs_profile {h d t a b : ℕ} (hd : h+1 ≤ d) (ht : t ≤ 2^h)
    (s : a=b+2*t) (m : near (d+1) (2*2^h) (a+b)) :
    profile d a + profile d b + 2*t = (d-h)*(2*2^h) + 2*profile h t := by
  let u := 2^h
  have hu : u+t ≤ 2^d := calc
    u+t ≤ 2^(h+1) := by dsimp [u]; rw [pow_succ]; omega
    _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  have center : near d u (b+t) := by
    rcases m with yes|no
    · left
      apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      simpa only [show 2*(b+t)=a+b by omega,pow_succ',u] using yes
    · right
      apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      have eq : 2*(b+t+u) = a+b+2*2^h := by dsimp [u]; omega
      simpa only [eq,pow_succ',Nat.mul_zero] using no
  rcases center with yes|no
  · have ea : a ≡ u+t [MOD 2^d] := by
      have := yes.add_right t
      rwa [show b+t+t=a by omega] at this
    have eb : b ≡ u-t [MOD 2^d] := by
      apply Nat.ModEq.add_right_cancel' t
      rwa [Nat.sub_add_cancel ht]
    rw [profile_congr ea,profile_congr eb]
    exact profile_partial hd ht
  · have ea : near d (u-t) a := .inr (by rwa [show a+(u-t)=b+t+u by dsimp [u] at *; omega])
    have eb : near d (u+t) b := .inr (by rwa [show b+(u+t)=b+t+u by omega])
    rw [near_fold (by omega : u-t≤2^d) ea,near_fold hu eb,Nat.add_comm (profile d (u-t)) (profile d (u+t))]
    exact profile_partial hd ht

end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

private lemma sum_var_gain (w : Weight I) (J : Finset I) (g : I → ℕ) (u : ℕ)
    (h : ∀ j ∈ J, variation w j + 2*g j = 2*u) :
    (∑ j ∈ J, variation w j) + 2*(∑ j ∈ J, g j) = J.card*(2*u) := by
  rw [Finset.mul_sum,←sum_add_distrib]
  simpa using sum_congr (s₁:=J) rfl h

lemma residual_bound (w : Weight I) {A J : Finset I} (sub : J ⊆ A) (h : ℕ) (g : I → ℕ)
    (m : near A.card (2*2^h) (total w))
    (valid : ∀ j ∈ J, 0<g j ∧ variation w j+2*g j=2*2^h) :
    (∑ j ∈ J, g j) ≤ (h+1)*2^h ∧
    (h+1 < J.card → (∑ j ∈ J, g j) + max 1 h ≤ (h+1)*2^h) := by
  let u := 2^h
  have size := sum_var_gain w J g u (fun j hj => (valid j hj).2)
  have hu : 0<u := Nat.two_pow_pos _
  by_cases small : J.card ≤ h+1
  · refine ⟨?_, by omega⟩
    have hg (j) (hj : j∈J) : g j ≤ u := by have hh := (valid j hj).2; change _ + _ = 2*u at hh; omega
    exact (Finset.sum_le_sum hg).trans (by simpa using Nat.mul_le_mul_right u small)
  have big : h+1<J.card := by omega
  have q := near_weaken m (card_le_card sub)
  have lb := cut_profile w J
  have root := near_profile (d:=J.card) (k:=h+1) big.le (by simpa [pow_succ'] using q)
  rw [root] at lb
  have vp : 0 < ∑ j ∈ J, variation w j :=
    lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) lb
  obtain ⟨j,hj,jpos⟩ := Finset.sum_pos_iff.mp vp
  let K := J.erase j
  have hK : K.card+1=J.card := by simp [K,card_erase_of_mem hj]; have := card_pos.mpr ⟨j,hj⟩; omega
  have hd : h+1 ≤ K.card := by omega
  let p := variation w j
  let t := u-g j
  have gdata := valid j hj
  have pv : p=2*t := by change variation w j=2*(u-g j); change 0<g j ∧ _+_=2*u at gdata; omega
  have tpos : 0<t := by change 0<p at jpos; omega
  have tlt : t<u := by dsimp [t]; omega
  let a := total (half w j true)
  let b := total (half w j false)
  have diff : a=b+2*t := by rw [←pv]; exact half_difference w j
  have ms : a+b=total w := half_total w j
  have excess := pairs_profile hd (le_of_lt tlt) diff (by rw [ms,hK]; exact q)
  have low := cut_profile (half w j false) K
  have high := cut_profile (half w j true) K
  change profile K.card b ≤ _ at low
  change profile K.card a ≤ _ at high
  have shrink := sum_le_sum (s:=K) (fun i hi => half_other w (i:=j) (j:=i) (Finset.mem_erase.mp hi).1)
  rw [sum_add_distrib] at shrink
  have decomp : (∑ i ∈ K, variation w i) + p = ∑ i ∈ J, variation w i := sum_erase_add _ _ hj
  have gap : max 1 h ≤ profile h t := by
    have hh : h≠0 := by rintro rfl; norm_num [u] at tlt; omega
    have hg := profile_gap tpos tlt
    omega
  have rem : (K.card-h) + (h+1) = J.card := by omega
  change _ = (K.card-h)*(2*u)+2*profile h t at excess
  have cap : (K.card-h)*(2*u) + 2*((h+1)*u) = J.card*(2*u) := by
    calc _ = ((K.card-h)+(h+1))*(2*u) := by ring
         _ = _ := by rw [rem]
  have totalBound : (∑ i ∈ J, g i) + max 1 h ≤ (h+1)*u := by omega
  exact ⟨(Nat.le_add_right ..).trans totalBound,fun _ => totalBound⟩
end
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset
noncomputable section
variable {I Z : Type} [Fintype I] [DecidableEq I] [DecidableEq Z]

private lemma ceil_le {d u b : ℕ} (hu : 0<u) (le : d ≤ b*u) : (d+u-1)/u ≤ b := by
  have bound : d+u-1 < (b+1)*u := by rw [Nat.add_one_mul]; omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hu).mpr bound)

lemma merge_cuts (L : Finset Z) (A : Z → Finset I) (k u gap : ℕ) (hu : 0<u)
    (g : Z → I → ℕ) (d : I → ℕ)
    (cover : ∀ i, d i ≤ ∑ z ∈ L, g z i)
    (point : ∀ z ∈ L, ∀ i, g z i ≤ u ∧ (0<g z i → i∈A z))
    (capacity : ∀ z ∈ L,
      (∑ i, g z i) ≤ k*u ∧
      (k < (univ.filter (fun i => 0<g z i)).card → (∑ i, g z i)+gap ≤ k*u))
    (flag : L.card*k*u < (∑ i, d i)+gap ∨ ∀ i, u ∣ d i) :
    ∀ T : Finset I, (∑ i ∈ T, (d i+u-1)/u) ≤ ∑ z ∈ L, min k ((A z∩T).card) := by
  intro T
  let P (z : Z) := univ.filter fun i => 0<g z i
  have exc (z) (hz : z∈L) (V : Finset I) : (∑ i ∈ V, g z i) ≤ (A z ∩ V).card*u := by
    calc
      _ ≤ ∑ i ∈ V, (if i∈A z then u else 0) := by
        apply sum_le_sum
        intro i hi
        have hh := point z hz i
        split <;> grind
      _ = (A z∩V).card*u := by
        rw [←sum_filter]
        simp [Finset.filter_mem_eq_inter,inter_comm]
  have upper (z) (hz : z∈L) : (∑ i ∈ T, g z i) ≤ min k ((A z∩T).card)*u := by
    by_cases hk : k ≤ (A z ∩ T).card
    · rw [min_eq_left hk]
      exact (sum_le_sum_of_subset (subset_univ T)).trans (capacity z hz).1
    · rw [min_eq_right (by omega)]
      exact exc z hz T
  rcases flag with small|aligned
  · have individual (z) (hz : z∈L) : (P z).card ≤ k := by
      by_contra! fail
      have saved := (capacity z hz).2 fail
      have all := sum_le_sum (s:=L.erase z) fun v h => (capacity v (mem_erase.mp h).2).1
      have split := L.sum_erase_add (fun v => ∑ i, g v i) hz
      have comp := sum_le_sum (s:=univ) fun i _ => cover i
      rw [sum_comm] at comp
      simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hz] at all
      change (∑ v∈L.erase z,∑ i,g v i) ≤ (L.card-1)*(k*u) at all
      have size := card_pos.mpr ⟨z,hz⟩
      have balanced : (L.card-1)*(k*u)+k*u = L.card*k*u := by
        rw [←Nat.add_one_mul,Nat.sub_add_cancel size,Nat.mul_assoc]
      omega
    have one (i : I) : (d i+u-1)/u ≤ ∑ z∈L, (if 0<g z i then 1 else 0) := by
      apply ceil_le hu
      apply (cover i).trans
      rw [sum_mul]
      apply sum_le_sum
      intro z hz
      have hh := (point z hz i).1
      split <;> simp_all
    apply (sum_le_sum (fun i _ => one i)).trans
    rw [sum_comm]
    apply sum_le_sum
    intro z hz
    have eq : T.filter (fun i => 0<g z i) = P z ∩ T := by ext; simp [P,and_comm]
    rw [←sum_filter,eq]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    apply le_min
    · exact (card_le_card inter_subset_left).trans (individual z hz)
    · apply card_le_card
      intro i hi
      rcases mem_inter.mp hi with ⟨p,t⟩
      exact mem_inter.mpr ⟨(point z hz i).2 ((mem_filter.mp p).2),t⟩
  · apply Nat.le_of_mul_le_mul_right (c:=u) _ hu
    rw [sum_mul,sum_mul]
    have each (i : I) : (d i+u-1)/u*u = d i := by
      obtain ⟨b,h⟩ := aligned i
      have lo : b*u ≤ d i+u-1 := by rw [h,Nat.mul_comm u b]; omega
      have hi : (d i + u-1)/u ≤ b := ceil_le hu (by rw [h,Nat.mul_comm])
      have lb : b ≤ (d i+u-1)/u := (Nat.le_div_iff_mul_le hu).mpr lo
      rw [le_antisymm hi lb,h,Nat.mul_comm]
    simp_rw [each]
    calc
      _ ≤ _ := sum_le_sum fun i _ => cover i
      _ = _ := sum_comm
      _ ≤ _ := sum_le_sum fun z hz => upper z hz
end
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset
noncomputable section
variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

def radius (m a : ℕ) := min (m % 2^a) (2^a-m%2^a)

lemma radius_le (m a : ℕ) : radius m a ≤ m := (min_le_left ..).trans (Nat.mod_le ..)

lemma near_radius (m a : ℕ) : near a (radius m a) m := by
  let v := 2^a
  have lt : m%v < v := Nat.mod_lt _ (Nat.two_pow_pos _)
  by_cases small : m%v ≤ v-m%v
  · left
    change m%v = (min (m%v) (v-m%v))%v
    rw [min_eq_left small,Nat.mod_mod]
  · right
    have e : m%v+radius m a = v := by change m%v+min (m%v) (v-m%v) = v; omega
    have x : m ≡ m%v [MOD v] := by simp [Nat.ModEq]
    have y := x.add_right (radius m a)
    rw [e] at y
    exact y.trans (by simp [Nat.ModEq])

lemma overlap_variation_total (w : Weight I) (j : I) :
    2*(∑ s, if j∈s then 0 else min (w s) (w (insert j s))) + variation w j = total w := by
  have eq : (∑ s, if j∈s then 0 else min (w s) (w (insert j s))) = total (half w j false) := by
    unfold total half
    simp
  rw [eq,←half_total w j,half_difference (w:=w) (i:=j)]
  omega

lemma fiber_necessity (W : Z → Weight I) (A : Z → Finset I) (M : Z → ℕ) (O : Z → I → ℕ)
    (ht : ∀ z, total (W z)=M z)
    (unused : ∀ z j, j∉A z → O z j=0)
    (edge : ∀ z j, j∈A z → 2*O z j+variation (W z) j=M z)
    (k : ℕ) (hk : 0<k) (q : I → ℕ) (hq : ∀ j, q j ≤ ∑ z, O z j) :
    let occ := univ.filter (fun z => 0<M z)
    let r := fun z => radius (M z) (A z).card
    let act := occ.filter (fun z => 0<r z)
    let base := fun j => (occ.filter (fun z => j∈A z)).sum (fun z => (M z-r z)/2)
    let u := 2^(k-1)
    (∀ z∈occ, r z = 0 ∨ r z = 2^k) →
    (act.card*k*u < (∑ j, (q j-base j))+max 1 (k-1) ∨ ∀ j, u ∣ q j-base j) →
    ∀ T : Finset I, (∑ j∈T, (q j-base j+u-1)/u) ≤ ∑ z∈act, min k ((A z ∩ T).card) := by
  classical
  intro occ r act base u shape flags
  let B z j := if j∈A z then (M z-r z)/2 else 0
  let g z j := O z j-B z j
  have shape' {z} (hz : z∈act) : r z=2*u := by
    obtain ⟨ho,hr⟩ := mem_filter.mp hz
    have e := (shape z ho).resolve_left (by omega)
    rw [e]
    dsimp [u]
    conv_lhs => rw [show k = (k-1)+1 by omega,pow_succ']
  have equation {z j} (hz : z∈act) (hj : j∈A z) : 2*(B z j)+2*u=M z := by
    have rem := near_radius (M z) (A z).card
    change near _ (r z) _ at rem
    rw [shape' hz] at rem
    have npos := card_pos.mpr (show (A z).Nonempty from ⟨j,hj⟩)
    have e := near_weaken (d:=1) rem (by omega)
    have ev : M z % 2 = 0 := by
      rcases e with e|e <;> simpa [Nat.ModEq,Nat.add_mod] using e
    have le := radius_le (M z) (A z).card
    change r z≤M z at le
    simp only [B,hj,ite_true,shape' hz] at le ⊢
    omega
  have positive {z j} (hg : 0<g z j) : j∈A z := by
    by_contra bad
    simp [g,unused z j bad] at hg
  have ig {z j} (hg : 0<g z j) : z∈act := by
    have hj := positive hg
    have e := edge z j hj
    have hd : O z j > (M z-r z)/2 := by simpa [g,B,hj] using hg
    have le := radius_le (M z) (A z).card
    change r z ≤ M z at le
    simp [act,occ]
    omega
  have cov (j) : q j - base j ≤ ∑ z ∈ act, g z j := by
    have gsum : ∑ z ∈ act, g z j = ∑ z, g z j := sum_subset (subset_univ _) (by
      intro z _ h; by_contra! ne; exact h (ig (Nat.pos_of_ne_zero ne)))
    have bsum : ∑ z∈occ, B z j = ∑ z, B z j := sum_subset (subset_univ _) (by
      intro z _ hh
      have e : M z=0 := by by_contra! h; exact hh (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h⟩)
      simp [B,e])
    have de : (∑ z∈occ, B z j) = base j := by simp [B,base,sum_filter]
    have term := sum_le_sum (s:=univ) (fun z _ => show O z j ≤ B z j+g z j by dsimp [g]; omega)
    rw [sum_add_distrib,←gsum,←bsum,de] at term
    have := hq j
    omega
  have localEq {z j} (hz : z∈act) (hg : 0<g z j) : variation (W z) j+2*g z j = 2*u := by
    have e := edge z j (positive hg)
    have b := equation hz (positive hg)
    dsimp [g] at hg ⊢
    omega
  apply merge_cuts act A k u (max 1 (k-1)) (Nat.two_pow_pos _) g (fun j => q j-base j) cov _ _ flags
  · intro z hz j
    by_cases good : 0<g z j
    · have e := localEq hz good
      exact ⟨by omega,fun _ => positive good⟩
    · exact ⟨(Nat.eq_zero_of_not_pos good) ▸ Nat.zero_le _,fun h => (good h).elim⟩
  · intro z hz
    let J := univ.filter (fun j => 0<g z j)
    have n := near_radius (M z) (A z).card
    change near _ (r z) _ at n
    rw [shape' hz,←ht] at n
    have res := residual_bound (W z) (A:=A z) (J:=J)
      (fun j hj => positive (mem_filter.mp hj).2) (k-1) (g z) n
      (fun j hj => ⟨(mem_filter.mp hj).2,localEq hz (mem_filter.mp hj).2⟩)
    have eq : (∑ j∈J,g z j) = ∑ j,g z j := sum_subset (subset_univ _) (by
      intro j _ hh; by_contra! ne; exact hh (by simp [J,Nat.pos_of_ne_zero ne]))
    rw [eq,show k-1+1=k by omega] at res
    exact res
end
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset PEqualNP.Outside.L_meta_59368.Graph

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
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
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
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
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
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset

noncomputable section
open Classical

variable {c : Nat}

def radiusForAxes (A : Finset (Fin c)) (m : Nat) : Nat :=
  radius m A.card

private def plane (A : Finset (Fin c)) (b : Nat) : Weight (Fin c) :=
  fun S => if S ⊆ A then b else 0

private def indicator (J : Finset (Fin c)) : Weight (Fin c) := plane J 1

private def faceWeight (A J : Finset (Fin c)) (b : Nat) (positive : Bool) : Weight (Fin c) :=
  fun S => if S ⊆ A then
    if positive then b + indicator J S else b + 1 - indicator J S
    else 0

private theorem plane_total (A : Finset (Fin c)) (b : Nat) :
    total (plane A b) = b * 2^A.card := by
  unfold total plane
  rw [← Finset.sum_filter]
  have eq : (univ.filter fun S : Finset (Fin c) => S ⊆ A) = A.powerset := by
    ext S
    simp
  rw [eq]
  simp [card_powerset, Nat.mul_comm]

private theorem indicator_total (J : Finset (Fin c)) :
    total (indicator J) = 2^J.card := by
  simpa only [indicator, Nat.one_mul] using plane_total J 1

private theorem face_total_pos {A J : Finset (Fin c)} (sub : J ⊆ A) (b : Nat) :
    total (faceWeight A J b true) = b * 2^A.card + 2^J.card := by
  rw [← plane_total A b, ← indicator_total J]
  unfold total
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hS : S ⊆ A
  · simp [faceWeight, plane, hS]
  · have hJ : ¬ S ⊆ J := fun e => hS (e.trans sub)
    simp [faceWeight, plane, indicator, hS, hJ]

private theorem face_total_neg {A J : Finset (Fin c)} (sub : J ⊆ A) (b : Nat) :
    total (faceWeight A J b false) + 2^J.card = (b+1) * 2^A.card := by
  rw [← plane_total A (b+1), ← indicator_total J]
  unfold total
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases hS : S ⊆ A
  · by_cases hj : S ⊆ J <;> simp [faceWeight, plane, indicator, hS, hj]
  · have hJ : ¬ S ⊆ J := fun e => hS (e.trans sub)
    simp [faceWeight, plane, indicator, hS, hJ]

private theorem overlap_mass (w : Weight (Fin c)) (j : Fin c) :
    2 * localOverlap w j + variation w j = total w := overlap_variation_total w j

private theorem plane_var (A : Finset (Fin c)) (b : Nat) {j : Fin c} (hj : j ∈ A) :
    variation (plane A b) j = 0 := by
  unfold variation
  apply sum_eq_zero
  intro S _
  simp [jump, plane, insert_subset_iff, hj]

private theorem indicator_pair_mass (J : Finset (Fin c)) (j : Fin c) :
    (∑ S, if j ∈ S then 0 else indicator J S + indicator J (insert j S)) = 2^J.card := by
  rw [← indicator_total J, ← half_total (indicator J) j]
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : j ∈ S
  · simp [half,h]
  · simp [half,h]

private theorem face_var_bound (A J : Finset (Fin c)) (b : Nat) (positive : Bool)
    {j : Fin c} (hj : j ∈ A) :
    variation (faceWeight A J b positive) j ≤ 2^J.card := by
  rw [← indicator_pair_mass J j]
  unfold variation
  apply sum_le_sum
  intro S _
  by_cases h : j ∈ S
  · simp [jump,h]
  · by_cases hs : S ⊆ A
    · have ht : insert j S ⊆ A := insert_subset_iff.mpr ⟨hj,hs⟩
      cases positive <;> by_cases s : S ⊆ J <;> by_cases t : insert j S ⊆ J <;>
        simp [jump,faceWeight,indicator,plane,h,hs,ht,s,t,Nat.dist]
    · have ht : ¬ insert j S ⊆ A := fun e => hs ((subset_insert _ _).trans e)
      simp [jump,faceWeight,h,hs,ht]

private theorem face_var_zero (A J : Finset (Fin c)) (b : Nat) (positive : Bool)
    {j : Fin c} (ha : j ∈ A) (hj : j ∈ J) :
    variation (faceWeight A J b positive) j = 0 := by
  unfold variation
  apply sum_eq_zero
  intro S _
  simp [jump,faceWeight,indicator,plane,insert_subset_iff,ha,hj]

theorem fiberSufficiency (A : Finset (Fin c)) (m k : Nat) (chosen : Finset (Fin c))
    (hk : 0 < k) (sub : chosen ⊆ A) (size : chosen.card ≤ k)
    (dyadic : radiusForAxes A m = 0 ∨ radiusForAxes A m = 2^k) :
    ∃ W : Weight (Fin c), total W = m ∧
      (∀ S, ¬ S ⊆ A → W S = 0) ∧
      (∀ j ∈ A, (m - radiusForAxes A m)/2 ≤ localOverlap W j) ∧
      (0 < radiusForAxes A m → ∀ j ∈ chosen,
        (m - radiusForAxes A m)/2 + 2^(k-1) ≤ localOverlap W j) := by
  let V := 2^A.card
  let p := m % V
  let b := m / V
  have vpos : 0 < V := by dsimp [V]; positivity
  have psmall : p < V := Nat.mod_lt _ vpos
  have decomp : b*V+p=m := by
    simpa [b,p,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div m V
  have defr : radiusForAxes A m = min p (V-p) := rfl
  rcases dyadic with zero | active
  · have pzero : p=0 := by omega
    refine ⟨plane A b, ?_, ?_, ?_, ?_⟩
    · rw [plane_total]
      change b*V=m
      omega
    · intro S hs
      simp [plane,hs]
    · intro j hj
      have hv := overlap_mass (plane A b) j
      rw [plane_var A b hj, plane_total] at hv
      change 2*localOverlap (plane A b) j+0=b*V at hv
      omega
    · omega
  · have radius_le : 2^k ≤ V := by omega
    have k_le : k ≤ A.card := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:Nat))).mp radius_le
    obtain ⟨J, chosenJ, JA, Jcard⟩ := exists_subsuperset_card_eq sub size k_le
    let side : Bool := decide (p ≤ V-p)
    let w := faceWeight A J b side
    have mass : total w=m := by
      by_cases h : p ≤ V-p
      · have plus : total w = b*V+2^J.card := by
          simpa only [w,side,decide_eq_true h] using face_total_pos JA b
        rw [Jcard] at plus
        have rEq : radiusForAxes A m = p := defr.trans (min_eq_left h)
        omega
      · have minus : total w+2^J.card=(b+1)*V := by
          simpa only [w,side,decide_eq_false h] using face_total_neg JA b
        rw [Jcard, Nat.add_mul, Nat.one_mul] at minus
        have rEq : radiusForAxes A m = V-p := defr.trans (min_eq_right (Nat.le_of_not_ge h))
        omega
    refine ⟨w,mass,?_,?_,?_⟩
    · intro S hs
      simp [w,faceWeight,hs]
    · intro j hj
      have var := face_var_bound A J b side hj
      change variation w j ≤ 2^J.card at var
      rw [Jcard] at var
      have eq := overlap_mass w j
      rw [mass] at eq
      omega
    · intro _ j hj
      have zeroVar := face_var_zero A J b side (sub hj) (chosenJ hj)
      change variation w j=0 at zeroVar
      have eq := overlap_mass w j
      rw [mass,zeroVar] at eq
      have two : 2^k = 2*2^(k-1) := by
        rw [show k=k-1+1 by omega, pow_succ]
        simp only [Nat.add_sub_cancel, Nat.mul_comm]
      omega

end
end PEqualNP.Outside.L_meta_59368

namespace PEqualNP.Outside.L_meta_59368
open Finset PEqualNP.Outside.L_meta_59368.Graph
noncomputable section
variable {n c : ℕ}

lemma selected_fibers {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I] [DecidableEq Z]
    (L : Finset Z) (A : Z → Finset I) (d : I → ℕ) (k : ℕ)
    (cut : ∀ T, T.sum d ≤ ∑ z∈L, min k ((A z ∩ T).card)) :
    ∃ U : Z → Finset I, (∀ z, (U z).card ≤ k) ∧
      (∀ z, U z ⊆ A z) ∧ (∀ z, z∉L → U z=∅) ∧
      ∀ j, d j ≤ (univ.filter (fun z => j∈U z)).card := by
  let b (z : Z) := if z ∈ L then k else 0
  have hall (T : Finset I) : T.sum d ≤ ∑ z, min (b z) (T.filter (·∈A z)).card := by
    apply (cut T).trans_eq
    have eq z : min (b z) (T.filter (·∈A z)).card = if z∈L then min k (A z ∩ T).card else 0 := by
      by_cases hz : z∈L <;> simp [b,hz,Finset.filter_mem_eq_inter,inter_comm]
    simp_rw [eq]
    rw [←sum_filter]
    simp
  obtain ⟨U,cap,eligible,cover⟩ := allocateVariable (fun j z => j∈A z) b d (fun T => by convert hall T using 1; congr!)
  refine ⟨U,fun z => (cap z).trans (by dsimp [b]; split <;> omega),fun z j hj => eligible z j hj,?_,cover⟩
  intro z hz
  have hc := cap z
  simpa [b,hz] using hc

private lemma ceil_covers (a u : ℕ) (hu : 0<u) : a ≤ (a+u-1)/u*u := by
  have m := Nat.mod_lt (a+u-1) hu
  have eq := Nat.div_add_mod' (a+u-1) u
  omega

def recipe (c : ℕ) := ∀ (A : Finset (Fin c)) (m k : Nat) (chosen : Finset (Fin c))
  (_hk : 0<k) (_hs : chosen ⊆ A) (_hc : chosen.card ≤ k)
  (_res : radius m A.card = 0 ∨ radius m A.card = 2^k),
  ∃ W : Weight (Fin c), total W = m ∧ (∀ S, ¬ S ⊆ A → W S = 0) ∧
    (∀ j ∈ A, (m-radius m A.card)/2 ≤ localOverlap W j) ∧
    (0<radius m A.card → ∀ j∈chosen, (m-radius m A.card)/2+2^(k-1) ≤ localOverlap W j)

theorem cover_suffices (localBuild : recipe c)
    (a : Fin n → Fin c) (onto : Function.Surjective a) (M : Row n → ℕ)
    (fixed : ∀ z, normal a z ≠ z → M z=0) (k : ℕ) (hk : 0<k) (q : Fin c → ℕ) :
    let occ := univ.filter (fun z => 0<M z)
    let r := fun z => radius (M z) (axes a z).card
    let act := occ.filter (fun z => 0<r z)
    let base := fun j => (occ.filter (fun z => j∈axes a z)).sum (fun z => (M z-r z)/2)
    let u := 2^(k-1)
    (∀ z∈occ, r z = 0 ∨ r z = 2^k) →
    (∀ T : Finset (Fin c), (∑ j∈T, (q j-base j+u-1)/u) ≤ ∑ z∈act, min k ((axes a z ∩ T).card)) →
    ∃ w, canon a w=M ∧ ∀ j,q j ≤ flipMass a w j := by
  classical
  intro occ r act base u shape fit
  obtain ⟨U,Ucard,Usub,Uinactive,Ucover⟩ := selected_fibers act (axes a) (fun j => (q j-base j+u-1)/u) k fit
  have shape' z : r z=0 ∨ r z=2^k := by
    by_cases hz : z∈occ
    · exact shape z hz
    · have hm : M z=0 := by simp [occ] at hz; omega
      left; simp [r,hm,radius]
  choose W mass supp baseline bonus using fun z => localBuild (axes a z) (M z) k (U z) hk (Usub z) (Ucard z) (shape' z)
  have support z S (bad : ¬(normal a z=z ∧ S⊆axes a z)) : W z S=0 := by
    by_cases ne : normal a z=z
    · exact supp z S (fun sub => bad ⟨ne,sub⟩)
    · have hmass := (mass z).trans (fixed z ne)
      have low : W z S ≤ total (W z) := single_le_sum (f:=W z) (fun _ _ => Nat.zero_le _) (mem_univ _)
      omega
  let w := glue a W
  have fw (z) : fiberWeight a w z=W z := fiberWeight_glue onto W support z
  refine ⟨w,funext (fun z => ((fiberWeight_total onto w z).symm.trans (by rw [fw]; exact mass z))),?_⟩
  intro j
  rw [flipMass_split onto w]
  simp_rw [fw]
  let B z := if j∈axes a z then (M z-r z)/2 else 0
  have per z : B z + (if j∈U z then u else 0) ≤ localOverlap (W z) j := by
    by_cases sel : j∈U z
    · have hz : z∈act := by by_contra bad; simp [Uinactive z bad] at sel
      simp only [B,Usub z sel,sel,ite_true]
      exact bonus z (mem_filter.mp hz).2 j sel
    · by_cases ax : j∈axes a z
      · simpa only [B,sel,ax,ite_false,ite_true,Nat.add_zero,r] using baseline z j ax
      · simp only [B,sel,ax,ite_false,Nat.zero_add,Nat.zero_le]
  have bs : (∑ z∈occ, B z) = ∑ z, B z := sum_subset (subset_univ _) (by
    intro z _ bad
    have hm : M z=0 := by simp [occ] at bad; omega
    simp [B,hm])
  have b0 : (∑ z∈occ,B z)=base j := by simp [B,base,sum_filter]
  have ss := sum_le_sum (s:=univ) (fun z _ => per z)
  rw [sum_add_distrib,←bs,b0,←sum_filter, sum_const,nsmul_eq_mul] at ss
  change base j + (univ.filter (fun z => j∈U z)).card*u ≤ _ at ss
  have cover := Nat.mul_le_mul_right u (Ucover j)
  have floor := ceil_covers (q j-base j) u (Nat.two_pow_pos _)
  omega

theorem cover_necessary {a : Fin n → Fin c} (onto : Function.Surjective a)
    (M : Row n → ℕ) (k : ℕ) (hk : 0<k) (q : Fin c → ℕ)
    (w : Row n → ℕ) (hm : canon a w = M) (cover : ∀ j, q j ≤ flipMass a w j) :
    let occ := univ.filter (fun z => 0<M z)
    let r := fun z => radius (M z) (axes a z).card
    let act := occ.filter (fun z => 0<r z)
    let base := fun j => (occ.filter (fun z => j∈axes a z)).sum (fun z => (M z-r z)/2)
    let u := 2^(k-1)
    (∀ z∈occ, r z = 0 ∨ r z = 2^k) →
    (act.card*k*u < (∑ j, (q j-base j))+max 1 (k-1) ∨ ∀ j, u ∣ q j-base j) →
    ∀ T : Finset (Fin c), (∑ j∈T, (q j-base j+u-1)/u) ≤ ∑ z∈act, min k ((axes a z ∩ T).card) := by
  let V := fiberWeight a w
  have mass (z) : total (V z)=M z := (fiberWeight_total onto w z).trans (congrFun hm z)
  apply fiber_necessity V (axes a) M (fun z => localOverlap (V z)) mass _ _ k hk q
  · intro j
    simpa only [V,←flipMass_split onto w] using cover j
  · intro z j notax
    unfold localOverlap
    apply sum_eq_zero
    intro S _
    have bad : ¬ insert j S ⊆ axes a z := fun h => notax (h (mem_insert_self ..))
    simp [V,fiberWeight,bad]
  · intro z j _
    exact (overlap_variation_total (V z) j).trans (mass z)
end
end PEqualNP.Outside.L_meta_59368

open Finset PEqualNP.Outside.L_meta_59368 PEqualNP.Outside.L_meta_59368.Graph

namespace PEqualNP.Outside.L_meta_59368
theorem general : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
    ∀ k : Nat, 0 < k → (∀ z ∈ occ, r z = 0 ∨ r z = 2^k) →
      let active := occ.filter (fun z => 0 < r z)
      let unit := 2^(k-1)
      let smallLoss := fun q : Fin c → Nat =>
        active.card * k * unit < (∑ j, (q j - base j)) + max 1 (k-1)
      let aligned := fun q : Fin c → Nat => ∀ j, unit ∣ (q j - base j)
      let fits := fun q : Fin c → Nat =>
        ∀ T : Finset (Fin c), T.sum (fun j => (q j-base j+unit-1)/unit) ≤
          active.sum (fun z => min k ((axes z ∩ T).card))
      (∀ q : Fin c → Nat, (smallLoss q ∨ aligned q) →
        ((∃ w : W → Nat, canonMass w = M ∧ ∀ j, q j ≤ overlap w j) ↔ fits q)) ∧
      ∀ D : Nat, (smallLoss (fun _ => D) ∨ aligned (fun _ => D)) →
        ((∃ w : W → Nat, canonMass w = M ∧ valid D w) ↔
          fits (fun _ => D) ∧ ∀ f g, comparable f g → D ≤ dist M f g)) := by
  classical
  have build : ∀ c, recipe c := fun _ => fiberSufficiency
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist low overlap localAxes M fixed occ volume r base k hk shape active unit smallLoss aligned fits
  have hcomp : comp = fiber color := by funext j; ext i; simp [comp]
  have hnorm : norm = normal color := by funext x; ext i; simp [norm,hcomp]
  have hdelta : delta = changeAt color := by funext f j; simp [delta,hcomp,changeAt,PEqualNP.Outside.L_meta_59368.Graph.val]
  have hm : canonMass = canon color := by
    funext w z
    dsimp only [canonMass,canon]
    rw [hnorm]
    congr!
  have hc : comparable = fun f g => compared raw need f g ∧ changeAt color f=changeAt color g := by
    funext f g
    simp only [comparable,compared,hdelta,and_assoc]
  have hd : dist = distance := by funext w f g; dsimp only [dist,distance]; congr!
  have hA : localAxes = axes color := by funext z; ext j; simp [localAxes,axes,hcomp]
  have ho : overlap = flipMass color := by
    funext w j
    dsimp only [overlap,low,flipMass]
    rw [hcomp]
    simp only [sum_filter]
    congr!
  have hfixed : ∀ z, normal color z ≠ z → M z=0 := by simpa only [hnorm] using fixed
  let R (z : Row n) := radius (M z) (axes color z).card
  let O : Finset (Row n) := univ.filter (fun z => 0 < M z)
  let L := O.filter (fun z => 0 < R z)
  let B (j : Fin c) := (O.filter (fun z => j∈axes color z)).sum (fun z => (M z-R z)/2)
  have eO : occ=O := by ext x; simp [occ,O]
  have eR : r=R := by funext z; simp only [r,volume,hA,R,radius]
  have eL : active=L := by ext z; simp only [active,L,eO,eR,mem_filter]
  have eB : base=B := by funext j; simp only [base,B,eO,eR,hA]; congr!
  have hshape : ∀ z ∈ O, R z=0 ∨ R z=2^k := by simpa only [eO,eR] using shape
  have cover (q : Fin c → ℕ) (mode : smallLoss q ∨ aligned q) :
      (∃ w, canon color w=M ∧ ∀ j, q j ≤ flipMass color w j) ↔ fits q := by
    have m : L.card*k*2^(k-1) < (∑ j,(q j-B j))+max 1 (k-1) ∨ ∀ j, 2^(k-1) ∣ q j-B j := by
      simpa only [smallLoss,aligned,unit,eB,eL] using mode
    constructor
    · rintro ⟨w,hw,hj⟩
      have required := cover_necessary onto M k hk q w hw hj hshape m
      dsimp only [fits]
      rw [eL,eB,hA]
      intro T
      convert required T using 1; congr!
    · intro f
      dsimp only [fits] at f
      rw [eL,eB,hA] at f
      exact cover_suffices (build c) color onto M hfixed k hk q hshape (fun T => by convert f T using 1; congr!)
  refine ⟨?_,?_⟩
  · intro q mode
    simpa only [hm,ho] using cover q mode
  · intro D mode
    have varg (w : W → ℕ) : valid D w ↔ (∀ j, D ≤ flipMass color w j) ∧
        ∀ f g, compared raw need f g → D ≤ distance w f g :=
      valid_iff_distanceBounds E color sorted onto conn D w
    have hr : ∀ f ∈ raw ∪ need, regular color f := by
      convert graph_regular E color conn using 1
      congr!
    have regs {f g} (h : compared raw need f g) : regular color f ∧ regular color g :=
      ⟨hr _ (mem_union_right _ h.1), hr _ (mem_union.mpr (h.2.imp_right And.left))⟩
    simp only [hm,varg,hc,hd]
    constructor
    · rintro ⟨w,hw,hj,hfg⟩
      refine ⟨(cover _ mode).mp ⟨w,hw,hj⟩,?_⟩
      rintro f g ⟨cmp,eq⟩
      rw [←hw,distanceTransport color w (regs cmp).1 (regs cmp).2 eq]
      exact hfg f g cmp
    · rintro ⟨fit,hfg⟩
      obtain ⟨w,hw,hj⟩ := (cover _ mode).mpr fit
      refine ⟨w,hw,hj,?_⟩
      intro f g cmp
      by_cases eq : changeAt color f = changeAt color g
      · rw [←distanceTransport color w (regs cmp).1 (regs cmp).2 eq,hw]
        exact hfg f g ⟨cmp,eq⟩
      · obtain ⟨j,ne⟩ := Function.ne_iff.mp eq
        exact (hj j).trans (distanceOfDelta color onto w (regs cmp).1 (regs cmp).2 j ne)

end PEqualNP.Outside.L_meta_59368
namespace PEqualNP.Outside.L_meta_59368
open Finset
private theorem cut_balance {Z I : Type} [DecidableEq Z] [DecidableEq I]
    (P : Finset Z) (A : Z → Finset I) (d k : ℕ) :
    let L := P.filter (fun z => d < (A z).card)
    let B := fun j => (P.filter (fun z => (A z).card ≤ d ∧ j ∈ A z)).card
    (∀ T : Finset I, T.sum (fun j => k-B j) ≤ L.sum (fun z => min d ((A z ∩ T).card))) ↔
    ∀ T : Finset I, k*T.card ≤ P.sum (fun z => min d ((A z ∩ T).card)) := by
  classical
  intro L B
  let C := fun (T : Finset I) => L.sum (fun z => min d ((A z ∩ T).card))
  have split (T : Finset I) : P.sum (fun z => min d ((A z ∩ T).card)) = C T + T.sum B := by
    have hb : T.sum B = P.sum (fun z => if (A z).card ≤ d then (A z ∩ T).card else 0) := by
      simp only [B,card_filter];rw [Finset.sum_comm];apply sum_congr rfl;intro z _
      by_cases hz : (A z).card ≤ d <;> simp [hz,inter_comm]
    rw [hb]; simp only [C,L,sum_filter,← sum_add_distrib];apply sum_congr rfl;intro z _
    by_cases hz : (A z).card ≤ d
    · simp [hz,not_lt.mpr hz,min_eq_right ((card_le_card inter_subset_left).trans hz)]
    · simp [hz,lt_of_not_ge hz]
  constructor
  · intro h T;rw [split]
    have hb : ∑ _j ∈ T, k ≤ ∑ j ∈ T, ((k-B j)+B j) := by apply sum_le_sum;intro j _;omega
    rw [sum_add_distrib] at hb; simpa [mul_comm] using hb.trans (Nat.add_le_add_right (h T) (T.sum B))
  · intro h T
    let U := T.filter (fun j => B j ≤ k)
    have le : U ⊆ T := filter_subset ..
    have key := h U;rw [split] at key
    have eq : U.sum (fun j => k-B j) + U.sum B = k*U.card := by
      rw [← sum_add_distrib];calc
        _ = ∑ _j ∈ U, k := by apply sum_congr rfl;intro j hj;exact Nat.sub_add_cancel (mem_filter.mp hj).2
        _ = _ := by simp [mul_comm]
    have hU : U.sum (fun j => k-B j) = T.sum (fun j => k-B j) := by
      apply sum_subset le;intro j hj hnj;have := (mem_filter.not.mp hnj);dsimp [U] at hnj
      have hn : ¬B j ≤ k := fun he => hnj (mem_filter.mpr ⟨hj,he⟩);omega
    rw [← hU];apply (show U.sum (fun j => k-B j) ≤ C U by omega).trans
    apply sum_le_sum;intro z _;exact min_le_min_left _ (card_le_card (inter_subset_inter_left le))

private theorem radius_flat (s d : ℕ) : radius (2 * 2^s) d = if d ≤ s+1 then 0 else 2*2^s := by
  have hh : 2*2^s = 2^(s+1) := by rw [pow_succ];omega
  by_cases hd : d ≤ s+1
  · rw [if_pos hd,radius,hh,Nat.mod_eq_zero_of_dvd (pow_dvd_pow _ hd)];simp
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1+1 ≤ d by omega)
    rw [pow_succ,← hh] at h
    have hp : 0 < 2^s := by positivity
    rw [if_neg hd,radius,Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]

end PEqualNP.Outside.L_meta_59368
open PEqualNP.Outside.L_meta_59368 in
set_option maxHeartbeats 2500000 in
theorem PEqualNP.Outside.L_meta_59368 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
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
  ∀ (s k : Nat) (P : Finset W) (_hP : ∀ z ∈ P, norm z = z),
    let H : Nat := 2^s
    let M := fun z : W => if z ∈ P then 2*H else 0
    (∃ w : W → Nat, canonMass w = M ∧ valid (k*H) w) ↔
    (∀ f g, comparable f g → k*H ≤ dist M f g) ∧
    ∀ T : Finset (Fin c), k*T.card ≤
      P.sum (fun z => min (s+1) ((T.filter (fun j => Disjoint z (comp j))).card))) := by
  classical
  intro n c E color sorted onto conn W bit neg same raw need keeps valid comp norm delta canonMass comparable dist s k P fixed H M
  let A (z : W) := letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; Finset.univ.filter (fun j : Fin c => Disjoint z (comp j))
  let R (z : W) := radius (M z) (A z).card
  let O := letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; Finset.univ.filter (fun z : W => 0 < M z)
  let active := letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; O.filter (fun z => 0 < R z)
  let L := P.filter (fun z => s+1 < (A z).card)
  let B (j : Fin c) := (P.filter (fun z => (A z).card ≤ s+1 ∧ j ∈ A z)).card
  let base (j : Fin c) := letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; (O.filter (fun z => j ∈ A z)).sum (fun z => (M z-R z)/2)
  have pos : 0 < H := by dsimp [H];positivity
  have eo : O = P := by ext z;by_cases hz : z ∈ P <;> simp [O,M,hz,pos]
  have rad (z) (hz : z ∈ P) : R z = if (A z).card ≤ s+1 then 0 else 2*H := by
    simpa only [R,M,if_pos hz,H] using radius_flat s (A z).card
  have el : active = L := by
    dsimp only [active,L];rw [eo]; ext z; simp only [Finset.mem_filter];by_cases hz : z ∈ P
    · simp only [hz,true_and,rad z hz];by_cases hd : (A z).card ≤ s+1 <;> simp [hd,not_lt.mpr,pos] <;> omega
    · simp [hz]
  have eb (j) : base j = B j * H := by
    dsimp only [base,B]; rw [eo, Finset.card_filter,Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl;intro z hz
    rw [rad z hz];by_cases hd : (A z).card ≤ s+1 <;> by_cases hj : j ∈ A z <;> simp [M,hz,hd,hj]
  have supp : ∀ z, norm z ≠ z → M z = 0 := by
    intro z h;have hz : z ∉ P := fun hz => h (fixed z hz);simp [M,hz]
  have shape : ∀ z ∈ O, R z = 0 ∨ R z = 2^(s+1) := by
    rw [eo];intro z hz;rw [rad z hz];split <;> simp [H,pow_succ,Nat.mul_comm]
  have mode : ∀ j, 2^((s+1)-1) ∣ k*H-base j := by
    intro j;rw [eb,←Nat.sub_mul];simp [H]
  have result := (general n c E color sorted onto conn M supp (s+1) (by omega) shape).2 (k*H) (Or.inr mode)
  let fits : Prop := letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable; ∀ T : Finset (Fin c), T.sum (fun j => (k*H-base j+H-1)/H) ≤ active.sum (fun z => min (s+1) ((A z ∩ T).card))
  change (∃ w, canonMass w = M ∧ valid (k*H) w) ↔ fits ∧ (∀ f g, comparable f g → k*H ≤ dist M f g) at result
  have hf : fits ↔ (∀ T : Finset (Fin c), T.sum (fun j => (k*H-base j+H-1)/H) ≤ active.sum (fun z => min (s+1) ((A z ∩ T).card))) := by unfold fits; congr!
  rw [hf] at result
  have div (j) : (k*H-base j+H-1)/H = k-B j := by
    rw [eb,← Nat.sub_mul, Nat.add_sub_assoc (by omega : 1 ≤ H),Nat.mul_comm (k-B j) H,Nat.mul_add_div pos,Nat.div_eq_of_lt (by omega)];simp
  rw [el] at result
  simp only [div] at result
  have cuts := cut_balance P A (s+1) k
  dsimp only at cuts
  have eq (z : W) (T : Finset (Fin c)) : A z ∩ T = T.filter (fun j => Disjoint z (comp j)) := by ext j; simp [A,and_comm]
  rw [result,cuts,and_comm];simp only [eq];congr!
