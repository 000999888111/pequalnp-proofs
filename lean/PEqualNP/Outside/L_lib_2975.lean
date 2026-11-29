import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2975_aux

namespace Co2975Blocks

open Finset

def extend {N T : ℕ} (read : Fin T → Fin N) (i : Fin (T+N)) : Fin N :=
  if before : i.val < T then read ⟨i.val,before⟩ else
    ⟨i.val - T, by have hi := i.isLt; omega⟩

theorem extend_at {N T : ℕ} (read : Fin T → Fin N) (i : Fin T) :
    extend read (i.castAdd N) = read i := by
  simp [extend,i.isLt]

theorem extend_onto {N T : ℕ} (read : Fin T → Fin N) : Function.Surjective (extend read) := by
  intro x
  refine ⟨⟨T+x.val,by exact Nat.add_lt_add_left x.isLt T⟩,?_⟩
  have later : ¬ T+x.val < T := by omega
  apply Fin.ext
  simp [extend,later]

def fiber {N T : ℕ} (word : Fin T → Fin N) (x : Fin N) : Finset (Fin T) :=
  univ.filter (fun i => word i = x)

def occ {N T : ℕ} (word : Fin T → Fin N) (x : Fin N) : ℕ := (fiber word x).card

def blocks {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) : Finset ℕ :=
  (fiber word x).image (fun i => i.val / l)

def blockIndices (T l : ℕ) : Finset ℕ :=
  (univ : Finset (Fin T)).image (fun i => i.val / l)

def positions (T l b : ℕ) : Finset (Fin T) :=
  univ.filter (fun i => i.val / l = b)

def near {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) : Finset (Fin N) :=
  ((blocks word l x).biUnion (positions T l)).image word

theorem occ_sum {N T : ℕ} (word : Fin T → Fin N) : (∑ x, occ word x) = T := by
  have grouped := Finset.sum_fiberwise (univ : Finset (Fin T)) word (fun _ => (1 : ℕ))
  simpa [occ,fiber,Finset.sum_const] using grouped

theorem mem_blocks {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (i : Fin T) :
    i.val / l ∈ blocks word l (word i) :=
  mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem blocks_in {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) :
    blocks word l x ⊆ blockIndices T l := by
  intro b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp hb
  exact mem_image_of_mem _ (mem_univ i)

theorem blocks_nonempty {N T : ℕ} {word : Fin T → Fin N}
    (surj : Function.Surjective word) (l : ℕ) (x : Fin N) : (blocks word l x).Nonempty := by
  obtain ⟨i,rfl⟩ := surj x
  exact ⟨i.val/l,mem_blocks word l i⟩

theorem blocks_card {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x : Fin N) :
    (blocks word l x).card ≤ occ word x := Finset.card_image_le

theorem positions_card (T l b : ℕ) (pos : 0 < l) : (positions T l b).card ≤ l := by
  let residue (x : Fin T) : Fin l := ⟨x.val % l,Nat.mod_lt _ pos⟩
  have injective : Set.InjOn residue (positions T l b : Set (Fin T)) := by
    intro i hi j hj same
    have pi : i.val / l = b := (mem_filter.mp hi).2
    have pj : j.val / l = b := (mem_filter.mp hj).2
    have rem : i.val % l = j.val % l := congrArg (fun t : Fin l => t.val) same
    apply Fin.ext
    calc
      i.val = l*(i.val/l) + i.val % l := (Nat.div_add_mod _ _).symm
      _ = l*(j.val/l) + j.val % l := by rw [pi,pj,rem]
      _ = j.val := Nat.div_add_mod _ _
  simpa using Finset.card_le_card_of_injOn (t := (univ : Finset (Fin l))) residue
    (fun _ _ => mem_univ _) injective

theorem near_card {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (pos : 0 < l) (x : Fin N) :
    (near word l x).card ≤ (blocks word l x).card*l := by
  calc
    _ ≤ ((blocks word l x).biUnion (positions T l)).card := Finset.card_image_le
    _ ≤ ∑ b ∈ blocks word l x, (positions T l b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ blocks word l x, l := Finset.sum_le_sum fun b _ => positions_card T l b pos
    _ = _ := by simp [Finset.sum_const]

theorem near_of_intersect {N T : ℕ} (word : Fin T → Fin N) (l : ℕ) (x y : Fin N)
    (intersect : ¬ Disjoint (blocks word l x) (blocks word l y)) : y ∈ near word l x := by
  classical
  by_contra outside
  apply intersect
  apply Finset.disjoint_left.mpr
  intro b bx yb
  obtain ⟨i,hi,ib⟩ := mem_image.mp yb
  have fromY : word i = y := (mem_filter.mp hi).2
  have inside : i ∈ (blocks word l x).biUnion (positions T l) :=
    mem_biUnion.mpr ⟨b,bx,mem_filter.mpr ⟨mem_univ _,ib⟩⟩
  exact outside (mem_image.mpr ⟨i,inside,fromY⟩)

theorem bounds {N p T : ℕ} (hN : 16*(p+1) ≤ N) (hT : T ≤ p*N) :
    let S := p+1
    let l := N/(8*S)
    0 < l ∧ T ≤ 16*S^2*l ∧ (8*S)*l ≤ N ∧ T+N ≤ S*N := by
  dsimp only
  set S := p+1 with eqS
  set l := N/(8*S) with eql
  have cost : T+N ≤ S*N := by
    calc
      _ ≤ p*N+N := Nat.add_le_add_right hT N
      _ = _ := by rw [eqS]; ring
  have base : 0 < 8*S := by rw [eqS]; positivity
  have first : 1 ≤ l := by
    rw [eql,Nat.le_div_iff_mul_le base,one_mul]
    have le : 8*S ≤ 16*S := Nat.mul_le_mul_right S (by decide)
    exact le.trans hN
  have u : l+1 ≤ 2*l := by omega
  have Nbound : N ≤ 16*S*l := by
    calc
      N ≤ (l+1)*(8*S) :=
        ((Nat.div_lt_iff_lt_mul base).mp (by rw [← eql]; exact Nat.lt_succ_self l)).le
      _ ≤ (2*l)*(8*S) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨first,?_ ,?_ ,cost⟩
  · calc
      T ≤ T+N := Nat.le_add_right _ _
      _ ≤ S*N := cost
      _ ≤ S*(16*S*l) := Nat.mul_le_mul_left S Nbound
      _ = _ := by ring
  · rw [eql,Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

end Co2975Blocks

namespace Co2975Pairs

open Finset
open scoped BigOperators Classical

theorem light_bound {α : Type*} (all : Finset α) (occ : α → ℕ) (S : ℕ)
    (hS : 0 < S) (total : ∑ x ∈ all, occ x ≤ S * all.card) :
    all.card ≤ 2 * (all.filter (fun x => occ x ≤ 2 * S)).card := by
  let heavy := all.filter (fun x => ¬ occ x ≤ 2 * S)
  have part : (all.filter (fun x => occ x ≤ 2 * S)).card + heavy.card = all.card :=
    Finset.card_filter_add_card_filter_not (s := all) (fun x => occ x ≤ 2 * S)
  have cost : heavy.card * (2 * S) ≤ S * all.card := calc
    _ = ∑ _x ∈ heavy, 2 * S := by simp
    _ ≤ ∑ x ∈ heavy, occ x := Finset.sum_le_sum (fun x hx =>
      Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2))
    _ ≤ ∑ x ∈ all, occ x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := total
  have half : 2 * heavy.card ≤ all.card := by
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_right bad hS
    nlinarith only [strict, cost]
  omega

private theorem filter_count {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem pair_bound {α β : Type*} (N : ℕ) (light : Finset α)
    (blocks : α → Finset β) (near : α → Finset α)
    (large : N ≤ 2 * light.card)
    (nearBound : ∀ x ∈ light, 4 * (near x).card ≤ N)
    (covers : ∀ x ∈ light, ∀ y ∈ light, ¬ Disjoint (blocks x) (blocks y) → y ∈ near x) :
    N ^ 2 ≤ 8 * ((light ×ˢ light).filter
      (fun p => Disjoint (blocks p.1) (blocks p.2))).card := by
  let row := fun x => light.filter (fun y => Disjoint (blocks x) (blocks y))
  have each (x : α) (hx : x ∈ light) : N ≤ 4 * (row x).card := by
    let bad := light.filter (fun y => ¬ Disjoint (blocks x) (blocks y))
    have small : bad.card ≤ (near x).card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyL, collide⟩ := Finset.mem_filter.mp hy
      exact covers x hx y hyL collide
    have part : (row x).card + bad.card = light.card :=
      Finset.card_filter_add_card_filter_not (s := light) (fun y => Disjoint (blocks x) (blocks y))
    have cap := nearBound x hx
    omega
  have aggregate : light.card * N ≤ 4 * (∑ x ∈ light, (row x).card) := calc
    _ = ∑ _x ∈ light, N := by simp
    _ ≤ ∑ x ∈ light, 4 * (row x).card := Finset.sum_le_sum each
    _ = _ := by rw [Finset.mul_sum]
  have pair_count : (∑ x ∈ light, (row x).card) =
      ((light ×ˢ light).filter (fun p => Disjoint (blocks p.1) (blocks p.2))).card := by
    rw [filter_count (light ×ˢ light), Finset.sum_product]
    exact Finset.sum_congr rfl (fun x _ => filter_count light (fun y => Disjoint (blocks x) (blocks y)))
  rw [← pair_count]
  have scaled := Nat.mul_le_mul_right N large
  nlinarith only [scaled, aggregate]

end Co2975Pairs

namespace Co2975Colors

open scoped BigOperators

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def pairs (L : Finset α) (blocks : α → Finset β) : Finset (α × α) :=
  (L ×ˢ L).filter fun p => Disjoint (blocks p.1) (blocks p.2)

def red (L : Finset α) (blocks : α → Finset β) (C : Finset β) : Finset α :=
  L.filter fun x => blocks x ⊆ C

def blue (L : Finset α) (blocks : α → Finset β) (C : Finset β) : Finset α :=
  L.filter fun x => Disjoint (blocks x) C

private theorem filtered_count {γ : Type*} (T : Finset γ) (P : γ → Prop) [DecidablePred P] :
    (T.filter P).card = ∑ a ∈ T, if P a then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

/-- Color the first block red, the second blue, and vary every remaining color freely. -/
private theorem many_colorings (F X Y : Finset β) {K : ℕ} (hX : X ⊆ F) (hY : Y ⊆ F)
    (apart : Disjoint X Y) (size : (X ∪ Y).card ≤ K) :
    F.powerset.card ≤ 2 ^ K * (F.powerset.filter (fun C => X ⊆ C ∧ Disjoint Y C)).card := by
  classical
  let R := F \ (X ∪ Y)
  have sub : X ∪ Y ⊆ F := Finset.union_subset hX hY
  have cardR : R.card = F.card - (X ∪ Y).card := Finset.card_sdiff_of_subset sub
  have cardSum : F.card = (X ∪ Y).card + R.card := by
    have bound := Finset.card_le_card sub
    omega
  have recover (T : Finset β) (hT : T ⊆ R) : (X ∪ T) \ X = T := by
    ext b
    constructor
    · intro hb
      obtain ⟨inside,notX⟩ := Finset.mem_sdiff.mp hb
      exact (Finset.mem_union.mp inside).resolve_left notX
    · intro hb
      have unused := (Finset.mem_sdiff.mp (hT hb)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb,
        fun hx => unused (Finset.mem_union_left _ hx)⟩
  have many : R.powerset.card ≤
      (F.powerset.filter (fun C => X ⊆ C ∧ Disjoint Y C)).card := by
    apply Finset.card_le_card_of_injOn (fun T => X ∪ T)
    · intro T hT
      have inR := Finset.mem_powerset.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hX ?_),
        Finset.subset_union_left, Finset.disjoint_left.mpr ?_⟩
      · intro b hb
        exact (Finset.mem_sdiff.mp (inR hb)).1
      · intro b hy covered
        rcases Finset.mem_union.mp covered with hx | ht
        · exact Finset.disjoint_left.mp apart hx hy
        · exact (Finset.mem_sdiff.mp (inR ht)).2 (Finset.mem_union_right _ hy)
    · intro T hT U hU eq
      have undo := congrArg (fun C : Finset β => C \ X) eq
      exact (recover T (Finset.mem_powerset.mp hT)).symm.trans
        (undo.trans (recover U (Finset.mem_powerset.mp hU)))
  rw [Finset.card_powerset] at many ⊢
  calc
    2 ^ F.card = 2 ^ (X ∪ Y).card * 2 ^ R.card := by rw [cardSum, pow_add]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) size) many

private theorem pairs_at (L : Finset α) (blocks : α → Finset β) (C : Finset β) :
    (pairs L blocks).filter (fun p => blocks p.1 ⊆ C ∧ Disjoint (blocks p.2) C) =
      red L blocks C ×ˢ blue L blocks C := by
  ext p
  simp only [pairs, red, blue, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,inC,outC⟩
    exact ⟨⟨h₁,inC⟩,h₂,outC⟩
  · rintro ⟨⟨h₁,inC⟩,h₂,outC⟩
    exact ⟨⟨⟨h₁,h₂⟩,Finset.disjoint_left.mpr (fun {_} hx hy =>
      Finset.disjoint_left.mp outC hy (inC hx))⟩,inC,outC⟩

theorem exists_coloring (L : Finset α) (F : Finset β) (blocks : α → Finset β) (S : ℕ)
    (contained : ∀ x ∈ L, blocks x ⊆ F) (nonempty : ∀ x ∈ L, (blocks x).Nonempty)
    (small : ∀ x ∈ L, (blocks x).card ≤ 2 * S) :
    ∃ C ⊆ F, Disjoint (red L blocks C) (blue L blocks C) ∧
      (pairs L blocks).card ≤ 2 ^ (4 * S) * (red L blocks C).card * (blue L blocks C).card := by
  classical
  let E := pairs L blocks
  let T := F.powerset
  let k : ℕ := 2 ^ (4 * S)
  let fits (p : α × α) (C : Finset β) := blocks p.1 ⊆ C ∧ Disjoint (blocks p.2) C
  let score (C : Finset β) := (red L blocks C).card * (blue L blocks C).card
  have byPair (p : α × α) (hp : p ∈ E) :
      T.card ≤ k * (T.filter (fits p)).card := by
    obtain ⟨names,apart⟩ := Finset.mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp names
    apply many_colorings F _ _ (contained _ h₁) (contained _ h₂) apart
    have bound := Finset.card_union_le (blocks p.1) (blocks p.2)
    have a := small _ h₁
    have b := small _ h₂
    omega
  have swap :
      (∑ p ∈ E, (T.filter (fits p)).card) = ∑ C ∈ T, score C := by
    calc
      _ = ∑ p ∈ E, ∑ C ∈ T, if fits p C then 1 else 0 :=
        Finset.sum_congr rfl fun p _ => filtered_count T (fits p)
      _ = ∑ C ∈ T, ∑ p ∈ E, if fits p C then 1 else 0 := Finset.sum_comm
      _ = ∑ C ∈ T, score C := by
        apply Finset.sum_congr rfl
        intro C _
        rw [← filtered_count E (fun p => fits p C)]
        change ((pairs L blocks).filter _).card = (red L blocks C).card * (blue L blocks C).card
        rw [pairs_at, Finset.card_product]
  have total : T.card * E.card ≤ k * ∑ C ∈ T, score C := by
    calc
      _ = ∑ _p ∈ E, T.card := by simp [nsmul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ p ∈ E, k * (T.filter (fits p)).card := Finset.sum_le_sum byPair
      _ = _ := by rw [← Finset.mul_sum, swap]
  have hasColor : T.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset F)⟩
  have best : ∃ C ∈ T, E.card ≤ k * score C := by
    by_contra! failure
    have strict : (∑ C ∈ T, k * score C) < ∑ _C ∈ T, E.card :=
      Finset.sum_lt_sum_of_nonempty hasColor failure
    rw [← Finset.mul_sum] at strict
    have contradiction : k * (∑ C ∈ T, score C) < T.card * E.card := by
      simpa [nsmul_eq_mul] using strict
    exact (not_lt_of_ge total) contradiction
  obtain ⟨C,allowed,bound⟩ := best
  refine ⟨C,Finset.mem_powerset.mp allowed,Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hy
    obtain ⟨name,covered⟩ := Finset.mem_filter.mp hx
    obtain ⟨b,member⟩ := nonempty x name
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hy).2 member (covered member)
  · simpa only [E, k, score, Nat.mul_assoc] using bound

end Co2975Colors

namespace Co2975Exact

open Finset Co2975Blocks Co2975Pairs Co2975Colors

set_option maxHeartbeats 800000 in
theorem certify (N p T : ℕ) (hN : 16*(p+1) ≤ N) (hT : T ≤ p*N)
    (readName : Fin T → Fin N) :
    let S := p+1
    let len := N/(8*S)
    0 < len ∧ T ≤ 16*S^2*len ∧
      ∃ (red : ℕ → Bool) (A B : Finset (Fin N)), Disjoint A B ∧
        N^2 ≤ 8*2^(4*S)*A.card*B.card ∧
        ∀ i : Fin T, (readName i ∈ A → red (i.val/len) = true) ∧
          (readName i ∈ B → red (i.val/len) = false) := by
  classical
  dsimp only
  set S := p+1
  set len := N/(8*S)
  obtain ⟨lenPos,timeBound,lengthBound,readBound⟩ := bounds hN hT
  let w := extend readName
  let L := (univ : Finset (Fin N)).filter (fun x => occ w x ≤ 2*S)
  let E := blocks w len
  let F := blockIndices (T+N) len
  have sumBound : (∑ x ∈ (univ : Finset (Fin N)), occ w x) ≤ S*(univ : Finset (Fin N)).card := by
    simpa only [occ_sum,Finset.card_univ,Fintype.card_fin] using readBound
  have half : N ≤ 2*L.card := by
    simpa only [Finset.card_univ,Fintype.card_fin,L] using
      light_bound (univ : Finset (Fin N)) (occ w) S (by omega) sumBound
  have small (x : Fin N) (hx : x ∈ L) : (E x).card ≤ 2*S :=
    (blocks_card w len x).trans (Finset.mem_filter.mp hx).2
  have nearSmall (x : Fin N) (hx : x ∈ L) : 4*(near w len x).card ≤ N := by
    calc
      _ ≤ 4*((E x).card*len) := Nat.mul_le_mul_left _ (near_card w len lenPos x)
      _ ≤ 4*((2*S)*len) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (small x hx))
      _ = (8*S)*len := by ring
      _ ≤ N := lengthBound
  have pairSize := pair_bound N L E (near w len) half nearSmall
    (fun x _ y _ tooClose => near_of_intersect w len x y tooClose)
  have samePairs (test : DecidablePred (fun q : Fin N × Fin N => Disjoint (E q.1) (E q.2))) :
      @Finset.filter _ (fun q : Fin N × Fin N => Disjoint (E q.1) (E q.2)) test (L ×ˢ L) =
        Co2975Colors.pairs L E := by
    ext q
    simp only [Co2975Colors.pairs,Finset.mem_filter]
  rw [samePairs] at pairSize
  have allBlocks : ∀ x ∈ L, E x ⊆ F := fun x _ => blocks_in w len x
  have eachExists : ∀ x ∈ L, (E x).Nonempty :=
    fun x _ => blocks_nonempty (extend_onto readName) len x
  obtain ⟨C,_,disjoint,colors⟩ := exists_coloring L F E S allBlocks eachExists small
  let A := Co2975Colors.red L E C
  let B := Co2975Colors.blue L E C
  refine ⟨lenPos,timeBound,fun j => decide (j ∈ C),A,B,disjoint,?_ ,?_⟩
  · calc
      N^2 ≤ 8 * (pairs L E).card := pairSize
      _ ≤ 8 * (2^(4*S)*A.card*B.card) := Nat.mul_le_mul_left _ colors
      _ = _ := by ring
  · intro i
    have inBlock : i.val/len ∈ E (readName i) := by
      have source := mem_blocks w len (i.castAdd N)
      have same : w (i.castAdd N) = readName i := extend_at readName i
      rw [same] at source
      exact source
    constructor
    · intro h
      simp only [A,Co2975Colors.red,Finset.mem_filter] at h
      exact decide_eq_true (h.2 inBlock)
    · intro h
      simp only [B,Co2975Colors.blue,Finset.mem_filter] at h
      exact decide_eq_false (fun existsIn => Finset.disjoint_left.mp h.2 inBlock existsIn)

end Co2975Exact

end PEqualNP.Outside.L_lib_2975_aux

open PEqualNP.Outside.L_lib_2975_aux in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_2975 :
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  ∀ N p T : ℕ, let S := p+1
    16*S ≤ N → T ≤ p*N → ∀ readName : Fin T → Fin N,
    let len := N/(8*S)
    0 < len ∧ T ≤ 16*S^2*len ∧
      ∃ (red : ℕ → Bool) (A B : Finset (Fin N)), Disjoint A B ∧
        N^2 ≤ 8*2^(4*S)*A.card*B.card ∧
        ∀ i : Fin T, (readName i ∈ A → red (i.val/len) = true) ∧
          (readName i ∈ B → red (i.val/len) = false) := by
  dsimp only
  intro N p T hN hT readName
  exact Co2975Exact.certify N p T hN hT readName
