import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

private theorem oneWitness {E : Type} [DecidableEq E] (U P : Finset E) (sub : P⊆U) (r : Nat) :
    ((U.powersetCard r).filter (P⊆·)).card ≤ (U.card-P.card).choose (r-P.card) := by
  classical
  have h := Finset.card_le_card_of_injOn (s:=(U.powersetCard r).filter (P⊆·))
    (t:=(U\P).powersetCard (r-P.card)) (fun g => g\P)
    (by
      intro g hg
      obtain ⟨gg,pg⟩ := mem_filter.mp hg
      obtain ⟨gu,gr⟩ := mem_powersetCard.mp gg
      apply mem_powersetCard.mpr
      exact ⟨fun x hx => mem_sdiff.mpr ⟨gu (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
        by rw [card_sdiff_of_subset pg,gr]⟩)
    (by
      intro g hg h hh eq
      have a := (mem_filter.mp hg).2
      have b := (mem_filter.mp hh).2
      simpa [sdiff_union_of_subset a,sdiff_union_of_subset b] using congrArg (· ∪ P) eq)
  simpa only [card_powersetCard,card_sdiff_of_subset sub] using h

-- Scaled counts avoid division. N counts ALL graphs, Y the high-theta, K_k-free graphs.
-- The bound is Y/N >= 1/2 - choose(v,k)/2^choose(k,2) whenever N>0.
theorem count [Nonempty V] (r k : Nat) (half : (Fintype.card V).choose 2=2*r)
    (room : k^2≤Fintype.card V) (fits : k.choose 2≤r) :
    let N := ((Fintype.card V).choose 2).choose r
    let Y := (favorable V r k).card
    2^(k.choose 2)*N ≤ 2*(2^(k.choose 2)*Y+(Fintype.card V).choose k*N) := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard r
  let bs := (univ : Finset V).powersetCard k
  let e := k.choose 2
  let toggle (g : Finset (Finset V)) := (U\g) ∪ (g\U)
  have sizeU : U.card=(Fintype.card V).choose 2 := by simp [U,edgeSet,card_powersetCard]
  have inv (g) : toggle (toggle g)=g := by
    ext x
    by_cases a : x∈U <;> by_cases b : x∈g <;> simp [toggle,a,b]
  have closed (g) (hg : g∈gs) : toggle g∈gs := by
    obtain ⟨gu,gr⟩ := mem_powersetCard.mp hg
    have z : g\U=∅ := sdiff_eq_empty_iff_subset.mpr gu
    simp only [toggle,z,union_empty]
    apply mem_powersetCard.mpr
    exact ⟨sdiff_subset,by rw [card_sdiff_of_subset gu,sizeU,gr,half]; omega⟩
  have comp (g) : rel (toggle g) = fun i j => i≠j ∧ ¬rel g i j := by
    funext i j
    apply propext
    by_cases diff : i=j
    · simp [rel,diff]
    · have present : ({i,j} : Finset V)∈U := by simp [U,edgeSet,Finset.card_pair diff]
      simp [toggle,rel,diff,present]
  have both := HalfLayerMass.paired gs toggle (Function.LeftInverse.injective inv) closed
    (fun g => ¬ComplementTheta.low (rel g) k) (fun g => clan g k) (by
      intro g _
      rw [comp]
      exact ComplementTheta.pair (rel g) k (by exact_mod_cast room))
  have covers : gs.filter (fun g => clan g k) = bs.biUnion (fun s => gs.filter ((s.powersetCard 2)⊆·)) := by
    ext g
    constructor
    · intro h
      obtain ⟨hg,s,hs,inc⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hg,inc⟩⟩
    · intro h
      obtain ⟨s,hs,hg⟩ := mem_biUnion.mp h
      obtain ⟨hg,inc⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hg,⟨s,hs,inc⟩⟩
  have bound (s) (hs : s∈bs) :
      (gs.filter ((s.powersetCard 2)⊆·)).card ≤ (U.card-e).choose (r-e) := by
    have sc := (mem_powersetCard.mp hs).2
    have su : s.powersetCard 2⊆U := by
      intro p hp
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hp).2⟩
    simpa only [card_powersetCard,sc,e,gs] using oneWitness U (s.powersetCard 2) su r
  have badmax : (gs.filter fun g => clan g k).card ≤ bs.card*((U.card-e).choose (r-e)) := calc
    _ = _ := congrArg Finset.card covers
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ _ := by simpa using Finset.sum_le_sum bound
  have ec : e≤U.card := by dsimp [e]; omega
  have eu : U.card-e+e=U.card := Nat.sub_add_cancel ec
  have er : r-e+e=r := Nat.sub_add_cancel fits
  have one := HalfLayerMass.fixedEdges e (U.card-e) (r-e) (by rw [eu,er,sizeU,half])
  rw [eu,er] at one
  have bad : 2^e*(gs.filter fun g => clan g k).card ≤ bs.card*(U.card.choose r) := calc
    _ ≤ _ := Nat.mul_le_mul_left _ badmax
    _ = bs.card*(2^e*((U.card-e).choose (r-e))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ one
  have tall := Nat.mul_le_mul_left (2^e) both
  have gcard : gs.card = U.card.choose r := card_powersetCard .. 
  have bcard : bs.card=(Fintype.card V).choose k := by simp [bs,card_powersetCard]
  change 2^e * ((Fintype.card V).choose 2).choose r ≤
    2*(2^e * (gs.filter fun g => ¬ComplementTheta.low (rel g) k ∧ ¬clan g k).card+
      (Fintype.card V).choose k*((Fintype.card V).choose 2).choose r)
  rw [←sizeU,←bcard,←gcard]
  rw [←gcard] at bad
  rw [Nat.mul_left_comm (2^e) 2,Nat.mul_add] at tall
  exact tall.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left bad _))
end PEqualNP.CircuitLowerBounds.CliqueWindow.UniformCliqueLayer
