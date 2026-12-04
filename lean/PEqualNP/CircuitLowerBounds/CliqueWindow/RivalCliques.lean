import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace RivalCount
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

theorem marked (U C : Finset (Finset V)) {m d : Nat} (half : U.card=2*m)
    (cu : C⊆U) (sz : C.card=d) :
    2^d*((U.powersetCard m).filter (C⊆·)).card ≤ U.card.choose m := by
  by_cases h : d≤m
  · rw [card_filter_powersetCard_subset C U m cu (by omega),sz]
    have stop := HalfLayerMass.fixedEdges d (U.card-d) (m-d) (by omega)
    simpa only [Nat.sub_add_cancel h,Nat.sub_add_cancel (show d≤U.card by omega)] using stop
  · have none : (U.powersetCard m).filter (C⊆·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g hg
      obtain ⟨ok,cg⟩ := mem_filter.mp hg
      have gm := (mem_powersetCard.mp ok).2
      have := card_le_card cg
      omega
    simp [none]

-- A rival k-clique with j vertices outside T requires exactly this many
-- edges of the unplanted background.
theorem rivals (v T : Finset V) {k j m : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) :
    let ks := (v.powersetCard k).filter (fun K => (K \ T).card=j)
    let U := v.powersetCard 2
    let hits := ks.biUnion (fun K => (U.powersetCard m).filter
      (fun P => K.powersetCard 2⊆P∪T.powersetCard 2))
    2^(k.choose 2-(k-j).choose 2)*hits.card ≤
      (k.choose j*(v.card-k).choose j)*U.card.choose m := by
  classical
  dsimp only
  let U := v.powersetCard 2
  let ks := (v.powersetCard k).filter (fun K => (K \ T).card=j)
  obtain ⟨tv,ts⟩ := mem_powersetCard.mp tk
  have bound : ks.card ≤ k.choose j*(v.card-k).choose j := by
    have h := card_le_card_of_injOn (s:=ks) (t:=(T.powersetCard j) ×ˢ ((v \ T).powersetCard j))
      (fun K => (T\K,K\T)) (by
        intro K mem
        obtain ⟨valid,diff⟩ := mem_filter.mp mem
        obtain ⟨kv,ss⟩ := mem_powersetCard.mp valid
        have h₁ := card_inter_add_card_sdiff K T
        have h₂ := card_inter_add_card_sdiff T K
        rw [inter_comm T K] at h₂
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,by dsimp only; omega⟩,
          mem_powersetCard.mpr ⟨fun e he => mem_sdiff.mpr ⟨kv (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩,diff⟩⟩)
      (by
        intro K _ L _ eq
        have eq₁ : T\K=T\L := congrArg Prod.fst eq
        have eq₂ : K\T=L\T := congrArg Prod.snd eq
        ext x
        by_cases xt : x∈T
        · have eq := congrArg (fun s : Finset V => x∈s) eq₁
          exact not_iff_not.mp (by simpa [xt] using eq)
        · have eq := congrArg (fun s : Finset V => x∈s) eq₂
          simpa [xt] using eq)
    simpa [card_product,card_powersetCard,card_sdiff_of_subset tv,ts] using h
  let fam := fun K : Finset V => (U.powersetCard m).filter (fun P => K.powersetCard 2⊆P∪T.powersetCard 2)
  let d := k.choose 2-(k-j).choose 2
  have per (K) (hk : K∈ks) : 2^d*(fam K).card≤U.card.choose m := by
    obtain ⟨ok,diff⟩ := mem_filter.mp hk
    obtain ⟨kv,sc⟩ := mem_powersetCard.mp ok
    let C := K.powersetCard 2 \ T.powersetCard 2
    have cu : C⊆U := by
      intro e he
      obtain ⟨ek,sz⟩ := mem_powersetCard.mp (mem_sdiff.mp he).1
      exact mem_powersetCard.mpr ⟨ek.trans kv,sz⟩
    have inter : K.powersetCard 2 ∩ T.powersetCard 2=(K∩T).powersetCard 2 := by
      ext e
      simp only [mem_inter,mem_powersetCard,subset_inter_iff]
      tauto
    have kc := card_inter_add_card_sdiff K T
    have szI : (K∩T).card=k-j := by omega
    have ids := card_inter_add_card_sdiff (K.powersetCard 2) (T.powersetCard 2)
    rw [inter,card_powersetCard,card_powersetCard,szI,sc] at ids
    have cs : C.card=d := by dsimp [C,d]; omega
    have sub : fam K⊆(U.powersetCard m).filter (C⊆·) := by
      intro P hp
      obtain ⟨legal,hit⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨legal,fun e he => (mem_union.mp (hit (mem_sdiff.mp he).1)).resolve_right (mem_sdiff.mp he).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans (marked U C half cu cs)
  calc
    _ ≤ 2^d* ∑ K∈ks, (fam K).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ K∈ks, 2^d*(fam K).card := mul_sum ..
    _ ≤ ∑ _K∈ks, U.card.choose m := sum_le_sum per
    _ = ks.card*U.card.choose m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ bound
end RivalCount

namespace ColdVertex
open Finset
variable {V : Type} [DecidableEq V]

theorem count (v T : Finset V) {k m : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) :
    let U := v.powersetCard 2
    let bad := (U.powersetCard m).filter fun P =>
      ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P
    2^(k-1)*bad.card ≤ k*U.card.choose m := by
  dsimp only
  let U := v.powersetCard 2
  let star := fun x : V => (T.erase x).image (fun y => ({x,y}:Finset V))
  let seen := fun x : V => (U.powersetCard m).filter (star x⊆·)
  obtain ⟨tv,sz⟩ := mem_powersetCard.mp tk
  have each (x) (xt : x∈T) : 2^(k-1)*(seen x).card≤U.card.choose m := by
    have cs : (star x).card=k-1 := by
      have inj : Set.InjOn (fun y => ({x,y}:Finset V)) (T.erase x) := by
        intro y hy z _ eq
        have yne := (mem_erase.mp hy).1
        change ({x,y}:Finset V)={x,z} at eq
        have mem : y∈({x,z}:Finset V) := by rw [←eq]; simp
        simpa [yne] using mem
      rw [show (star x).card=((T.erase x).image (fun y => ({x,y}:Finset V))).card from rfl,
        card_image_of_injOn inj,card_erase_of_mem xt,sz]
    apply RivalCount.marked U _ half _ cs
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ne,yt⟩ := mem_erase.mp hy
    exact mem_powersetCard.mpr ⟨insert_subset (tv xt) (singleton_subset_iff.mpr (tv yt)),by simp [ne.symm]⟩
  have cover : ((U.powersetCard m).filter fun P =>
      ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P) ⊆ T.biUnion seen := by
    intro P hp
    simp only [mem_filter] at hp
    obtain ⟨pp,x,xt,allHit⟩ := hp
    refine mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨pp,?_⟩⟩
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact allHit y (mem_erase.mp hy).2 (mem_erase.mp hy).1
  calc
    _ ≤ 2^(k-1)*∑ x∈T, (seen x).card := Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ x∈T, 2^(k-1)*(seen x).card := mul_sum ..
    _ ≤ ∑ _x∈T, U.card.choose m := sum_le_sum each
    _ = _ := by simp [sz,U,card_powersetCard]
end ColdVertex

namespace RivalTail
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

private theorem twice (n : Nat) : 2*n.choose 2=n*(n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    simpa [Nat.mul_comm] using h.symm

theorem degree {k j h : Nat} (jk : j≤k) (jpos : 0<j) (hh : 2*h+1≤k) :
    j*h ≤ k.choose 2-(k-j).choose 2 := by
  have le := Nat.choose_le_choose 2 (Nat.sub_le k j)
  have a := twice k
  have b := twice (k-j)
  by_cases eq : j=k
  · subst j
    simp only [Nat.sub_self,Nat.choose_zero_succ,Nat.sub_zero]
    have prod := Nat.mul_le_mul_left k (show 2*h≤k-1 by omega)
    rw [←a] at prod
    have id : k*(2*h)=2*(k*h) := by ring
    rw [id] at prod
    omega
  · have diff : 0<k-j := by omega
    zify [show 1≤k by omega,jk,show 1≤k-j by omega,le] at a b ⊢
    have hrate : (2:ℤ)*h+1≤k := by exact_mod_cast hh
    have kJ : (j:ℤ)≤k := by exact_mod_cast jk
    have j0 : (0:ℤ)≤j := by omega
    have mult := mul_nonneg j0 (sub_nonneg.mpr kJ)
    have gap := mul_le_mul_of_nonneg_right hrate j0
    nlinarith

theorem ratio {k v j h : Nat} (jk : j≤k) (jpos : 0<j)
    (hh : 2*h+1≤k) (margin : 32*k*(k*v)≤2^h) :
    (32*k)*(k.choose j*(v-k).choose j) ≤ 2^(k.choose 2-(k-j).choose 2) := by
  have c := Nat.mul_le_mul (Nat.choose_le_pow k j)
    ((Nat.choose_le_pow (v-k) j).trans (Nat.pow_le_pow_left (Nat.sub_le v k) j))
  have kpos : 0<32*k := by omega
  have pow : 32*k≤(32*k)^j := calc
    _ = (32*k)^1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right kpos jpos
  calc
    _ ≤ (32*k)^j*(k^j*v^j) := Nat.mul_le_mul pow c
    _ = (32*k*(k*v))^j := by simp only [Nat.mul_pow]
    _ ≤ (2^h)^j := Nat.pow_le_pow_left margin j
    _ = 2^(j*h) := by rw [←Nat.pow_mul,Nat.mul_comm h j]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (degree jk jpos hh)

end RivalTail

namespace CompleteTail
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

def bad (v : Finset V) (P : Finset (Finset V)) (T : Finset V) : Prop :=
  (∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P) ∨
  ∃ K∈v.powersetCard T.card, K≠T ∧ K.powersetCard 2⊆P∪T.powersetCard 2

theorem fixed (v T : Finset V) {k m h : Nat} (tk : T∈v.powersetCard k)
    (half : (v.powersetCard 2).card=2*m) (hh : 2*h+1≤k)
    (margin : 32*k*(k*v.card)≤2^h) (cold : 32*k≤2^(k-1)) :
    let gs := (v.powersetCard 2).powersetCard m
    16*(gs.filter (fun P => bad v P T)).card ≤ gs.card := by
  classical
  let U := v.powersetCard 2
  let gs := U.powersetCard m
  let N := U.card.choose m
  let holes := gs.filter (fun P => ∃ x∈T, ∀ y∈T, y≠x → ({x,y}:Finset V)∈P)
  let rivals := fun j : Nat => ((v.powersetCard k).filter (fun K => (K\T).card=j)).biUnion
    (fun K => gs.filter (fun P => K.powersetCard 2⊆P∪T.powersetCard 2))
  have kpos : 0<k := by omega
  have ts := (mem_powersetCard.mp tk).2
  have bh : 32*holes.card≤N := by
    have base := ColdVertex.count v T tk half
    dsimp only at base
    have cap : 2^(k-1)*holes.card≤k*N := by
      refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) base
      intro P hP
      simp only [holes,mem_filter] at hP
      simpa only [mem_filter] using hP
    have small := (Nat.mul_le_mul_right holes.card cold).trans cap
    apply (Nat.mul_le_mul_left_iff kpos).mp
    calc k*(32*holes.card) = (32*k)*holes.card := by ac_rfl
         _ ≤ _ := small
  have byj (j : Fin k) : (32*k)*(rivals (j.val+1)).card≤N := by
    let z := j.val+1
    let C := k.choose z*(v.card-k).choose z
    let D := k.choose 2-(k-z).choose 2
    have rate : (32*k)*C≤2^D :=
      RivalTail.ratio (by have := j.isLt; dsimp [z]; omega) (by dsimp [z]; omega) hh margin
    have cap : 2^D*(rivals z).card≤C*N := RivalCount.rivals v T tk half
    by_cases pos : 0<C
    · apply (Nat.mul_le_mul_left_iff pos).mp
      calc
        _ = (32*k*C)*(rivals z).card := by ac_rfl
        _ ≤ 2^D*(rivals z).card := Nat.mul_le_mul_right _ rate
        _ ≤ _ := cap
    · have zero : C=0 := by omega
      rw [zero,zero_mul] at cap
      have empty : (rivals z).card=0 := by
        have h₀ := Nat.eq_zero_of_le_zero cap
        exact (Nat.mul_eq_zero.mp h₀).resolve_left (Nat.two_pow_pos D).ne'
      change (32*k)*(rivals z).card≤N
      simp [empty]
  let others := univ.biUnion (fun j : Fin k => rivals (j.val+1))
  have total : (32*k)*others.card≤k*N := calc
    _ ≤ (32*k)*∑ j : Fin k, (rivals (j.val+1)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j : Fin k, (32*k)*(rivals (j.val+1)).card := mul_sum ..
    _ ≤ ∑ _j : Fin k, N := sum_le_sum fun i _ => byj i
    _ = _ := by simp
  have bo : 32*others.card≤N := (Nat.mul_le_mul_left_iff kpos).mp (by
    calc k*(32*others.card) = (32*k)*others.card := by ac_rfl
         _ ≤ _ := total)
  have cover : gs.filter (fun P => bad v P T) ⊆ holes∪others := by
    intro P hp
    obtain ⟨pm,fail⟩ := mem_filter.mp hp
    rcases fail with sat | ⟨K,hK,dif,hit⟩
    · apply mem_union_left
      simp only [holes,mem_filter]
      exact ⟨pm,sat⟩
    · rw [ts] at hK
      have ks := (mem_powersetCard.mp hK).2
      let j := (K\T).card
      have pos : 0<j := by
        by_contra! eq
        have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero eq)
        exact dif (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp empty) (by omega))
      have top : j≤k := (card_le_card sdiff_subset).trans ks.le
      let idx : Fin k := ⟨j-1,by omega⟩
      have back : idx.val+1=j := by change j-1+1=j; omega
      refine mem_union_right _ (mem_biUnion.mpr ⟨idx,mem_univ _,?_⟩)
      rw [back]
      exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hK,rfl⟩,mem_filter.mpr ⟨pm,hit⟩⟩
  have out := (card_le_card cover).trans (card_union_le holes others)
  change 16*(gs.filter (fun P => bad v P T)).card ≤ gs.card
  have size : gs.card=N := card_powersetCard ..
  omega
end CompleteTail

end PEqualNP.CircuitLowerBounds.CliqueWindow
