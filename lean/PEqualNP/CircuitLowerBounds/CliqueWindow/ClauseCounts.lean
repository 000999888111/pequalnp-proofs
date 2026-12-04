import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.EquivFin
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphSelection
import PEqualNP.CircuitLowerBounds.CliqueWindow.NestedPlants

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace UseBackground
open Finset HybridCapacity UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

private noncomputable def first {E : Type} [DecidableEq E] (Q : Finset E) (n : Nat) :=
  (Q.toList.take n).toFinset

private theorem firstSub {E : Type} [DecidableEq E] (Q : Finset E) (n : Nat) : first Q n⊆Q := by
  intro e he
  exact mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp he))
private theorem firstMono {E : Type} [DecidableEq E] (Q : Finset E) {n m : Nat} (le : n≤m) : first Q n⊆first Q m := by
  intro e he
  exact List.mem_toFinset.mpr ((List.take_prefix_take_left le).subset (List.mem_toFinset.mp he))
private theorem firstCard {E : Type} [DecidableEq E] (Q : Finset E) {n : Nat} (le : n≤Q.card) : (first Q n).card=n := by
  rw [first,List.toFinset_card_of_nodup (Q.nodup_toList.take),List.length_take,length_toList,Nat.min_eq_left le]

-- Derive the top fan-in bound on high-theta negatives only. G never deletes
-- an edge internal to D, so adding edges preserves the high-theta witness.
omit [Nonempty D] in
theorem floor (A : Finset V) (f : D ↪ V) {k m w a b : Nat}
    (bank : Fin a → Fin b → Finset (Finset V))
    (P B Q : Finset (Finset V)) (legalP : P∈(edgeSet V).powersetCard m)
    (bsub : B⊆P) (qsub : Q⊆P\B) (sz : Q.card=k.choose 2)
    (da : Disjoint Q (A.powersetCard 2)) (dd : Disjoint Q (((univ : Finset D).map f).powersetCard 2))
    (wide : ∀ i j, w<(bank i j).card → ¬Disjoint B (bank i j))
    (theta : ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)
    (many : A.card.choose k≤2*((A.powersetCard k).filter (fun T => ¬CompleteTail.bad univ P T)).card)
    (positive : ∀ g∈(edgeSet V).powersetCard m, clan g k → accepts bank g)
    (negative : ∀ g∈favorable V m k, ¬accepts bank g) :
    A.card.choose k≤2*(a*w^k) := by
  classical
  let good := (A.powersetCard k).filter (fun T => ¬CompleteTail.bad univ P T)
  let delta := fun S : Finset V => (S.powersetCard 2\P).card
  let R := fun S : Finset V => first Q (delta S)
  let G := fun S : Finset V => NestedPlant.make P (R S) S
  have eMono {S T : Finset V} (sub : S⊆T) : S.powersetCard 2 ⊆ T.powersetCard 2 :=
    fun e he => mem_powersetCard.mpr ⟨(mem_powersetCard.mp he).1.trans sub,(mem_powersetCard.mp he).2⟩
  have rp S : R S⊆P := ((firstSub Q _).trans qsub).trans sdiff_subset
  have gd (S : Finset V) (sa : S⊆A) (sc : S.card≤k) : G S∈(edgeSet V).powersetCard m := by
    have outside := da.mono (firstSub Q (delta S)) (eMono sa)
    have cap : delta S≤Q.card := calc
      _ ≤ (S.powersetCard 2).card := card_le_card sdiff_subset
      _ = S.card.choose 2 := card_powersetCard ..
      _ ≤ k.choose 2 := Nat.choose_le_choose _ sc
      _ = _ := sz.symm
    have weight := NestedPlant.weight P (R S) S (rp S) outside (firstCard Q cap)
    refine mem_powersetCard.mpr ⟨?_,weight.trans (mem_powersetCard.mp legalP).2⟩
    exact union_subset (sdiff_subset.trans (mem_powersetCard.mp legalP).1) (eMono (subset_univ _))
  have high (S : Finset V) : ¬ComplementTheta.low (rel (G S)) k := by
    apply ThetaReserve.liftBlock f _ _ _ _ theta
    rintro i j ⟨dif,edge⟩
    refine ⟨dif,mem_union_left _ (mem_sdiff.mpr ⟨edge,?_⟩)⟩
    intro lost
    have inD (z : D) : f z∈(univ : Finset D).map f := mem_map.mpr ⟨z,mem_univ _,rfl⟩
    exact disjoint_left.mp dd (firstSub Q _ lost) (mem_powersetCard.mpr
      ⟨insert_subset (inD i) (singleton_subset_iff.mpr (inD j)),by simp [dif]⟩)
  have pos (T) (ht : T∈good) : accepts bank (G T) := by
    obtain ⟨valid,_⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp valid
    exact positive _ (gd T ta tc.le)
      ⟨T,mem_powersetCard.mpr ⟨subset_univ _,tc⟩,subset_union_right⟩
  have neg (T) (ht : T∈good) (S) (st : S⊆T) (sc : S.card<k) : ¬accepts bank (G S) := by
    obtain ⟨tk,ok⟩ := mem_filter.mp ht
    obtain ⟨ta,tc⟩ := mem_powersetCard.mp tk
    have cold (x) (xt : x∈T) : ∃ y∈T, y≠x ∧ ({x,y}:Finset V)∉P := by
      by_contra! allHot
      exact ok (Or.inl ⟨x,xt,allHot⟩)
    have uniq (K) (kk : K∈(univ : Finset V).powersetCard T.card)
        (hit : K.powersetCard 2⊆P∪T.powersetCard 2) : K=T := by
      by_contra ne
      exact ok (Or.inr ⟨K,kk,ne,hit⟩)
    have neq : S≠T := by intro eq; subst S; omega
    have missing := NestedPlant.negative univ S T P (R S) st neq uniq cold
    rw [tc] at missing
    exact negative _ (mem_filter.mpr ⟨gd S (st.trans ta) sc.le,high S,missing⟩)
  have mono (T) (_ : T∈good) (S) (st : S⊆T) : G T\G S ⊆ T.powersetCard 2\S.powersetCard 2 :=
    NestedPlant.growth P _ _ S T (firstMono Q (card_le_card (sdiff_subset_sdiff (eMono st) Subset.rfl)))
  have base (S : Finset V) : B⊆G S := by
    intro e eb
    exact mem_union_left _ (mem_sdiff.mpr ⟨bsub eb,fun er => (mem_sdiff.mp (qsub (firstSub Q _ er))).2 eb⟩)
  have total := NestedCount.count A good (filter_subset ..) G bank pos neg mono
    (fun i j S _ _ big off => wide i j big (off.mono_left (base S)))
  exact many.trans (Nat.mul_le_mul_left _ total)
end UseBackground

namespace HybridUnrestricted
open Finset HybridCapacity UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

theorem tradeoff (A : Finset V) (f : D ↪ V) {k m r d h a b : Nat}
    (bank : Fin a → Fin b → Finset (Finset V)) (legal : ∀ i j, bank i j⊆edgeSet V)
    (half : (Fintype.card V).choose 2=2*m) (kr : k^2≤Fintype.card D) (ak : k≤A.card)
    (smallR : r≤m) (prefixFrac : 8*(2*m-r)≤5*(2*m))
    (poolSize : k.choose 2+r+A.card.choose 2+(Fintype.card D).choose 2≤m)
    (price : 8*(a*b)*5^d≤8^d) (hk : 2*h+1≤k)
    (margin : 32*k*(k*Fintype.card V)≤2^h) (cold : 32*k≤2^(k-1))
    (positive : ∀ g∈(edgeSet V).powersetCard m, clan g k → accepts bank g)
    (negative : ∀ g∈favorable V m k, ¬accepts bank g) :
    A.card.choose k≤2*a*d^k := by
  classical
  let Wide := {p : Fin a × Fin b // d≤(bank p.1 p.2).card}
  let J := Fintype.card Wide
  let idx := Fintype.equivFin Wide
  let C := fun j : Fin J => bank (idx.symm j).val.1 (idx.symm j).val.2
  have jb : J≤a*b := by
    simpa [J,Wide,Fintype.card_prod] using (Fintype.card_subtype_le (fun p : Fin a × Fin b =>
      d≤(bank p.1 p.2).card))
  have cbud : 8*J*5^d≤8^d :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ jb)).trans price
  obtain ⟨P,hp,B,hb,Q,q,sz,da,dd,touch,theta,many⟩ := GraphBackground.select A f C
    half kr ak smallR prefixFrac poolSize (fun j => legal _ _) (fun j => (idx.symm j).property)
    cbud hk margin cold
  have lights (i j) (large : d<(bank i j).card) : ¬Disjoint B (bank i j) := by
    let entry : Wide := ⟨(i,j),large.le⟩
    have eq : C (idx entry) = bank i j := by simp [C,entry]
    rw [←eq]; exact touch _
  have out := UseBackground.floor A f bank P B Q hp (mem_powersetCard.mp hb).1
    q sz da dd lights theta many positive negative
  simpa [Nat.mul_assoc] using out
end HybridUnrestricted

end PEqualNP.CircuitLowerBounds.CliqueWindow
