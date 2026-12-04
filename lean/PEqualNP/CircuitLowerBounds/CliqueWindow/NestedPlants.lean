import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Bounds
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace BranchGrowth
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

-- Every still-incomplete vertex set can be extended along at most w choices.
-- This bounds a whole family of k-sets, including branches with shared tests.
theorem leafBound (vertices : Finset V) (A : Finset (Finset V)) {k w : Nat}
    (legal : A ⊆ vertices.powersetCard k)
    (step : ∀ S⊆vertices, S.card<k → ∃ D : Finset V, D.card≤w ∧
      Disjoint S D ∧ ∀ K∈A, S⊆K → ∃ x∈D, x∈K) : A.card≤w^k := by
  classical
  let family := fun S : Finset V => A.filter (S⊆·)
  have bound (t : Nat) (S : Finset V) (sv : S⊆vertices) (st : S.card+t=k) :
      (family S).card ≤ w^t := by
    induction t generalizing S with
    | zero =>
      have sub : family S ⊆ {S} := by
        intro K h
        obtain ⟨ka,sk⟩ := mem_filter.mp h
        have eq := (mem_powersetCard.mp (legal ka)).2
        exact mem_singleton.mpr (eq_of_subset_of_card_le sk (by omega)).symm
      simpa using card_le_card sub
    | succ t ih =>
      obtain ⟨D,dw,clean,next⟩ := step S sv (by omega)
      let choices := D ∩ vertices
      have cover : family S ⊆ choices.biUnion (fun x => family (insert x S)) := by
        intro K h
        obtain ⟨ka,sk⟩ := mem_filter.mp h
        obtain ⟨x,xd,xk⟩ := next K ka sk
        refine mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨xd,(mem_powersetCard.mp (legal ka)).1 xk⟩,?_⟩
        exact mem_filter.mpr ⟨ka,insert_subset xk sk⟩
      calc
        _ ≤ ∑ x∈choices, (family (insert x S)).card := (card_le_card cover).trans card_biUnion_le
        _ ≤ ∑ _x∈choices, w^t := by
          apply sum_le_sum
          intro x hx
          obtain ⟨xd,xv⟩ := mem_inter.mp hx
          have xs : x∉S := fun h => disjoint_left.mp clean h xd
          exact ih _ (insert_subset xv sv) (by rw [card_insert_of_notMem xs]; omega)
        _ ≤ w^t*w := by
          simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
          rw [Nat.mul_comm (w^t)]
          exact Nat.mul_le_mul_right _ ((card_le_card (inter_subset_left : choices⊆D)).trans dw)
        _ = w^t.succ := (Nat.pow_succ ..).symm
  simpa [family] using bound k ∅ (empty_subset _) (by simp)
end BranchGrowth

namespace PadBranchFloor
open Finset HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]

def clique (U : Finset V) (k : Nat) (g : Finset (Finset V)) :=
  ∃ K∈U.powersetCard k, K.powersetCard 2 ⊆ g
end PadBranchFloor

namespace NestedPlant
open Finset PadBranchFloor
open scoped Classical
variable {V : Type} [DecidableEq V]
abbrev Edges (V : Type) := Finset (Finset V)

def make (P R : Edges V) (S : Finset V) := (P \ R) ∪ S.powersetCard 2

theorem weight (P R : Edges V) (S : Finset V) (rp : R⊆P)
    (outside : Disjoint R (S.powersetCard 2)) (count : R.card=(S.powersetCard 2 \ P).card) :
    (make P R S).card = P.card := by
  classical
  have split : make P R S = (P \ R) ∪ (S.powersetCard 2 \ P) := by
    ext e
    simp only [make,mem_union,mem_sdiff]
    constructor
    · rintro (left|yes)
      · exact Or.inl left
      · by_cases h : e∈P
        · exact Or.inl ⟨h,fun er => disjoint_left.mp outside er yes⟩
        · exact Or.inr ⟨yes,h⟩
    · rintro (left|right)
      · exact Or.inl left
      · exact Or.inr right.1
  have dis : Disjoint (P \ R) (S.powersetCard 2 \ P) :=
    disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_sdiff.mp l).1
  rw [split,card_union_of_disjoint dis,card_sdiff_of_subset rp,←count]
  exact Nat.sub_add_cancel (card_le_card rp)

theorem growth (P R R' : Edges V) (S T : Finset V) (nest : R⊆R') :
    make P R' T \ make P R S ⊆ T.powersetCard 2 \ S.powersetCard 2 := by
  intro e h
  obtain ⟨inT,absent⟩ := mem_sdiff.mp h
  rcases mem_union.mp inT with bg | plant
  · obtain ⟨ep,nr⟩ := mem_sdiff.mp bg
    exact False.elim (absent (mem_union_left _ (mem_sdiff.mpr ⟨ep,fun er => nr (nest er)⟩)))
  · exact mem_sdiff.mpr ⟨plant,fun es => absent (mem_union_right _ es)⟩

-- Exactly which missing internal edges can leave the full plant unfinished?
theorem completed (P R : Edges V) (S T : Finset V) (outside : Disjoint R (T.powersetCard 2)) :
    T.powersetCard 2 ⊆ make P R S ↔ T.powersetCard 2 \ S.powersetCard 2 ⊆ P := by
  constructor
  · intro sub e h
    have ⟨t,s⟩ := mem_sdiff.mp h
    exact (mem_sdiff.mp ((mem_union.mp (sub t)).resolve_right s)).1
  · intro haveIt e t
    by_cases es : e∈S.powersetCard 2
    · exact mem_union_right _ es
    · exact mem_union_left _ (mem_sdiff.mpr ⟨haveIt (mem_sdiff.mpr ⟨t,es⟩),
        fun er => disjoint_left.mp outside er t⟩)

theorem negative (vertices S T : Finset V) (P R : Edges V) (sub : S⊆T) (proper : S≠T)
    (unique : ∀ K∈vertices.powersetCard T.card, K.powersetCard 2 ⊆ P∪T.powersetCard 2 → K=T)
    (cold : ∀ x∈T, ∃ y∈T, y≠x ∧ ({x,y} : Finset V)∉P) :
    ¬clique vertices T.card (make P R S) := by
  intro ⟨K,hK,hit⟩
  have up : make P R S ⊆ P ∪ T.powersetCard 2 := by
    apply union_subset_union sdiff_subset
    intro e he
    obtain ⟨es,sz⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨es.trans sub,sz⟩
  have eq := unique K hK (hit.trans up)
  subst K
  have notSub : ¬T⊆S := fun h => proper (Subset.antisymm sub h)
  obtain ⟨x,xt,xs⟩ : ∃ x∈T, x∉S := by simpa [Finset.subset_iff] using notSub
  obtain ⟨y,yt,ne,missing⟩ := cold x xt
  have et : ({x,y} : Finset V)∈T.powersetCard 2 :=
    mem_powersetCard.mpr ⟨insert_subset xt (singleton_subset_iff.mpr yt),by simp [ne.symm]⟩
  rcases mem_union.mp (hit et) with old | newEdge
  · exact missing (mem_sdiff.mp old).1
  · exact xs ((mem_powersetCard.mp newEdge).1 (by simp))
end NestedPlant

namespace NestedCount
open Finset HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]

-- Good k-sets can depend on the common background. One only has to reject
-- proper subplants that belong to at least one good k-set.
theorem count (A : Finset V) (good : Finset (Finset V)) {k a b w : Nat}
    (legal : good⊆A.powersetCard k) (G : Finset V → Finset (Finset V))
    (bank : Fin a → Fin b → Finset (Finset V))
    (positive : ∀ K∈good, accepts bank (G K))
    (negative : ∀ K∈good, ∀ S⊆K, S.card<k → ¬accepts bank (G S))
    (growth : ∀ K∈good, ∀ S⊆K, G K \ G S ⊆ K.powersetCard 2 \ S.powersetCard 2)
    (wide : ∀ i j S, S⊆A → S.card<k → w<(bank i j).card → ¬Disjoint (G S) (bank i j)) :
    good.card≤a*w^k := by
  classical
  let fam := fun i : Fin a => good.filter (fun K => ∀ j, ¬Disjoint (G K) (bank i j))
  have bd (i : Fin a) : (fam i).card≤w^k := by
    apply BranchGrowth.leafBound A _ ((filter_subset ..).trans legal)
    intro S sa small
    by_cases alive : ∃ K∈good, S⊆K
    · obtain ⟨T,tg,st⟩ := alive
      have missing : ∃ j, Disjoint (G S) (bank i j) := by
        by_contra! every
        exact negative T tg S st small ⟨i,every⟩
      obtain ⟨j,off⟩ := missing
      have width : (bank i j).card≤w := by
        by_contra! big
        exact wide i j S sa small big off
      let C := (bank i j).filter (fun e => e.card=2 ∧ ¬e⊆S)
      have out (e) (he : e∈C) : ∃ x, x∈e ∧ x∉S := by
        simpa [Finset.subset_iff] using (mem_filter.mp he).2.2
      let pt := fun e : {e // e∈C} => Classical.choose (out e e.property)
      let D := C.attach.image pt
      have size : D.card≤w := calc
        _ ≤ C.attach.card := card_image_le
        _ = C.card := card_attach
        _ ≤ (bank i j).card := card_le_card (filter_subset ..)
        _ ≤ w := width
      refine ⟨D,size,disjoint_left.mpr ?_,?_⟩
      · intro x xs xd
        obtain ⟨e,_,rfl⟩ := mem_image.mp xd
        exact (Classical.choose_spec (out e e.property)).2 xs
      · intro K hi sk
        obtain ⟨kg,hits⟩ := mem_filter.mp hi
        obtain ⟨e,ek,ej⟩ := not_disjoint_iff.mp (hits j)
        have new := mem_sdiff.mp (growth K kg S sk (mem_sdiff.mpr
          ⟨ek,fun es => disjoint_left.mp off es ej⟩))
        have pair := mem_powersetCard.mp new.1
        have c : e∈C := mem_filter.mpr ⟨ej,pair.2, fun es => new.2 (mem_powersetCard.mpr ⟨es,pair.2⟩)⟩
        exact ⟨pt ⟨e,c⟩,mem_image.mpr ⟨⟨e,c⟩,mem_attach _ _,rfl⟩,pair.1 (Classical.choose_spec (out e c)).1⟩
    · refine ⟨∅,by simp,by simp,?_⟩
      intro K hf sk
      exact False.elim (alive ⟨K,(mem_filter.mp hf).1,sk⟩)
  have cover : good⊆univ.biUnion fam := by
    intro K kg
    obtain ⟨i,hit⟩ := positive K kg
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨kg,hit⟩⟩
  calc
    _ ≤ ∑ i, (fam i).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _i : Fin a, w^k := sum_le_sum (fun i _ => bd i)
    _ = _ := by simp
end NestedCount

end PEqualNP.CircuitLowerBounds.CliqueWindow
