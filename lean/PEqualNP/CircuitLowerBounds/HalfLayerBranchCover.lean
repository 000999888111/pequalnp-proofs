import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

namespace PEqualNP.CircuitLowerBounds.HalfLayerBranchCover

namespace HalfLayerMass
theorem fixedEdges (e M r : Nat) (half : 2*(r+e) ≤ M+e) :
    2^e * M.choose r ≤ (M+e).choose (r+e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have prev := ih (by omega)
    have pas := Nat.add_one_mul_choose_eq (M+e) (r+e)
    have side : 2*(r+e+1) ≤ M+e+1 := by omega
    have lift := Nat.mul_le_mul_right ((M+e).choose (r+e)) side
    have step : 2*(M+e).choose (r+e) ≤ (M+e+1).choose (r+e+1) := by
      apply (Nat.mul_le_mul_right_iff (show 0<r+e+1 by omega)).mp
      calc
        _ = (2*(r+e+1)) * (M+e).choose (r+e) := by ac_rfl
        _ ≤ _ := lift
        _ = _ := pas
    calc
      _ = 2*(2^e*M.choose r) := by rw [Nat.pow_succ']; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left 2 prev
      _ ≤ _ := step

end HalfLayerMass

namespace HybridCapacity
open Finset
variable {E : Type} [DecidableEq E]

def offFamily (U : Finset E) (m : Nat) (w : Finset E) :=
  (U.powersetCard m).filter fun g => Disjoint g w

theorem off_cap (U w : Finset E) {m d : Nat} (half : U.card=2*m) (dm : d≤m)
    (wu : w ⊆ U) (wide : d ≤ w.card) :
    2^d*(offFamily U m w).card ≤ U.card.choose m := by
  obtain ⟨z,zw,sz⟩ := exists_subset_card_eq wide
  have zu := zw.trans wu
  have sub : offFamily U m w ⊆ (U \ z).powersetCard m := by
    intro g hg
    obtain ⟨legal,disj⟩ := mem_filter.mp hg
    obtain ⟨gu,gm⟩ := mem_powersetCard.mp legal
    exact mem_powersetCard.mpr ⟨fun e he => mem_sdiff.mpr ⟨gu he,fun ez => disjoint_left.mp disj he (zw ez)⟩,gm⟩
  have cap := card_le_card sub
  rw [card_powersetCard,card_sdiff_of_subset zu,sz] at cap
  have up : U.card-d+d=U.card := by omega
  have down : m-d+d=m := by omega
  have symm : (U.card-d).choose m = (U.card-d).choose (m-d) := by
    have h := Nat.choose_symm (show m≤U.card-d by omega)
    have eq : U.card-d-m=m-d := by omega
    simpa only [eq] using h.symm
  rw [symm] at cap
  have final := HalfLayerMass.fixedEdges d (U.card-d) (m-d) (by omega)
  rw [up,down] at final
  exact (Nat.mul_le_mul_left _ cap).trans final

-- Each sound CNF branch must have a short clause if the negative family is dense.
theorem short (U : Finset E) {m d b : Nat} (half : U.card=2*m) (dm : d≤m)
    (H : Finset (Finset E)) (inside : H⊆U.powersetCard m)
    (w : Fin b → Finset E) (within : ∀ i, w i ⊆ U)
    (reject : ∀ g∈H, ∃ i, Disjoint g (w i))
    (density : b*U.card.choose m < 2^d*H.card) : ∃ i, (w i).card<d := by
  classical
  by_contra! large
  have cover : H ⊆ univ.biUnion (fun i => offFamily U m (w i)) := by
    intro g hg
    obtain ⟨i,miss⟩ := reject g hg
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨inside hg,miss⟩⟩
  have cap : 2^d*H.card ≤ b*U.card.choose m := calc
    _ ≤ 2^d*(∑ i, (offFamily U m (w i)).card) :=
      Nat.mul_le_mul_left _ ((card_le_card cover).trans card_biUnion_le)
    _ = ∑ i, 2^d*(offFamily U m (w i)).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin b, U.card.choose m := sum_le_sum fun i _ => off_cap U _ half dm (within i) (large i)
    _ = _ := by simp
  omega

-- If the chosen killed clauses avoid a plant, count ALL planted completions rejecting the root.
def accepts {a b : Nat} (w : Fin a → Fin b → Finset E) (g : Finset E) : Prop :=
  ∃ i, ∀ j, ¬ Disjoint g (w i j)

theorem joint (U C : Finset E) (m : Nat) {a b : Nat} (w : Fin a → Fin b → Finset E)
    (pick : Fin a → Fin b) (cu : C ⊆ U) (cm : C.card ≤ m)
    (cw : Disjoint C (univ.biUnion (fun i => w i (pick i)))) :
    let W := univ.biUnion (fun i => w i (pick i))
    ((U \ W).card-C.card).choose (m-C.card) ≤
      ((U.powersetCard m).filter (fun g => C⊆g ∧ ∀ i, Disjoint g (w i (pick i)))).card := by
  classical
  dsimp only
  let W := univ.biUnion (fun i => w i (pick i))
  have cs : C⊆U \ W := fun e ec => mem_sdiff.mpr ⟨cu ec,fun ew => disjoint_left.mp cw ec ew⟩
  rw [← card_filter_powersetCard_subset C (U \ W) m cs cm]
  apply card_le_card
  intro g hg
  obtain ⟨legal,cg⟩ := mem_filter.mp hg
  obtain ⟨gu,gm⟩ := mem_powersetCard.mp legal
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨gu.trans sdiff_subset,gm⟩,cg,?_⟩
  intro i
  apply disjoint_left.mpr
  intro e eg ew
  exact (mem_sdiff.mp (gu eg)).2 (mem_biUnion.mpr ⟨i,mem_univ _,ew⟩)

omit [DecidableEq E] in
theorem root_off {a b : Nat} (w : Fin a → Fin b → Finset E) (pick : Fin a → Fin b)
    (g : Finset E) (miss : ∀ i, Disjoint g (w i (pick i))) : ¬ accepts w g :=
  fun ⟨i,h⟩ => h (pick i) (miss i)

end HybridCapacity

namespace HybridIndependent
open Finset
variable {V : Type} [DecidableEq V]
-- Alteration: average over s-vertex samples, then delete one endpoint of each forbidden edge.
theorem avoid (vertices : Finset V) (W : Finset (Finset V)) (valid : W⊆vertices.powersetCard 2)
    {k s : Nat} (ks : k≤s) (sv : s≤vertices.card) (two : 2≤s)
    (budget : W.card*s.choose 2 < (s-k+1)*vertices.card.choose 2) :
    ∃ K ∈ vertices.powersetCard k, Disjoint (K.powersetCard 2) W := by
  classical
  let samples := vertices.powersetCard s
  have exactCount : ∑ S ∈ samples, (W.filter (· ⊆ S)).card =
      W.card * (vertices.card-2).choose (s-2) := by
    rw [show (∑ S ∈ samples, (W.filter (· ⊆ S)).card) =
        ∑ e ∈ W, (samples.filter (e ⊆ ·)).card from
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=samples) (t:=W) (fun (S e : Finset V) => e ⊆ S)]
    calc
      _ = ∑ _e ∈ W, (vertices.card-2).choose (s-2) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp (valid he)
        rw [show samples = vertices.powersetCard s from rfl,
          card_filter_powersetCard_subset e vertices s sub (by omega),sz]
      _ = _ := by simp
  have someSmall : ∃ S∈samples, (W.filter (· ⊆ S)).card ≤ s-k := by
    by_contra! big
    have bd : (s-k+1)*vertices.card.choose s ≤ W.card*(vertices.card-2).choose (s-2) := calc
      _ = ∑ _S∈samples, (s-k+1) := by simp [samples,Nat.mul_comm]
      _ ≤ ∑ S∈samples, (W.filter (· ⊆ S)).card := sum_le_sum fun S h => big _ h
      _ = _ := exactCount
    have cc := Nat.choose_mul (n:=vertices.card) two
    have lift := Nat.mul_le_mul_right (s.choose 2) bd
    rw [Nat.mul_assoc, cc] at lift
    have rearr : W.card * (vertices.card - 2).choose (s - 2) * s.choose 2 =
        (W.card*s.choose 2)*(vertices.card-2).choose (s-2) := by ac_rfl
    rw [rearr,← Nat.mul_assoc] at lift
    have pos := Nat.choose_pos (show s-2≤vertices.card-2 by omega)
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right_iff pos).mp lift)) budget
  obtain ⟨S,hs,small⟩ := someSmall
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  let edges := W.filter (· ⊆ S)
  let point (e : Finset V) (he : e∈edges) : V := Classical.choose
    (show e.Nonempty from card_pos.mp (by have eq := (mem_powersetCard.mp (valid (mem_filter.mp he).1)).2; omega))
  have belongs (e : Finset V) (he : e∈edges) : point e he ∈ e := Classical.choose_spec _
  let deleted := edges.attach.image fun e => point e.val e.property
  have fewer : deleted.card ≤ edges.card := by simpa [deleted] using (card_image_le (s:=edges.attach) (f:=fun e => point e.val e.property))
  have room : k ≤ (S \ deleted).card := by
    have h := le_card_sdiff deleted S
    dsimp only [edges] at fewer
    omega
  obtain ⟨K,subK,sk⟩ := exists_subset_card_eq room
  refine ⟨K,mem_powersetCard.mpr ⟨(subK.trans sdiff_subset).trans sub,sk⟩,disjoint_left.mpr ?_⟩
  intro e ek ew
  have eK := (mem_powersetCard.mp ek).1
  have he : e ∈ edges := mem_filter.mpr ⟨ew,(eK.trans subK).trans sdiff_subset⟩
  have dp : point e he ∈ deleted := mem_image.mpr ⟨⟨e,he⟩,mem_attach _ _,rfl⟩
  exact (mem_sdiff.mp (subK (eK (belongs e he)))).2 dp
end HybridIndependent

namespace HybridClique
open Finset
open HybridCapacity
open scoped Classical
variable {V : Type} [DecidableEq V]

-- All middle branches must fail on the chosen negatives. Selecting one short
-- clause in each branch lets a common clique and its completions defeat the root.
theorem obstruction (vertices : Finset V) {m k s d a b : Nat}
    (U : Finset (Finset V)) (ground : U=vertices.powersetCard 2)
    (half : U.card=2*m) (dm : d≤m) (ks : k≤s) (sv : s≤vertices.card) (two : 2≤s)
    (H : Finset (Finset (Finset V))) (inside : H⊆U.powersetCard m)
    (w : Fin a → Fin b → Finset (Finset V)) (within : ∀ i j, w i j ⊆ U)
    (negative : ∀ g∈H, ¬ accepts w g)
    (density : b*U.card.choose m < 2^d*H.card)
    (edgeBudget : (a*(d-1))*s.choose 2 < (s-k+1)*vertices.card.choose 2)
    (space : m+a*(d-1)≤U.card) (cliqueFits : k.choose 2≤m) :
    ∃ K∈vertices.powersetCard k,
      0 < ((U.powersetCard m).filter (fun g => K.powersetCard 2⊆g ∧ ¬ accepts w g)).card ∧
      (U.card-a*(d-1)-k.choose 2).choose (m-k.choose 2) ≤
        ((U.powersetCard m).filter (fun g => K.powersetCard 2⊆g ∧ ¬ accepts w g)).card := by
  classical
  have reject (i : Fin a) (g) (h : g∈H) : ∃ j, Disjoint g (w i j) := by
    by_contra! miss
    exact negative g h ⟨i,miss⟩
  choose pick small using fun i => short U half dm H inside (w i) (within i) (reject i) density
  let W := univ.biUnion fun i => w i (pick i)
  have valid : W⊆U := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact within i (pick i) hi
  have bound : W.card ≤ a*(d-1) := calc
    _ ≤ ∑ i, (w i (pick i)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin a, (d-1) := sum_le_sum fun i _ => by have := small i; omega
    _ = _ := by simp
  have hits := (Nat.mul_le_mul_right (s.choose 2) bound).trans_lt edgeBudget
  obtain ⟨K,hK,disj⟩ := HybridIndependent.avoid vertices W (by rwa [← ground]) ks sv two hits
  obtain ⟨Ksub,Kcard⟩ := mem_powersetCard.mp hK
  let C := K.powersetCard 2
  have cu : C⊆U := by
    rw [ground]
    intro e he
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨sub.trans Ksub,sz⟩
  have cs : C.card=k.choose 2 := by simp [C,card_powersetCard,Kcard]
  have jcount := joint U C m w pick cu (by rwa [cs]) disj
  let refused := (U.powersetCard m).filter fun g => C⊆g ∧ ¬accepts w g
  have counted : ((U \ W).card-C.card).choose (m-C.card) ≤ refused.card := by
    refine jcount.trans (card_le_card ?_)
    intro g hg
    obtain ⟨legal,cg,dead⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨legal,cg,root_off w pick g dead⟩
  rw [card_sdiff_of_subset valid,cs] at counted
  have base : U.card-a*(d-1)-k.choose 2 ≤ U.card-W.card-k.choose 2 := by omega
  have lb := (Nat.choose_le_choose (m-k.choose 2) base).trans counted
  have pos := Nat.choose_pos (show m-k.choose 2 ≤ U.card-a*(d-1)-k.choose 2 by omega)
  exact ⟨K,hK,pos.trans_le lb,lb⟩

end HybridClique

#print axioms HybridClique.obstruction
end PEqualNP.CircuitLowerBounds.HalfLayerBranchCover
