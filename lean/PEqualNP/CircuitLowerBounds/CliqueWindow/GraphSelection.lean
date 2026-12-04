import PEqualNP.CircuitLowerBounds.CliqueWindow.EdgePrefixes
import PEqualNP.CircuitLowerBounds.CliqueWindow.RivalCliques

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace GraphBackground
open Finset UniformCliqueLayer
open scoped Classical
variable {V D : Type} [DecidableEq V] [Fintype V] [Fintype D] [Nonempty D]

-- Select an actual graph, prefix, pool and good plants together. The list C
-- contains the wide clauses; narrow clauses play no part in the sampling.
theorem select (A : Finset V) (f : D ↪ V) {k m r d h b : Nat}
    (C : Fin b → Finset (Finset V))
    (half : (Fintype.card V).choose 2=2*m) (kr : k^2≤Fintype.card D) (ak : k≤A.card)
    (smallR : r≤m) (prefixFrac : 8*(2*m-r)≤5*(2*m))
    (poolSize : k.choose 2+r+A.card.choose 2+(Fintype.card D).choose 2≤m)
    (legal : ∀ i, C i⊆edgeSet V) (wide : ∀ i, d≤(C i).card) (price : 8*b*5^d≤8^d)
    (hk : 2*h+1≤k) (margin : 32*k*(k*Fintype.card V)≤2^h) (cold : 32*k≤2^(k-1)) :
    let U := edgeSet V
    let block := (univ : Finset D).map f
    ∃ P∈U.powersetCard m, ∃ B∈P.powersetCard r, ∃ Q : Finset (Finset V),
      Q⊆P\B ∧ Q.card=k.choose 2 ∧ Disjoint Q (A.powersetCard 2) ∧ Disjoint Q (block.powersetCard 2) ∧
      (∀ i, ¬Disjoint B (C i)) ∧ ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k ∧
      A.card.choose k ≤ 2*((A.powersetCard k).filter (fun T => ¬ CompleteTail.bad univ P T)).card := by
  classical
  let U := edgeSet V
  let gs := U.powersetCard m
  let plants := A.powersetCard k
  let block := (univ : Finset D).map f
  let hi := gs.filter (fun P => ¬ComplementTheta.low (fun i j : D => rel P (f i) (f j)) k)
  let misses := univ.biUnion (fun i => HybridCapacity.offFamily U r (C i))
  let stuck := gs.filter (fun P => P.powersetCard r⊆misses)
  let bad := fun P => plants.filter (CompleteTail.bad univ P)
  have ucard : U.card=2*m := by simpa [U,edgeSet,card_powersetCard] using half
  have hiRate : gs.card≤2*hi.card := ThetaReserve.half f k kr half
  have valid : misses⊆U.powersetCard r := by
    intro B hb
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hit).1
  have raw := WidePrefix.allClauses U C legal wide (show r≤U.card by omega) (by decide : 5≤8)
    (by rwa [ucard])
  have cheap : 8*misses.card≤U.card.choose r := by
    apply (Nat.mul_le_mul_left_iff (show 0<8^d from Nat.pow_pos (by decide))).mp
    have h₁ := Nat.mul_le_mul_left 8 raw
    have h₂ := Nat.mul_le_mul_right (U.card.choose r) price
    calc
      _ = 8*(8^d*misses.card) := by ac_rfl
      _ ≤ _ := h₁
      _ = (8*b*5^d)*U.card.choose r := by ac_rfl
      _ ≤ _ := h₂
  have stuckRate : 8*stuck.card≤gs.card := by
    have cap := JointBackground.liftFailure U smallR (by omega : m≤U.card) misses valid
      (show 8*misses.card≤1*U.card.choose r by simpa using cheap)
    simpa [stuck,gs,card_powersetCard] using cap
  have swap : ∑ P∈gs, (bad P).card = ∑ T∈plants, (gs.filter (fun P => CompleteTail.bad univ P T)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=gs) (t:=plants) (fun P T => CompleteTail.bad univ P T)
  have each (T) (t : T∈plants) : 16*(gs.filter (fun P => CompleteTail.bad univ P T)).card≤gs.card := by
    have tk : T∈(univ : Finset V).powersetCard k :=
      mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp t).2⟩
    exact CompleteTail.fixed univ T tk ucard hk (by simpa using margin) cold
  have tail : 8*(∑ P∈gs, (bad P).card)≤gs.card*plants.card := calc
    _ ≤ 16*(∑ P∈gs, (bad P).card) := Nat.mul_le_mul_right _ (by decide)
    _ = ∑ T∈plants, 16*(gs.filter (fun P => CompleteTail.bad univ P T)).card := by rw [swap,mul_sum]
    _ ≤ ∑ _T∈plants, gs.card := sum_le_sum each
    _ = _ := by simp [Nat.mul_comm]
  have gp : 0<gs.card := by rw [show gs=U.powersetCard m from rfl,card_powersetCard]; exact Nat.choose_pos (by omega)
  have tp : 0<plants.card := by simpa [plants,card_powersetCard] using Nat.choose_pos ak
  obtain ⟨P,good,can,many⟩ := JointBackground.chooseBackground gs hi stuck plants bad (filter_subset ..)
    (fun _ _ => filter_subset ..) gp tp hiRate stuckRate tail
  obtain ⟨pm,theta⟩ := mem_filter.mp good
  have ex : ∃ B∈P.powersetCard r, B∉misses := by
    by_contra! fail
    exact can (mem_filter.mpr ⟨pm,fail⟩)
  obtain ⟨B,bp,clean⟩ := ex
  have szP := (mem_powersetCard.mp pm).2
  obtain ⟨subB,szB⟩ := mem_powersetCard.mp bp
  have bs : block.card=Fintype.card D := by simp [block]
  obtain ⟨Q,inc,sz,da,dd⟩ := JointBackground.pool P B (A.powersetCard 2) (block.powersetCard 2) subB
    (by simpa only [szB,card_powersetCard,bs,szP] using poolSize)
  refine ⟨P,pm,B,bp,Q,inc,sz,da,dd,?_,theta,?_⟩
  · intro i hit
    have bu : B∈U.powersetCard r := mem_powersetCard.mpr ⟨subB.trans (mem_powersetCard.mp pm).1,szB⟩
    exact clean (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨bu,hit⟩⟩)
  · have eq : plants \ bad P = plants.filter (fun T => ¬CompleteTail.bad univ P T) := by ext T; simp [bad]; tauto
    rw [eq] at many
    simpa only [plants,card_powersetCard] using many

end GraphBackground

end PEqualNP.CircuitLowerBounds.CliqueWindow
