import Mathlib.Combinatorics.Enumerative.DoubleCounting
import PEqualNP.CircuitLowerBounds.CliqueWindow.GraphDefinitions

namespace PEqualNP.CircuitLowerBounds.CliqueWindow

namespace WidePrefix
open Finset
variable {E : Type} [DecidableEq E]

private theorem ratio (p q d N r : Nat) (pq : p≤q) (rate : q*(r+d)≤p*(N+d)) :
    q^d*N.choose r ≤ p^d*(N+d).choose (r+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have prior : q*(r+d) ≤ p*(N+d) := by
      rw [Nat.add_succ,Nat.mul_succ,Nat.add_succ,Nat.mul_succ] at rate
      omega
    have pas := Nat.add_one_mul_choose_eq (N+d) (r+d)
    have step : q*(N+d).choose (r+d) ≤ p*(N+d+1).choose (r+d+1) := by
      apply (Nat.mul_le_mul_right_iff (show 0<r+d+1 by omega)).mp
      calc
        _ = (q*(r+(d+1)))*(N+d).choose (r+d) := by ac_rfl
        _ ≤ (p*(N+(d+1)))*(N+d).choose (r+d) := Nat.mul_le_mul_right _ rate
        _ = p*((N+d+1).choose (r+d+1)*(r+d+1)) := by rw [←pas]; ac_rfl
        _ = _ := by ac_rfl
    calc
      _ = q*(q^d*N.choose r) := by rw [Nat.pow_succ']; ac_rfl
      _ ≤ q*(p^d*(N+d).choose (r+d)) := Nat.mul_le_mul_left q (ih prior)
      _ = p^d*(q*(N+d).choose (r+d)) := by ac_rfl
      _ ≤ p^d*(p*(N+d+1).choose (r+d+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

-- Exact sampling without replacement. Every edge set of width at least d
-- has exponentially small probability of missing the common random prefix.
theorem emptyCap (U C : Finset E) {r d p q : Nat} (legal : C⊆U) (width : d≤C.card)
    (room : r≤U.card) (pq : p≤q) (rate : q*(U.card-r)≤p*U.card) :
    q^d*(HybridCapacity.offFamily U r C).card ≤ p^d*U.card.choose r := by
  obtain ⟨Z,zc,sz⟩ := exists_subset_card_eq width
  have zu := zc.trans legal
  have zd : d≤U.card := by rw [←sz]; exact card_le_card zu
  have sub : HybridCapacity.offFamily U r C ⊆ (U \ Z).powersetCard r := by
    intro g hg
    obtain ⟨ok,off⟩ := mem_filter.mp hg
    obtain ⟨gu,gs⟩ := mem_powersetCard.mp ok
    exact mem_powersetCard.mpr ⟨fun e eg => mem_sdiff.mpr ⟨gu eg,fun ez => disjoint_left.mp off eg (zc ez)⟩,gs⟩
  have first := card_le_card sub
  rw [card_powersetCard,card_sdiff_of_subset zu,sz] at first
  by_cases ok : r≤U.card-d
  · have eq := Nat.choose_symm ok
    have eq' := Nat.choose_symm room
    have up : U.card-d+d=U.card := by omega
    have adjusted : U.card-d-r+d=U.card-r := by omega
    have h := ratio p q d (U.card-d) (U.card-d-r) pq (by rwa [up,adjusted])
    rw [up,adjusted,eq,eq'] at h
    exact (Nat.mul_le_mul_left _ first).trans h
  · rw [Nat.choose_eq_zero_of_lt (by omega)] at first
    simp [Nat.eq_zero_of_le_zero first]

theorem allClauses {b d r p q : Nat} (U : Finset E) (C : Fin b → Finset E)
    (legal : ∀ i, C i ⊆ U) (width : ∀ i, d≤(C i).card) (room : r≤U.card)
    (pq : p≤q) (rate : q*(U.card-r)≤p*U.card) :
    q^d*(univ.biUnion (fun i => HybridCapacity.offFamily U r (C i))).card ≤
      b*p^d*U.card.choose r := calc
  _ ≤ q^d* ∑ i, (HybridCapacity.offFamily U r (C i)).card := Nat.mul_le_mul_left _ card_biUnion_le
  _ = ∑ i, q^d*(HybridCapacity.offFamily U r (C i)).card := mul_sum ..
  _ ≤ ∑ _ : Fin b, p^d*U.card.choose r := sum_le_sum fun i _ => emptyCap U _ (legal i) (width i) room pq rate
  _ = _ := by simp [Nat.mul_assoc]

end WidePrefix

namespace JointBackground
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]

-- Count half-layer graphs all of whose r-edge prefixes fail. Uniform
-- prefixes inside each m-set give the same upper failure fraction globally.
theorem liftFailure (U : Finset E) {r m x y : Nat} (rm : r≤m) (_mu : m≤U.card)
    (bad : Finset (Finset E)) (legal : bad⊆U.powersetCard r)
    (rate : x*bad.card≤y*(U.card.choose r)) :
    let stuck := (U.powersetCard m).filter fun P => P.powersetCard r ⊆ bad
    x*stuck.card≤y*U.card.choose m := by
  classical
  let stuck := (U.powersetCard m).filter fun P => P.powersetCard r ⊆ bad
  let ms := U.powersetCard m
  have sumOrder :
      ∑ P∈stuck, (bad.filter (·⊆P)).card = ∑ B∈bad, (stuck.filter (B⊆·)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=stuck) (t:=bad) (fun (P B : Finset E) => B⊆P)
  have cap : stuck.card*m.choose r ≤ bad.card*(U.card-r).choose (m-r) := calc
    _ = ∑ P∈stuck, m.choose r := by simp
    _ ≤ ∑ P∈stuck, (bad.filter (·⊆P)).card := by
      apply sum_le_sum
      intro P hp
      obtain ⟨pm,allBad⟩ := mem_filter.mp hp
      have sub : P.powersetCard r ⊆ bad.filter (·⊆P) := fun B hb =>
        mem_filter.mpr ⟨allBad hb,(mem_powersetCard.mp hb).1⟩
      simpa [card_powersetCard,(mem_powersetCard.mp pm).2] using card_le_card sub
    _ = _ := sumOrder
    _ ≤ ∑ _B∈bad, (U.card-r).choose (m-r) := by
      apply sum_le_sum
      intro B hb
      obtain ⟨bu,sz⟩ := mem_powersetCard.mp (legal hb)
      have sub : stuck.filter (B⊆·) ⊆ ms.filter (B⊆·) := fun P hp =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
      simpa [ms,card_filter_powersetCard_subset B U m bu (by omega),sz] using card_le_card sub
    _ = _ := by simp
  have fact := Nat.choose_mul (n:=U.card) rm
  have both := Nat.mul_le_mul_right ((U.card-r).choose (m-r)) rate
  have cancel : (x*stuck.card)*m.choose r ≤ (y*U.card.choose m)*m.choose r := calc
    _ ≤ x*(bad.card*(U.card-r).choose (m-r)) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ cap
    _ ≤ y*(U.card.choose r*(U.card-r).choose (m-r)) := by simpa only [Nat.mul_assoc] using both
    _ = _ := by rw [←fact,Nat.mul_assoc]
  exact (Nat.mul_le_mul_right_iff (Nat.choose_pos rm)).mp cancel

-- Crossing edges are eligible for removal. Only edges internal to an active
-- block or to a protected theta block can be forbidden.
theorem pool (P B A D : Finset E) (bp : B⊆P) {t : Nat}
    (budget : t+B.card+A.card+D.card ≤ P.card) :
    ∃ Q : Finset E, Q⊆P \ B ∧ Q.card=t ∧ Disjoint Q A ∧ Disjoint Q D := by
  let F := (P \ B) \ (A∪D)
  have room : t≤F.card := by
    have h := le_card_sdiff (A∪D) (P\B)
    rw [card_sdiff_of_subset bp] at h
    have := card_union_le A D
    dsimp [F]; omega
  obtain ⟨Q,qf,sz⟩ := exists_subset_card_eq room
  exact ⟨Q,qf.trans sdiff_subset,sz,
    disjoint_left.mpr fun e eq ea => (mem_sdiff.mp (qf eq)).2 (mem_union_left _ ea),
    disjoint_left.mpr fun e eq ed => (mem_sdiff.mp (qf eq)).2 (mem_union_right _ ed)⟩

-- Joint selection via counting. No independence between the three events.
theorem chooseBackground {P T : Type} [DecidableEq P] [DecidableEq T]
    (graphs high stuck : Finset P) (plants : Finset T) (bad : P → Finset T)
    (hs : high⊆graphs) (bs : ∀ p∈graphs, bad p⊆plants)
    (nonempty : 0<graphs.card) (tp : 0<plants.card)
    (enough : graphs.card≤2*high.card) (rare : 8*stuck.card≤graphs.card)
    (tail : 8*(∑ p∈graphs, (bad p).card)≤graphs.card*plants.card) :
    ∃ p∈high, p∉stuck ∧ plants.card≤2*(plants \ bad p).card := by
  classical
  let safe := high \ stuck
  have large : 3*graphs.card ≤ 8*safe.card := by
    have h := le_card_sdiff stuck high
    dsimp [safe]; omega
  by_contra! allSmall
  have charge : safe.card*plants.card ≤ 2* ∑ p∈graphs, (bad p).card := calc
    _ = ∑ _p∈safe, plants.card := by simp
    _ ≤ ∑ p∈safe, 2*(bad p).card := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ph,ns⟩ := mem_sdiff.mp hp
      have h := allSmall p ph ns
      rw [card_sdiff_of_subset (bs p (hs ph))] at h
      omega
    _ ≤ ∑ p∈graphs, 2*(bad p).card := sum_le_sum_of_subset (sdiff_subset.trans hs)
    _ = _ := (mul_sum ..).symm
  have low := Nat.mul_le_mul_right plants.card large
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos nonempty tp))
  rw [Nat.mul_assoc,Nat.mul_assoc] at low
  omega

end JointBackground

end PEqualNP.CircuitLowerBounds.CliqueWindow
