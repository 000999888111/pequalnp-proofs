import PEqualNP.Defs

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_meta_115688 :
have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)];
letI : ∀ R : Prop, Decidable R := Classical.propDecidable
∀ (P Q : Finset (Fin (42 : ℕ))), (∀ v ∈ P, (v : ℕ) < 21) → (∀ v ∈ Q, 21 ≤ (v : ℕ)) →
  let p := P.card
  let q := Q.card
  let E := ((P ×ˢ Q).filter (fun e : Fin (42 : ℕ) × Fin (42 : ℕ) => x1.Adj e.1 e.2)).card
  5 * (p + q) ≤ E + 105 ∧ 15 * p ≤ 2 * E + p * (p - 1) / 2 + 6 * (21 - q) + q := by
  have slopes (T : Finset (Fin 42)) (f : Fin 42 → Nat) (cap5 : ∀ x ∈ T, f x ≤ 5) :
      3*(∑ x ∈ T, f x) ≤ (∑ x ∈ T, (f x).choose 2) + 6*T.card ∧
      (∑ x ∈ T, f x) ≤ (∑ x ∈ T, (f x).choose 2) + T.card ∧
      (∑ x ∈ T, f x) ≤ 5*T.card := by
    have terms : ∀ n : Fin 6, 3*n.val ≤ n.val.choose 2+6 ∧ n.val ≤ n.val.choose 2+1 := by decide
    have st (x) (hx : x ∈ T) := terms ⟨f x, Nat.lt_succ_of_le (cap5 x hx)⟩
    have m := Finset.sum_le_sum (s:=T) (f:=fun x => 3*f x) (g:=fun x => (f x).choose 2+6) (fun x hx => (st x hx).1)
    have n := Finset.sum_le_sum (s:=T) (f:=f) (g:=fun x => (f x).choose 2+1) (fun x hx => (st x hx).2)
    have k := Finset.sum_le_sum (s:=T) (f:=f) (g:=fun _ => 5) cap5
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at m n k
    exact ⟨by simpa only [Nat.mul_comm T.card 6] using m, n, by simpa only [Nat.mul_comm T.card 5] using k⟩
  let P : Finset (Fin 42) := Finset.univ.filter fun x => x.val < 21
  let L : Finset (Fin 42) := Finset.univ.filter fun y => 21 ≤ y.val
  let N (y : Fin 42) := P.filter fun x => (y.val + 21 - x.val) % 21 ∈ ([0,5,7,17,20] : List Nat)
  have planeSize : P.card = 21 ∧ L.card = 21 := by
    dsimp only [P,L]
    decide
  have pointFive : ∀ x : Fin 42, x ∈ P → (L.filter (fun y => x ∈ N y)).card = 5 := by
    dsimp only [P,L,N]
    decide
  have lineFive : ∀ y : Fin 42, y ∈ L → (N y).card = 5 := by
    dsimp only [L,N]
    decide
  have c4 : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ((N y) ∩ (N z)).card ≤ 1 := by
    dsimp only [N,L,P]
    decide
  intro G X Y hp hq p q E
  have pts : X ⊆ P := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp x hx⟩
  have lines : Y ⊆ L := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ y, hq y hy⟩
  let d (y : Fin 42) := (X.filter fun x => x ∈ N y).card
  have inc (x : Fin 42) (hx : x ∈ X) (y : Fin 42) (hy : y ∈ Y) :
      G.Adj x y ↔ x ∈ N y := by
    constructor
    · intro h
      rcases h.2 with fwd | rev
      · exact Finset.mem_filter.mpr ⟨pts hx, fwd.2.2⟩
      · exact ((Nat.not_lt_of_ge (hq y hy)) rev.1).elim
    · intro h
      refine ⟨?_, Or.inl ⟨hp x hx, hq y hy, (Finset.mem_filter.mp h).2⟩⟩
      intro hxy
      have hlt := hp x hx
      have hge := hq y hy
      rw [hxy] at hlt
      omega
  have sumK : ∑ y ∈ Y, d y = E := by
    symm
    dsimp only [E, d]
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [inc x hx y hy]
  have sumL : ∑ y ∈ L, d y = 5 * X.card := by
    simp only [d, Finset.card_filter]
    rw [Finset.sum_comm]
    have pc (x : Fin 42) (hx : x ∈ X) := pointFive x (pts hx)
    simp only [Finset.card_filter] at pc
    rw [Finset.sum_congr rfl pc]
    simp [Nat.mul_comm]
  have maxD (y : Fin 42) (hy : y ∈ L) : d y ≤ 5 :=
    (Finset.card_le_card (show X.filter (fun x => x ∈ N y) ⊆ N y from
      fun _ h => (Finset.mem_filter.mp h).2)).trans_eq (lineFive y hy)
  let F (y : Fin 42) := (X.filter fun x => x ∈ N y).powersetCard 2
  have apart : (L : Set (Fin 42)).PairwiseDisjoint F := by
    intro y hy z hz hne
    apply Finset.disjoint_left.mpr
    intro T ty tz
    obtain ⟨sy,ct⟩ := Finset.mem_powersetCard.mp ty
    obtain ⟨sz,_⟩ := Finset.mem_powersetCard.mp tz
    have sub : T ⊆ N y ∩ N z := fun x hx => Finset.mem_inter.mpr
      ⟨(Finset.mem_filter.mp (sy hx)).2,(Finset.mem_filter.mp (sz hx)).2⟩
    have small := (Finset.card_le_card sub).trans (c4 y hy z hz hne)
    omega
  have sub : L.biUnion F ⊆ X.powersetCard 2 := by
    intro T ht
    obtain ⟨y,_,mem⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨s,n⟩ := Finset.mem_powersetCard.mp mem
    exact Finset.mem_powersetCard.mpr ⟨s.trans (Finset.filter_subset _ _),n⟩
  have cap : (∑ y ∈ L,(d y).choose 2) ≤ X.card.choose 2 := by
    simpa only [Finset.card_biUnion apart,F,Finset.card_powersetCard,d] using Finset.card_le_card sub
  let R := L \ Y
  have rs : R.card + Y.card = 21 :=
    (Finset.card_sdiff_add_card_eq_card lines).trans planeSize.2
  have es : (∑ y ∈ R, d y) + E = 5 * X.card := by
    rw [← sumK, show (∑ y ∈ R, d y) + ∑ y ∈ Y, d y = ∑ y ∈ L, d y from Finset.sum_sdiff lines, sumL]
  have ps : (∑ y ∈ R,(d y).choose 2) + (∑ y ∈ Y,(d y).choose 2) = ∑ y ∈ L,(d y).choose 2 :=
    Finset.sum_sdiff lines
  have rsBound := slopes R d (fun y hy => maxD y ((Finset.sdiff_subset : R ⊆ L) hy))
  have ksBound := slopes Y d (fun y hy => maxD y (lines hy))
  obtain ⟨boundR,_,boundFive⟩ := rsBound
  have boundK := ksBound.2.1
  rw [sumK] at boundK
  have raw : 5*(X.card+Y.card) ≤ E+105 ∧
      15*X.card ≤ 2*E+X.card.choose 2+6*(21-Y.card)+Y.card := by omega
  simpa only [p, q, Nat.choose_two_right] using raw
