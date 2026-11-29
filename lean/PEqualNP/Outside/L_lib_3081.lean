import PEqualNP.Defs
import Mathlib.Data.Fintype.CardEmbedding

namespace PEqualNP.Outside.L_lib_3081

open scoped BigOperators
open Finset

noncomputable def freshEdges {n : ℕ} (D : Finset (Fin n × Fin n))
    (L R : Finset (Fin n)) : Finset (Fin n × Fin n) := by
  classical
  exact D.filter fun e => e.1 ∉ L ∧ e.2 ∉ R

theorem dense_fresh_edges {n : ℕ} (D : Finset (Fin n × Fin n))
    (L R : Finset (Fin n)) (hd : n*n ≤ 3*D.card)
    (hsmall : 12*(L.card+R.card) ≤ n) :
    n*n ≤ 4*(freshEdges D L R).card := by
  classical
  let bad := (L ×ˢ (univ : Finset (Fin n))) ∪ ((univ : Finset (Fin n)) ×ˢ R)
  have heq : freshEdges D L R = D \ bad := by
    ext e
    simp [freshEdges, bad]
  have hbad : bad.card ≤ n*(L.card+R.card) := by
    calc
      _ ≤ _ := card_union_le _ _
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have hcover := (card_le_card_sdiff_add_card (s := D) (t := bad)).trans
    (Nat.add_le_add_left hbad _)
  have hsmall' := Nat.mul_le_mul_left n hsmall
  rw [heq]
  nlinarith

noncomputable def matchingLayouts {n : ℕ} (j : ℕ) (D : Finset (Fin n × Fin n))
    (L R : Finset (Fin n)) : Finset (Fin j → Fin n × Fin n) := by
  classical
  exact univ.filter fun f =>
    (∀ i, f i ∈ freshEdges D L R) ∧
    Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2)

theorem mem_matchingLayouts {n j : ℕ} {D : Finset (Fin n × Fin n)}
    {L R : Finset (Fin n)} {f : Fin j → Fin n × Fin n} :
    f ∈ matchingLayouts j D L R ↔
      (∀ i, f i ∈ freshEdges D L R) ∧
      Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2) := by
  classical
  simp [matchingLayouts]

theorem matchingLayouts_lower {n : ℕ} (D : Finset (Fin n × Fin n))
    (hd : n*n ≤ 3*D.card) (q : ℕ) (hq : 4*q ≤ n*n)
    (j : ℕ) (L R : Finset (Fin n)) (hsmall : 12*(L.card+R.card+2*j) ≤ n) :
    q^j ≤ (matchingLayouts j D L R).card := by
  classical
  induction j generalizing L R with
  | zero =>
    simp only [pow_zero, Nat.one_le_iff_ne_zero, ne_eq, card_eq_zero]
    exact (nonempty_iff_ne_empty.mp ⟨Fin.elim0, mem_matchingLayouts.mpr
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩)
  | succ j ih =>
    let B := freshEdges D L R
    let tails := fun e : Fin n × Fin n => matchingLayouts j D (insert e.1 L) (insert e.2 R)
    have hB : q ≤ B.card := by
      have hf := dense_fresh_edges D L R hd (by omega)
      dsimp [B]
      omega
    have ht : ∀ e ∈ B, q^j ≤ (tails e).card := by
      intro e _
      apply ih
      have hL := card_insert_le e.1 L
      have hR := card_insert_le e.2 R
      omega
    have hmap : (B.sigma tails).card ≤ (matchingLayouts (j+1) D L R).card := by
      apply card_le_card_of_injOn (fun s : Σ e : Fin n × Fin n, Fin j → Fin n × Fin n =>
        Fin.cons s.1 s.2)
      · intro s hs
        rcases s with ⟨e, f⟩
        have hs' := mem_sigma.mp hs
        have hf := mem_matchingLayouts.mp hs'.2
        have hf' : ∀ i, f i ∈ D ∧ ((f i).1 ≠ e.1 ∧ (f i).1 ∉ L) ∧
            ((f i).2 ≠ e.2 ∧ (f i).2 ∉ R) := by
          intro i
          simpa [freshEdges] using hf.1 i
        refine mem_matchingLayouts.mpr ⟨?_, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun p => ?_) i
          · simpa using hs'.1
          · have hp := hf' p
            simpa [freshEdges] using And.intro hp.1 (And.intro hp.2.1.2 hp.2.2.2)
        · intro i l
          refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun r => ?_) l
          · simp
          · simp [(Ne.symm (hf' r).2.1.1)]
          · simp [(hf' p).2.1.1]
          · simpa using fun h => congrArg Fin.succ (hf.2.1 h)
        · intro i l
          refine Fin.cases ?_ (fun p => ?_) i <;> refine Fin.cases ?_ (fun r => ?_) l
          · simp
          · simp [(Ne.symm (hf' r).2.2.1)]
          · simp [(hf' p).2.2.1]
          · simpa using fun h => congrArg Fin.succ (hf.2.2 h)
      · intro s _ t _ h
        have h0 := congrFun h 0
        have h1 := funext fun i : Fin j => congrFun h i.succ
        have e0 : s.1 = t.1 := by simpa using h0
        have e1 : s.2 = t.2 := by simpa using h1
        cases s
        cases t
        simp_all
    calc
      q^(j+1) = q * q^j := by rw [pow_succ, Nat.mul_comm]
      _ ≤ B.card * q^j := Nat.mul_le_mul_right _ hB
      _ = ∑ _ ∈ B, q^j := by simp
      _ ≤ ∑ e ∈ B, (tails e).card := sum_le_sum ht
      _ = (B.sigma tails).card := (card_sigma _ _).symm
      _ ≤ _ := hmap

noncomputable def liveWirings {n j : ℕ} {PermIdx : Type*} [Fintype PermIdx]
    (ρ : PermIdx → Equiv.Perm (Fin j)) (D : Finset (Fin n × Fin n))
    (L R : Finset (Fin n)) (f : Fin j → Fin n × Fin n) : Finset PermIdx := by
  classical
  exact univ.filter fun π => (fun i => ((f i).1, (f (ρ π i)).2)) ∈ matchingLayouts j D L R

theorem exists_dense_wirings {n j q : ℕ} {PermIdx : Type*} [Fintype PermIdx]
    (ρ : PermIdx → Equiv.Perm (Fin j)) (D : Finset (Fin n × Fin n))
    (L R : Finset (Fin n)) (hd : n*n ≤ 3*D.card)
    (hsmall : 12*(L.card+R.card+2*j) ≤ n) (hq : 0 < q) (hn : n*n = 4*q) :
    ∃ f : Fin j → Fin n × Fin n,
      Fintype.card PermIdx ≤ 4^j * (liveWirings ρ D L R f).card := by
  classical
  have hnpos : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    simp [this] at hn
    omega
  let W := fun f => liveWirings ρ D L R f
  let p := fun (π : PermIdx) (f : Fin j → Fin n × Fin n) =>
    (fun i => ((f i).1, (f (ρ π i)).2)) ∈ matchingLayouts j D L R
  have hper (π : PermIdx) : q^j ≤ (univ.filter (p π)).card := by
    refine (matchingLayouts_lower D hd q hn.ge j L R hsmall).trans ?_
    apply card_le_card_of_injOn (fun (f : Fin j → Fin n × Fin n) i =>
      ((f i).1, (f ((ρ π).symm i)).2))
    · intro f hf
      simpa [p] using hf
    · intro f _ g _ he
      funext i
      have hi := congrFun he i
      have hi' := congrFun he (ρ π i)
      have hl := congrArg Prod.fst hi
      have hr' := congrArg Prod.snd hi'
      have hr : (f i).2 = (g i).2 := by simpa using hr'
      exact Prod.ext hl hr
  have hcounts : (∑ π : PermIdx, (univ.filter (p π)).card) = ∑ f, (W f).card := by
    simp only [W, liveWirings, card_filter, p]
    exact sum_comm
  let f₀ : Fin j → Fin n × Fin n := fun _ => (⟨0, hnpos⟩, ⟨0, hnpos⟩)
  obtain ⟨f, _, hf⟩ := exists_max_image univ (fun f => (W f).card)
    (show (univ : Finset (Fin j → Fin n × Fin n)).Nonempty from ⟨f₀, mem_univ _⟩)
  refine ⟨f, ?_⟩
  have bound : Fintype.card PermIdx * q^j ≤ (n*n)^j * (W f).card := by
    calc
      _ = ∑ _π : PermIdx, q^j := by simp
      _ ≤ ∑ π : PermIdx, (univ.filter (p π)).card := sum_le_sum fun π _ => hper π
      _ = ∑ a, (W a).card := hcounts
      _ ≤ ∑ _a : Fin j → Fin n × Fin n, (W f).card := sum_le_sum hf
      _ = _ := by simp
  rw [hn, mul_pow, mul_right_comm] at bound
  exact le_of_mul_le_mul_right bound (pow_pos hq _)

section Protocol

variable {α β : Type*}

theorem rectangle_correlation (S W : Finset α) (T Z : Finset β)
    (hW : W ⊆ S) (hZ : Z ⊆ T) (f : α → β → ℝ)
    (out : β → ℝ) (hout : ∀ y ∈ Z, out y ^ 2 = 1)
    (near : α → α → Prop) [DecidableRel near] (B : ℕ) (γ : ℝ)
    (hball : ∀ x ∈ S, (S.filter (near x)).card ≤ B)
    (hgram : ∀ x ∈ S, ∀ z ∈ S,
      (∑ y ∈ T, f x y * f z y) ≤ (T.card : ℝ) * (γ + if near x z then 1 else 0)) :
    (∑ u ∈ W ×ˢ Z, f u.1 u.2 * out u.2) ^ 2 ≤
      ((W.card : ℝ) * Z.card) * ((T.card : ℝ) * (γ * W.card + B)) := by
  classical
  let g := fun y => ∑ x ∈ W, f x y
  have hmoment : (∑ y ∈ T, g y ^ 2) ≤ (W.card : ℝ) * ((T.card : ℝ) * (γ * W.card + B)) := by
    have hsum (x : α) (hx : x ∈ W) :
        (∑ z ∈ W, ∑ y ∈ T, f x y * f z y) ≤ (T.card : ℝ) * (γ * W.card + B) := by
      have hsub : W.filter (near x) ⊆ S.filter (near x) := filter_subset_filter _ hW
      have hcount : ((W.filter (near x)).card : ℝ) ≤ B := by
        exact_mod_cast (card_le_card hsub).trans (hball x (hW hx))
      calc
        _ ≤ ∑ z ∈ W, (T.card : ℝ) * (γ + if near x z then 1 else 0) :=
          sum_le_sum fun z hz => hgram x (hW hx) z (hW hz)
        _ = (T.card : ℝ) * (γ * W.card + (W.filter (near x)).card) := by
          rw [← mul_sum, sum_add_distrib]
          simp [mul_comm]
        _ ≤ _ := by gcongr
    calc
      _ = ∑ x ∈ W, ∑ z ∈ W, ∑ y ∈ T, f x y * f z y := by
        simp only [g, pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        simp_rw [mul_comm (f x _)]
      _ ≤ ∑ x ∈ W, (T.card : ℝ) * (γ * W.card + B) := sum_le_sum hsum
      _ = _ := by simp
  have hrect : (∑ u ∈ W ×ˢ Z, f u.1 u.2 * out u.2) = ∑ y ∈ Z, g y * out y := by
    rw [sum_product_right]
    simp [g, sum_mul]
  have ho : (∑ y ∈ Z, out y ^ 2) = (Z.card : ℝ) := by
    rw [sum_congr rfl hout]
    simp
  rw [hrect]
  calc
    _ ≤ (∑ y ∈ Z, g y ^ 2) * (∑ y ∈ Z, out y ^ 2) := sum_mul_sq_le_sq_mul_sq Z g out
    _ ≤ ((W.card : ℝ) * ((T.card : ℝ) * (γ * W.card + B))) * Z.card := by
      rw [ho]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg hZ (fun y _ _ => sq_nonneg (g y))).trans hmoment
    _ = _ := by ring

theorem transcript_correlation {c h : ℕ} (S : Finset α) (T : Finset β)
    (send : α → Fin c → Fin h) (back : β → Fin h → Fin c)
    (out : β → Fin h → ℝ) (wire : α → β → Fin c)
    (hwire : ∀ x ∈ S, ∀ y ∈ T, ∀ v,
      back y (send x v) = v ↔ v = wire x y)
    (f : α → β → ℝ) (hout : ∀ y w, out y w ^ 2 = 1)
    (near : α → α → Prop) [DecidableRel near] (B : ℕ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hball : ∀ x ∈ S, (S.filter (near x)).card ≤ B)
    (hgram : ∀ x ∈ S, ∀ z ∈ S,
      (∑ y ∈ T, f x y * f z y) ≤ (T.card : ℝ) * (γ + if near x z then 1 else 0)) :
    (∑ u ∈ S ×ˢ T, f u.1 u.2 * out u.2 (send u.1 (wire u.1 u.2))) ^ 2 ≤
      ((S.card : ℝ) * T.card) *
        ((T.card : ℝ) * (γ * c * S.card + (c : ℝ) * h * B)) := by
  classical
  let C := Fin c × Fin h
  let X := fun z : C => S.filter fun x => send x z.1 = z.2
  let Y := fun z : C => T.filter fun y => back y z.2 = z.1
  let label : α × β → C := fun u => (wire u.1 u.2, send u.1 (wire u.1 u.2))
  let score : α × β → ℝ := fun u => f u.1 u.2 * out u.2 (label u).2
  have hrect (z : C) : X z ×ˢ Y z = (S ×ˢ T).filter (fun u => label u = z) := by
    ext ⟨x,y⟩
    rcases z with ⟨v,w⟩
    simp only [X, Y, mem_product, mem_filter, label]
    constructor
    · rintro ⟨⟨hx, hs⟩, ⟨hy, hb⟩⟩
      have hv := (hwire x hx y hy v).mp (hs.symm ▸ hb)
      exact ⟨⟨hx,hy⟩, Prod.ext hv.symm (hv ▸ hs)⟩
    · rintro ⟨⟨hx,hy⟩, he⟩
      have hv := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      change wire x y = v at hv
      change send x (wire x y) = w at hs
      have hb := (hwire x hx y hy (wire x y)).2 rfl
      rw [hs, hv] at hb
      exact ⟨⟨hx, hv ▸ hs⟩, ⟨hy, hb⟩⟩
  let val := fun z : C => ∑ u ∈ X z ×ˢ Y z, f u.1 u.2 * out u.2 z.2
  let a := fun z : C => ((X z).card : ℝ) * (Y z).card
  let b := fun z : C => (T.card : ℝ) * (γ * (X z).card + B)
  have hscore : (∑ u ∈ S ×ˢ T, score u) = ∑ z : C, val z := by
    rw [← sum_fiberwise (S ×ˢ T) label score]
    apply sum_congr rfl
    intro z _
    rw [← hrect]
    apply sum_congr rfl
    intro u hu
    have hu' : u ∈ (S ×ˢ T).filter (fun u => label u = z) := hrect z ▸ hu
    have hz : label u = z := (mem_filter.mp hu').2
    simp [score, hz]
  have ha : (∑ z : C, a z) = (S.card : ℝ) * T.card := by
    change (∑ z : C, ((X z).card : ℝ) * (Y z).card) = _
    simp_rw [← Nat.cast_mul, ← card_product, hrect]
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise
      (f := label) (t := univ) (fun _ _ => mem_univ _)]
  have hX (v : Fin c) : (∑ w : Fin h, ((X (v,w)).card : ℝ)) = S.card := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise
      (s := S) (f := fun x => send x v) (t := univ) (fun _ _ => mem_univ _)).symm
  have hb : (∑ z : C, b z) = (T.card : ℝ) * (γ * c * S.card + (c : ℝ) * h * B) := by
    simp only [b, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [C, hX, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    ring
  change (∑ u ∈ S ×ˢ T, score u) ^ 2 ≤ _
  rw [hscore, ← ha, ← hb]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun z _ => by dsimp [a]; positivity)
    (fun z _ => by dsimp [b]; positivity) (fun z _ =>
      rectangle_correlation S (X z) T (Y z) (filter_subset _ _) (filter_subset _ _)
        f (fun y => out y z.2) (fun y _ => hout y z.2) near B γ hball hgram)

def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem boolSign_agreement {δ : Type*} (P : Finset δ) (a b : δ → Bool) :
    (∑ x ∈ P, boolSign (a x) * boolSign (b x)) =
      2 * ((P.filter (fun x => a x = b x)).card : ℝ) - P.card := by
  classical
  have ht (x : δ) : boolSign (a x) * boolSign (b x) =
      2 * (if a x = b x then (1 : ℝ) else 0) - 1 := by
    cases a x <;> cases b x <;> norm_num [boolSign]
  simp_rw [ht]
  simp only [sum_sub_distrib, ← mul_sum, sum_boole, sum_const, nsmul_eq_mul, mul_one]

theorem seeded_protocol {c h seeds : ℕ} (hs : 0 < seeds)
    (S : Finset α) (T : Finset β) (hS : S.Nonempty) (hT : T.Nonempty)
    (send : Fin seeds → α → Fin c → Fin h) (back : Fin seeds → β → Fin h → Fin c)
    (out : Fin seeds → β → Fin h → Bool) (wire : Fin seeds → α → β → Fin c)
    (hwire : ∀ u, ∀ x ∈ S, ∀ y ∈ T, ∀ v,
      back u y (send u x v) = v ↔ v = wire u x y)
    (truth : α → β → Bool)
    (near : α → α → Prop) [DecidableRel near] (B : ℕ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hball : ∀ x ∈ S, (S.filter (near x)).card ≤ B)
    (hgram : ∀ x ∈ S, ∀ z ∈ S,
      (∑ y ∈ T, boolSign (truth x y) * boolSign (truth z y)) ≤
        (T.card : ℝ) * (γ + if near x z then 1 else 0)) :
    let hits := ∑ u : Fin seeds,
      ((S ×ˢ T).filter (fun xy => out u xy.2 (send u xy.1 (wire u xy.1 xy.2)) =
        truth xy.1 xy.2)).card
    let p := (hits : ℝ) / ((seeds * (S ×ˢ T).card : ℕ) : ℝ)
    (2*p-1)^2 ≤ (c : ℝ)*γ + (c : ℝ)*h*B/S.card := by
  classical
  let P := S ×ˢ T
  let g := fun u : Fin seeds => fun xy : α × β =>
    out u xy.2 (send u xy.1 (wire u xy.1 xy.2))
  let score := fun u : Fin seeds =>
    ∑ xy ∈ P, boolSign (truth xy.1 xy.2) * boolSign (g u xy)
  let K := ((S.card : ℝ) * T.card) *
    ((T.card : ℝ) * (γ * c * S.card + (c : ℝ) * h * B))
  have hscore (u : Fin seeds) : score u ^ 2 ≤ K :=
    transcript_correlation S T (send u) (back u) (fun y v => boolSign (out u y v))
      (wire u) (hwire u) (fun x y => boolSign (truth x y)) (fun _ _ => boolSign_sq _)
      near B γ hγ hball hgram
  have hsum : (∑ u : Fin seeds, score u) ^ 2 ≤ (seeds : ℝ)^2 * K := by
    calc
      _ = (∑ u : Fin seeds, score u * 1) ^ 2 := by simp
      _ ≤ (∑ u : Fin seeds, score u ^ 2) * ∑ _u : Fin seeds, (1 : ℝ) ^ 2 :=
        sum_mul_sq_le_sq_mul_sq univ score (fun _ => 1)
      _ ≤ (∑ _u : Fin seeds, K) * ∑ _u : Fin seeds, (1 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun u _ => hscore u) (by positivity)
      _ = _ := by simp; ring
  let hits := ∑ u : Fin seeds, (P.filter (fun xy => g u xy = truth xy.1 xy.2)).card
  have htotal : (∑ u : Fin seeds, score u) = 2*(hits : ℝ) - (seeds : ℝ) * P.card := by
    have he (u : Fin seeds) : score u =
        2 * ((P.filter (fun xy => g u xy = truth xy.1 xy.2)).card : ℝ) - P.card := by
      simpa only [score, mul_comm (boolSign (truth _ _))] using
        boolSign_agreement P (g u) (fun xy => truth xy.1 xy.2)
    simp_rw [he, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hits, Nat.cast_sum]
  have hs' : 0 < (seeds : ℝ) := by exact_mod_cast hs
  have hS' : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hT' : 0 < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  let D := (seeds : ℝ) * P.card
  have hD : 0 < D := by
    dsimp [D, P]
    push_cast [card_product]
    positivity
  change (2*((hits : ℝ)/((seeds * P.card : ℕ) : ℝ))-1)^2 ≤ _
  rw [Nat.cast_mul]
  change (2*((hits : ℝ)/D)-1)^2 ≤ _
  have hre : 2*((hits : ℝ)/D)-1 = (∑ u : Fin seeds, score u)/D := by
    rw [htotal]
    change _ = (2 * (hits : ℝ) - D) / D
    field_simp [hD.ne']
  rw [hre, div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).2
  refine hsum.trans_eq ?_
  dsimp [K, D, P]
  rw [card_product, Nat.cast_mul]
  field_simp [hS'.ne']

end Protocol

section PermutationSign

open Equiv Equiv.Perm

abbrev Bits (k : ℕ) := Fin k → Bool

def pairingTruth {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) : Bool :=
  decide ((∑ i : Fin k, (x i && y (π i)).toNat) % 2 = 0)

def permutationDistance {k : ℕ} (π σ : Perm (Fin k)) : ℕ :=
  let τ := σ⁻¹ * π
  τ.support.card - τ.cycleType.card

theorem pairing_sign_product {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) :
    boolSign (pairingTruth π x y) = ∏ i : Fin k, (-1 : ℝ)^((x i && y (π i)).toNat) := by
  rw [prod_pow_eq_pow_sum, neg_one_pow_eq_ite]
  simp [boolSign, pairingTruth, Nat.even_iff]

theorem column_pairing_correlation {k : ℕ} (π σ : Perm (Fin k)) (y : Bits k) :
    (∑ x : Bits k, boolSign (pairingTruth π x y) * boolSign (pairingTruth σ x y)) =
      if ∀ i, y (π i) = y (σ i) then (2 : ℝ)^k else 0 := by
  classical
  simp_rw [pairing_sign_product, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (-1 : ℝ)^((b && y (π i)).toNat) * (-1 : ℝ)^((b && y (σ i)).toNat))]
  have hb (i : Fin k) :
      (∑ b : Bool, (-1 : ℝ)^((b && y (π i)).toNat) * (-1 : ℝ)^((b && y (σ i)).toNat)) =
        if y (π i) = y (σ i) then 2 else 0 := by
    rw [show (univ : Finset Bool) = {false, true} by decide]
    cases y (π i) <;> cases y (σ i) <;> norm_num
  simp_rw [hb]
  by_cases h : ∀ i, y (π i) = y (σ i)
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem invariant_bits_card {k : ℕ} (τ : Perm (Fin k)) :
    Fintype.card {y : Bits k // ∀ i, y (τ i) = y i} ≤
      2^(k - τ.support.card + τ.cycleType.card) := by
  classical
  let O := Function.fixedPoints τ ⊕ {p // p ∈ τ.cycleFactorsFinset}
  let tag : Fin k → O := fun i =>
    if h : i ∈ τ.support then
      .inr ⟨τ.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
    else .inl ⟨i, notMem_support.mp h⟩
  have htag : Function.Surjective tag := by
    rintro (⟨i, hi⟩ | ⟨p, hp⟩)
    · exact ⟨i, by simp only [tag, dite_eq_right (notMem_support.mpr hi)]⟩
    · obtain ⟨i, hi⟩ := (mem_cycleFactorsFinset_iff.mp hp).1.nonempty_support
      have hs : i ∈ τ.support := mem_cycleFactorsFinset_support_le hp hi
      have he := cycle_is_cycleOf hi hp
      exact ⟨i, by simp only [tag, dite_eq_left hs, he]⟩
  have hav (y : {y : Bits k // ∀ i, y (τ i) = y i}) {i j : Fin k}
      (he : tag i = tag j) : y.val i = y.val j := by
    by_cases hi : i ∈ τ.support <;> by_cases hj : j ∈ τ.support
    · have he' : τ.cycleOf i = τ.cycleOf j := by
        simp only [tag, dite_eq_left hi, dite_eq_left hj] at he
        exact congrArg Subtype.val (Sum.inr.inj he)
      have hc := (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).2 he'
      obtain ⟨a, ha⟩ := hc.exists_nat_pow_eq
      have hv (b : ℕ) : y.val ((τ^b) i) = y.val i := by
        induction b with
        | zero => simp
        | succ b ih =>
          rw [pow_succ', Perm.mul_apply, y.property, ih]
      rw [← ha, hv]
    · simp only [tag, dite_eq_left hi, dite_eq_right hj, reduceCtorEq] at he
    · simp only [tag, dite_eq_right hi, dite_eq_left hj, reduceCtorEq] at he
    · have he' : i = j := by
        simp only [tag, dite_eq_right hi, dite_eq_right hj] at he
        exact congrArg Subtype.val (Sum.inl.inj he)
      rw [he']
  let rep := Function.surjInv htag
  have hrep := Function.rightInverse_surjInv htag
  have hc := Fintype.card_le_of_injective
    (fun y : {y : Bits k // ∀ i, y (τ i) = y i} => fun z : O => y.val (rep z)) (by
      intro y z he
      apply Subtype.ext
      funext i
      exact (hav y (hrep (tag i)).symm).trans ((congrFun he (tag i)).trans
        (hav z (hrep (tag i)).symm).symm))
  have hO : Fintype.card O = k - τ.support.card + τ.cycleType.card := by
    have hcard : τ.cycleFactorsFinset.card = τ.cycleType.card := by simp [cycleType_def]
    simp only [O, Fintype.card_sum, card_fixedPoints, sum_cycleType, Fintype.card_fin,
      Fintype.card_coe, hcard]
  simpa only [Fintype.card_fun, Fintype.card_bool, hO] using hc

theorem distance_add_orbits {k : ℕ} (τ : Perm (Fin k)) :
    (τ.support.card - τ.cycleType.card) + (k - τ.support.card + τ.cycleType.card) = k := by
  classical
  have h₁ : τ.support.card ≤ k := by simpa using card_le_univ τ.support
  have h₂ : τ.cycleType.card ≤ τ.support.card := by
    rw [← sum_cycleType]
    generalize he : τ.cycleType = s
    have hs : ∀ a ∈ s, 1 ≤ a := fun a ha =>
      (by decide : 1 ≤ 2).trans (two_le_of_mem_cycleType (he ▸ ha))
    clear he
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have hsum := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  omega

theorem permutation_gram {k : ℕ} (π σ : Perm (Fin k)) :
    (∑ xy : Bits k × Bits k,
      boolSign (pairingTruth π xy.1 xy.2) * boolSign (pairingTruth σ xy.1 xy.2)) ≤
      (4 : ℝ)^k / (2 : ℝ)^(permutationDistance π σ) := by
  classical
  let τ := σ⁻¹ * π
  let C := (univ : Finset (Bits k)).filter fun y => ∀ i, y (π i) = y (σ i)
  have hC : C.card ≤ 2^(k - τ.support.card + τ.cycleType.card) := by
    have hm (y : C) (i : Fin k) : y.val (σ (τ i)) = y.val (σ i) := by
      have hp := (mem_filter.mp y.property).2 i
      simpa [τ, Perm.mul_apply] using hp
    have hc := Fintype.card_le_of_injective
      (fun y : C => (⟨fun i => y.val (σ i), hm y⟩ :
        {y : Bits k // ∀ i, y (τ i) = y i})) (by
        intro y z he
        apply Subtype.ext
        funext i
        obtain ⟨j, rfl⟩ := σ.surjective i
        exact congrFun (congrArg Subtype.val he) j)
    exact (by simpa only [Fintype.card_coe] using hc :
      C.card ≤ Fintype.card {y : Bits k // ∀ i, y (τ i) = y i}).trans
      (invariant_bits_card τ)
  have hsum : (∑ xy : Bits k × Bits k,
      boolSign (pairingTruth π xy.1 xy.2) * boolSign (pairingTruth σ xy.1 xy.2)) =
      (C.card : ℝ) * (2 : ℝ)^k := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [column_pairing_correlation, ← sum_filter]
    simp [C]
  have hC' : (C.card : ℝ) ≤ (2 : ℝ)^(k - τ.support.card + τ.cycleType.card) := by exact_mod_cast hC
  rw [hsum]
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ ((2 : ℝ)^(k - τ.support.card + τ.cycleType.card) * (2 : ℝ)^k) *
        (2 : ℝ)^(permutationDistance π σ) := by gcongr
    _ = (4 : ℝ)^k := by
      rw [mul_right_comm, ← pow_add, permutationDistance, add_comm, distance_add_orbits τ]
      rw [← mul_pow]
      norm_num

end PermutationSign

section ExactProtocol

open Equiv

theorem exact_pairing_protocol (k b : ℕ) (hb : b ≤ k) :
    let h := (k.factorial / b.factorial) * b.choose (b/2)
    ∃ (sel : Bits k × Bits k → Fin (2^b))
      (send : Perm (Fin k) → Fin (2^b) → Fin h)
      (out : Bits k × Bits k → Fin h → Bool),
      ∀ π xy, out xy (send π (sel xy)) = pairingTruth π xy.1 xy.2 := by
  classical
  let h := (k.factorial / b.factorial) * b.choose (b/2)
  let row : Fin b ⊕ Fin (k-b) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (by omega))
  let rem := Fin (k-b) ↪ Fin k
  let Missing : rem → Type := fun f => {q : Fin k // q ∉ Set.range f}
  let enabled : Bits b → Finset (Fin b) := fun z => univ.filter (fun i => z i = true)
  let Code : Bits b → Type := fun z => Σ f : rem, {U : Finset (Missing f) // U.card = (enabled z).card}
  letI (f : rem) : Fintype (Missing f) := Fintype.ofFinite _
  letI (z : Bits b) : Fintype (Code z) := inferInstanceAs (Fintype (Σ f : rem, _))
  have hMissing (f : rem) : Fintype.card (Missing f) = b := by
    change Fintype.card ↥((Set.range f)ᶜ) = b
    have he := Fintype.card_compl_set (Set.range f)
    rw [Fintype.card_range, Fintype.card_fin, Fintype.card_fin] at he
    omega
  have hrem : Fintype.card rem = k.factorial / b.factorial := by
    have hfac := Nat.factorial_mul_descFactorial (n := k) (k := k-b) (by omega)
    rw [show k - (k-b) = b by omega] at hfac
    simpa only [rem, Fintype.card_embedding_eq, Fintype.card_fin] using
      (Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero b) hfac)
  have hCode (z : Bits b) : Fintype.card (Code z) ≤ h := by
    show Fintype.card (Σ f : rem, {U : Finset (Missing f) // U.card = (enabled z).card}) ≤ h
    rw [Fintype.card_sigma]
    simp only [Fintype.card_finset_len, hMissing, sum_const, card_univ, nsmul_eq_mul, hrem]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)
  let zcode : Bits b ≃ Fin (2^b) :=
    (Fintype.equivFin _).trans (finCongr (by simp [Bits]))
  let enc (z : Bits b) : Code z ↪ Fin h :=
    (Fintype.equivFin _).toEmbedding.trans
      ⟨Fin.castLE (hCode z), Fin.castLE_injective _⟩
  let trim (π : Perm (Fin k)) : rem :=
    ⟨fun j => π (row (.inr j)), by
      intro j l he
      exact Sum.inr.inj (row.injective (π.injective he))⟩
  let img (π : Perm (Fin k)) : Fin b → Missing (trim π) := fun i =>
    ⟨π (row (.inl i)), by
      rintro ⟨j, hj⟩
      have he : (Sum.inr j : Fin b ⊕ Fin (k-b)) = .inl i :=
        row.injective (π.injective hj)
      cases he⟩
  have himg (π : Perm (Fin k)) : Function.Injective (img π) := by
    intro i j he
    exact Sum.inl.inj (row.injective (π.injective (congrArg Subtype.val he)))
  let msg (z : Bits b) (π : Perm (Fin k)) : Code z :=
    ⟨trim π, ⟨(enabled z).image (img π), card_image_of_injective _ (himg π)⟩⟩
  let sel : Bits k × Bits k → Fin (2^b) := fun xy => zcode (fun i => xy.1 (row (.inl i)))
  let send : Perm (Fin k) → Fin (2^b) → Fin h := fun π u => enc (zcode.symm u) (msg (zcode.symm u) π)
  let out : Bits k × Bits k → Fin h → Bool := fun xy w =>
    decide (∃ π, send π (sel xy) = w ∧ pairingTruth π xy.1 xy.2 = true)
  have hcollision (xy : Bits k × Bits k) (π σ : Perm (Fin k))
      (he : send π (sel xy) = send σ (sel xy)) :
      pairingTruth π xy.1 xy.2 = pairingTruth σ xy.1 xy.2 := by
    let z : Bits b := fun i => xy.1 (row (.inl i))
    have hs : msg z π = msg z σ := by
      have he' : msg (zcode.symm (sel xy)) π = msg (zcode.symm (sel xy)) σ :=
        (enc _).injective he
      have hz : zcode.symm (sel xy) = z := zcode.symm_apply_apply z
      exact hz ▸ he'
    have htrim : trim π = trim σ := congrArg Sigma.fst hs
    have hcols : (enabled z).image (fun i => π (row (.inl i))) =
        (enabled z).image (fun i => σ (row (.inl i))) := by
      have ht := congrArg (fun m : Code z => m.2.val.image Subtype.val) hs
      simpa only [msg, img, image_image, Function.comp_def] using ht
    let val := fun (ρ : Perm (Fin k)) (i : Fin k) => (xy.1 i && xy.2 (ρ i)).toNat
    have hleft (ρ : Perm (Fin k)) :
        (∑ i : Fin b, val ρ (row (.inl i))) =
          ∑ u ∈ (enabled z).image (fun i => ρ (row (.inl i))), (xy.2 u).toNat := by
      rw [sum_image]
      · simp only [enabled, sum_filter]
        apply sum_congr rfl
        intro i _
        cases hzi : xy.1 (row (.inl i)) <;> simp [val, z, hzi]
      · intro i _ j _ he
        exact Sum.inl.inj (row.injective (ρ.injective he))
    have hsum (ρ : Perm (Fin k)) : (∑ i : Fin k, val ρ i) =
        (∑ i : Fin b, val ρ (row (.inl i))) + ∑ i : Fin (k-b), val ρ (row (.inr i)) := by
      rw [← Equiv.sum_comp row, Fintype.sum_sum_type]
    have htotal : (∑ i, val π i) = ∑ i, val σ i := by
      rw [hsum π, hsum σ, hleft π, hleft σ, hcols]
      congr 1
      apply sum_congr rfl
      intro i _
      have hi : π (row (.inr i)) = σ (row (.inr i)) :=
        congrArg (fun f : rem => f i) htrim
      simp only [val, hi]
    change decide ((∑ i, val π i) % 2 = 0) = decide ((∑ i, val σ i) % 2 = 0)
    rw [htotal]
  refine ⟨sel, send, out, ?_⟩
  intro π xy
  apply Bool.eq_iff_iff.mpr
  simp only [out, decide_eq_true_eq]
  exact ⟨fun ⟨σ, hs, ht⟩ => (hcollision xy σ π hs) ▸ ht, fun hp => ⟨π, rfl, hp⟩⟩

end ExactProtocol

-- The switch and path lemmas below are adapted from L-lib-2934.
abbrev Lane := Fin 4

def a : Lane → Lane := ![0, 3, 2, 1]
def b : Lane → Lane := ![1, 0, 3, 2]
def j : Lane → Lane := ![2, 3, 0, 1]

def select (pick : Bool) (perm : Lane → Lane) (i : Lane) : Lane :=
  if pick then perm i else i

def block (x y : Bool) (i : Lane) : Lane :=
  select y b (select x a (select y b (select x a i)))

theorem j_inv : ∀ i, j (j i) = i := by decide

def shift (count : ℕ) (i : Lane) : Lane := if count % 2 = 0 then i else j i

theorem shift_add (m n : ℕ) (i : Lane) : shift m (shift n i) = shift (m+n) i := by
  unfold shift
  split <;> split <;> split <;> first | omega | rfl | exact j_inv i

def edge {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edge D)

def Good {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private theorem opposite : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

theorem good_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    Good D s t ↔ ¬Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c,p,l,r,hcp,hs,ht,hc,hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i,j⟩, he, rfl, rfl⟩ := e
        exact opposite c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l,here], by simp [r,reach,disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l,r] <;> split <;> decide
    · rintro ⟨i,j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i,j),he,rfl,rfl⟩
      have iff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

section Paths

variable {V : Type*} {L : ℕ}

def Along (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

structure Paths (V : Type*) (L : ℕ) where
  walk : Fin 2 × Fin (L+1) → V ⊕ V
  unique : Function.Injective walk
  step : Fin 2 × Fin L → V × V
  joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p,i.castSucc)) (walk (p,i.succ)) (step (p,i))

namespace Paths

variable (paths : Paths V L)

noncomputable def edges : Finset (V × V) := by
  classical exact Finset.univ.image paths.step

private theorem endpoints {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem step_injective : Function.Injective paths.step := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h₁ := paths.joins p i
  rw [h] at h₁
  rcases endpoints h₁ (paths.joins q j) with ⟨l,r⟩ | ⟨l,r⟩
  · have eq := paths.unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (congrArg (fun z : Fin (L+1) => z.val) eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L+1) => z.2.val) (paths.unique r)
    simp at one two
    omega

theorem card_edges : paths.edges.card = 2 * L := by
  classical
  simp [edges, Finset.card_image_of_injective _ paths.step_injective]

theorem step_mem (p : Fin 2) (i : Fin L) : paths.step (p,i) ∈ paths.edges := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem adjacent (p : Fin 2) (i : Fin L) :
    Connected paths.edges (paths.walk (p,i.castSucc)) (paths.walk (p,i.succ)) := by
  have link : Connected paths.edges (.inl (paths.step (p,i)).1) (.inr (paths.step (p,i)).2) :=
    .rel _ _ ⟨_,paths.step_mem p i,rfl,rfl⟩
  rcases paths.joins p i with ⟨h,k⟩ | ⟨h,k⟩ <;> rw [h,k]
  · exact link
  · exact .symm _ _ link

theorem path_connected (p : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (p,j)) := by
  have from_zero (idx : Fin (L+1)) :
      Connected paths.edges (paths.walk (p,0)) (paths.walk (p,idx)) := by
    induction idx using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact .trans _ _ _ ih (paths.adjacent p j)
  exact .trans _ _ _ (.symm _ _ (from_zero i)) (from_zero j)

theorem connected_iff (p q : Fin 2) (i j : Fin (L+1)) :
    Connected paths.edges (paths.walk (p,i)) (paths.walk (q,j)) ↔ p = q := by
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L+1), paths.walk (p,z) = u
    have edge_preserves {v w} (hvw : edge paths.edges v w) : onPath v ↔ onPath w := by
      classical
      obtain ⟨e,he,rfl,rfl⟩ := hvw
      obtain ⟨⟨r,i⟩,_,rfl⟩ := Finset.mem_image.mp he
      have eqPath (a b : Fin (L+1)) : onPath (paths.walk (r,a)) ↔ onPath (paths.walk (r,b)) := by
        constructor <;> rintro ⟨z,hz⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨b, by rw [eq]⟩
        · have eq : p = r := congrArg Prod.fst (paths.unique hz)
          exact ⟨a, by rw [eq]⟩
      rcases paths.joins r i with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [← ha, ← hb]
        apply eqPath
      · rw [← ha, ← hb]
        apply eqPath
    have stable {u v} (h : Connected paths.edges u v) : onPath u ↔ onPath v := by
      induction h with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    obtain ⟨z,hz⟩ := (stable h).mp ⟨i,rfl⟩
    exact congrArg Prod.fst (paths.unique hz)
  · rintro rfl
    exact paths.path_connected p i j

theorem good_endpoints (s t : V) (p q : Fin 2) (i j : Fin (L+1))
    (hs : paths.walk (p,i) = .inl s) (ht : paths.walk (q,j) = .inr t) :
    Good paths.edges s t ↔ p ≠ q := by
  rw [good_iff, ← hs, ← ht, paths.connected_iff]
end Paths
end Paths

private theorem rowColCount {n : ℕ} (D : Finset (Fin n × Fin n)) (T : Finset (Fin n)) :
    (∑ y ∈ T, (univ.filter (fun x : Fin n => (x,y) ∈ D)).card) =
      ∑ x : Fin n, (T.filter (fun y => (x,y) ∈ D)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem allColCount {n : ℕ} (D : Finset (Fin n × Fin n)) :
    (∑ y : Fin n, (univ.filter (fun x : Fin n => (x,y) ∈ D)).card) = D.card := by
  rw [rowColCount]
  simp only [Finset.card_filter]
  rw [← Finset.sum_product _ _ (fun xy => if xy ∈ D then 1 else 0)]
  simp

private theorem dense_fresh_rectangle {n : ℕ} (hn : 1024 ≤ n)
    (D : Finset (Fin n × Fin n)) (hd : n*n ≤ 3*D.card)
    (L R : Finset (Fin n)) (hLR : 8*(L.card+R.card) ≤ n) :
    ∃ u v j k : Fin n, u ≠ v ∧ j ≠ k ∧ u ∉ L ∧ v ∉ L ∧ j ∉ R ∧ k ∉ R ∧
      (u,j) ∈ D ∧ (u,k) ∈ D ∧ (v,j) ∈ D ∧ (v,k) ∈ D := by
  classical
  let bad := (L ×ˢ univ) ∪ (univ ×ˢ R)
  let E := D \ bad
  have hbad : bad.card ≤ n*(L.card+R.card) := by
    dsimp [bad]
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have hleft : D.card ≤ E.card + n*(L.card+R.card) :=
    (Finset.card_le_card_sdiff_add_card (s:=D) (t:=bad)).trans (Nat.add_le_add_left hbad _)
  let col := fun y : Fin n => (univ.filter (fun x : Fin n => (x,y) ∈ E)).card
  let hot := univ.filter (fun y => n/8 < col y)
  have heq : (∑ y : Fin n, col y) = E.card := allColCount E
  have hcold : (∑ y ∈ univ \ hot, col y) ≤ n*(n/8) := by
    calc
      _ ≤ ∑ _y ∈ univ \ hot, n/8 := Finset.sum_le_sum fun y hy => by
        have := (Finset.mem_sdiff.mp hy).2
        simpa [hot] using this
      _ ≤ _ := by
        simp only [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (univ \ hot))
  have hsplit := Finset.sum_sdiff (s₁:=hot) (s₂:=univ) (Finset.subset_univ hot) (f:=col)
  have hhot : n*16 < ∑ y ∈ hot, col y := by
    rw [heq] at hsplit
    have h₁ := Nat.mul_le_mul_left n hLR
    have h₂ := Nat.mul_le_mul_left n (Nat.div_mul_le_self n 8)
    have h₃ := Nat.mul_le_mul_left n hn
    nlinarith
  rw [show (∑ y ∈ hot, col y) = _ from rowColCount E hot] at hhot
  obtain ⟨u, hu⟩ : ∃ u : Fin n, 16 ≤ (hot.filter (fun y => (u,y) ∈ E)).card := by
    by_contra! nope
    have hle := Finset.sum_le_sum (s:=univ) (g:=fun (_ : Fin n) => 16) (fun u _ => (nope u).le)
    simp at hle
    omega
  obtain ⟨T, hT, h16⟩ := Finset.exists_subset_card_eq hu
  have hTcol : ∀ y ∈ T, n/8 < col y := by
    intro y hy
    exact (mem_filter.mp (mem_filter.mp (hT hy)).1).2
  have hTedge : ∀ y ∈ T, (u,y) ∈ E := fun _ hy => (mem_filter.mp (hT hy)).2
  have hTsum : 16*(n/8+1) ≤ ∑ y ∈ T, col y := by
    simpa [h16] using (Finset.sum_le_sum (s:=T) (f:=fun _ => n/8+1) (fun y hy => hTcol y hy))
  rw [show (∑ y ∈ T, col y) = _ from rowColCount E T] at hTsum
  let row := fun x : Fin n => (T.filter (fun y => (x,y) ∈ E)).card
  have hurow : row u ≤ 16 := h16 ▸ Finset.card_filter_le _ _
  obtain ⟨v, huv, hv⟩ : ∃ v : Fin n, v ≠ u ∧ 1 < row v := by
    by_contra! nope
    have hle := Finset.sum_le_sum (s:=univ.erase u) (g:=fun (_ : Fin n) => 1) (fun v hv => nope v (Finset.mem_erase.mp hv).1)
    have he := Finset.sum_erase_add univ row (Finset.mem_univ u)
    have hcard := Finset.card_le_univ (univ.erase u)
    simp at hle hcard
    change _ ≤ ∑ x, row x at hTsum
    omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hv
  obtain ⟨hjT, hvj⟩ := mem_filter.mp hj
  obtain ⟨hkT, hvk⟩ := mem_filter.mp hk
  have clean : ∀ {x y : Fin n}, (x,y) ∈ E → x ∉ L ∧ y ∉ R ∧ (x,y) ∈ D := by
    intro x y h
    simpa [E,bad, and_assoc,and_left_comm,and_comm] using h
  obtain ⟨huL,hjR,huj⟩ := clean (hTedge j hjT)
  obtain ⟨_,hkR,huk⟩ := clean (hTedge k hkT)
  obtain ⟨hvL,_,hvj'⟩ := clean hvj
  exact ⟨u,v,j,k,huv.symm,hjk,huL,hvL,hjR,hkR,huj,huk,hvj',(clean hvk).2.2⟩

private theorem packing_cons {n m : ℕ} {S : Finset (Fin n)}
    {a : Fin 2 → Fin n} {p : Fin m → Fin 2 → Fin n}
    (ha : Function.Injective a) (haS : ∀ i, a i ∉ S)
    (hp : ∀ i x j y, p i x = p j y → i = j ∧ x = y)
    (hfree : ∀ i x, p i x ∉ S ∪ Finset.univ.image a) :
    (∀ i x j y, Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p i x = Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p j y → i = j ∧ x = y) ∧
    (∀ i x, Fin.cons (α:=fun _ : Fin (m+1) => Fin 2 → Fin n) a p i x ∉ S) := by
  classical
  constructor
  · intro i x j y
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [ha.eq_iff]
    · intro h
      exact False.elim (hfree j y (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by simpa using h⟩)))
    · intro h
      exact False.elim (hfree i x (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by simpa using h.symm⟩)))
    · simpa using hp i x j y
  · intro i x
    refine Fin.cases (by simpa using haS x) (fun k => ?_) i
    simpa using (fun h => hfree k x (Finset.mem_union_left _ h) : p k x ∉ S)

private theorem pack_dense_rectangles {n : ℕ} (hn : 1024 ≤ n)
    (m : ℕ) (D : Fin m → Finset (Fin n × Fin n)) (hd : ∀ i, n*n ≤ 3*(D i).card)
    (L R : Finset (Fin n)) (hLR : 8*(4*m + L.card + R.card) ≤ n) :
    ∃ l r : Fin m → Fin 2 → Fin n,
      (∀ i a j b, l i a = l j b → i = j ∧ a = b) ∧
      (∀ i a j b, r i a = r j b → i = j ∧ a = b) ∧
      (∀ i a, l i a ∉ L) ∧ (∀ i a, r i a ∉ R) ∧
      ∀ i a b, (l i a, r i b) ∈ D i := by
  classical
  induction m generalizing L R with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨u,v,j,k,huv,hjk,hu,hv,hj,hk,huj,huk,hvj,hvk⟩ :=
      dense_fresh_rectangle hn (D 0) (hd 0) L R (by omega)
    let a : Fin 2 → Fin n := ![u,v]
    let b : Fin 2 → Fin n := ![j,k]
    have ai : Function.Injective a := by intro x y; fin_cases x <;> fin_cases y <;> simp [a, huv, huv.symm]
    have bi : Function.Injective b := by intro x y; fin_cases x <;> fin_cases y <;> simp [b, hjk, hjk.symm]
    have an : ∀ x, a x ∉ L := by intro x; fin_cases x <;> assumption
    have bn : ∀ x, b x ∉ R := by intro x; fin_cases x <;> assumption
    have ae : ∀ x y, (a x, b y) ∈ D 0 := by intro x y; fin_cases x <;> fin_cases y <;> assumption
    let L' := L ∪ Finset.univ.image a
    let R' := R ∪ Finset.univ.image b
    have lim {S : Finset (Fin n)} (f : Fin 2 → Fin n) : (S ∪ Finset.univ.image f).card ≤ S.card + 2 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      simpa using Finset.card_image_le (s:=Finset.univ) (f:=f)
    obtain ⟨l,r,li,ri,ln,rn,edges⟩ :=
      ih (fun i => D i.succ) (fun i => hd i.succ) L' R' (by
        have hl : L'.card ≤ L.card + 2 := lim a
        have hr : R'.card ≤ R.card + 2 := lim b
        omega)
    obtain ⟨lin,lout⟩ := packing_cons ai an li ln
    obtain ⟨rin,rout⟩ := packing_cons bi bn ri rn
    refine ⟨Fin.cons a l, Fin.cons b r, lin, rin, lout, rout, ?_⟩
    intro i x y
    exact Fin.cases (by simpa using ae x y) (fun t => by simpa using edges t x y) i

section Bank

open Equiv

def rowLane (p : Lane) : Bool := p.val % 2 = 1

def usesRow (t : Fin 18) (p : Lane) : Bool :=
  rowLane p && decide (t.val < 4 ∨ 8 ≤ t.val ∧ t.val < 12 ∨ 16 ≤ t.val)

def blueArc (t : Fin 17) (p : Lane) : Bool :=
  (decide (t.val = 1 ∨ t.val = 9) && rowLane p) || decide (t.val = 5 ∨ t.val = 13)

def redArc (t : Fin 17) (p : Lane) : Bool :=
  decide (usesRow t.castSucc p ≠ usesRow t.succ p)

def localStep (x y : Bool) (t : Fin 17) (p : Lane) : Lane :=
  if t.val = 1 ∨ t.val = 9 then select x a p
  else if t.val = 5 ∨ t.val = 13 then select y b p else p

def localLane (x y : Bool) (t : Fin 18) (p : Lane) : Lane :=
  if t.val ≤ 1 then p
  else if t.val ≤ 5 then select x a p
  else if t.val ≤ 9 then select y b (select x a p)
  else if t.val ≤ 13 then select x a (select y b (select x a p))
  else block x y p

theorem localLane_step : ∀ x y (t : Fin 17) p,
    localLane x y t.succ p = localStep x y t (localLane x y t.castSucc p) := by decide +kernel

theorem localLane_injective : ∀ x y t, Function.Injective (localLane x y t) := by decide +kernel

theorem localLane_first : ∀ x y p, localLane x y 0 p = p := by decide

theorem localLane_last : ∀ x y p,
    localLane x y (Fin.last 17) p = shift (x && y).toNat p := by decide +kernel

theorem rowLane_shift (n : ℕ) (p : Lane) : rowLane (shift n p) = rowLane p := by
  unfold shift
  split
  · rfl
  · exact (show ∀ q, rowLane (j q) = rowLane q by decide) p

theorem shift_twice (n : ℕ) (p : Lane) : shift n (shift n p) = p := by
  unfold shift
  split <;> simp_all [j_inv]

theorem fixed_localStep : ∀ (t : Fin 17) (p : Lane), blueArc t p = false →
    ∀ x y, localStep x y t p = p := by decide +kernel

theorem blue_localStep : ∀ (t : Fin 17) (p : Lane), blueArc t p = true →
    ∀ x y, usesRow t.succ (localStep x y t p) = usesRow t.castSucc p := by decide +kernel

theorem blue_row_step : ∀ (t : Fin 17) (p : Lane), blueArc t p = true →
    usesRow t.castSucc p = true → ∀ x y y', localStep x y t p = localStep x y' t p := by decide +kernel

theorem blue_col_step : ∀ (t : Fin 17) (p : Lane), blueArc t p = true →
    usesRow t.castSucc p = false → ∀ x x' y, localStep x y t p = localStep x' y t p := by decide +kernel

theorem red_not_blue : ∀ (t : Fin 17) (p : Lane), redArc t p = true → blueArc t p = false := by
  decide +kernel

abbrev BankSite (k : ℕ) := Fin k × Fin 18 × Lane

def physicalIndex {k : ℕ} (π : Perm (Fin k)) (r : Bool) (i : Fin k) : Fin k :=
  if r then i else π i

def virtualIndex {k : ℕ} (π : Perm (Fin k)) (r : Bool) (i : Fin k) : Fin k :=
  if r then i else π.symm i

theorem physicalIndex_virtual {k : ℕ} (π : Perm (Fin k)) (r : Bool) (i : Fin k) :
    physicalIndex π r (virtualIndex π r i) = i := by cases r <;> simp [physicalIndex, virtualIndex]

theorem physicalIndex_injective {k : ℕ} (π : Perm (Fin k)) (r : Bool) :
    Function.Injective (physicalIndex π r) := by
  cases r
  · exact π.injective
  · exact Function.injective_id

theorem virtualIndex_injective {k : ℕ} (π : Perm (Fin k)) (r : Bool) :
    Function.Injective (virtualIndex π r) := by
  cases r
  · exact π.symm.injective
  · exact Function.injective_id

def blockBit {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (r : Bool) (c : Fin k) : Bool :=
  x (virtualIndex π r c) && y (π (virtualIndex π r c))

def prefixCount {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (r : Bool) (c : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin k => i.val < c), (blockBit π x y r i).toNat

theorem prefixCount_step {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (r : Bool) (c : Fin k) :
    prefixCount π x y r (c.val+1) = prefixCount π x y r c.val + (blockBit π x y r c).toNat := by
  classical
  have he : (univ.filter (fun i : Fin k => i.val < c.val+1)) =
      insert c (univ.filter (fun i : Fin k => i.val < c.val)) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [prefixCount, prefixCount, he, sum_insert (by simp)]
  omega

theorem prefixCount_full {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (r : Bool) :
    prefixCount π x y r k = ∑ i : Fin k, (x i && y (π i)).toNat := by
  cases r
  · simpa [prefixCount, blockBit, virtualIndex, Fin.isLt] using
      Equiv.sum_comp π.symm (fun i => (x i && y (π i)).toNat)
  · simp [prefixCount, blockBit, virtualIndex]

def bankNode {k : ℕ} (π : Perm (Fin k)) (x y : Bits k)
    (p : Lane) (c : Fin k) (t : Fin 18) : BankSite k :=
  let r := rowLane p
  let i := virtualIndex π r c
  let q := localLane (x i) (y (π i)) t (shift (prefixCount π x y r c.val) p)
  (physicalIndex π (usesRow t q) i, t, q)

theorem bankNode_injective {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) :
    Function.Injective (fun v : BankSite k => bankNode π x y v.2.2 v.1 v.2.1) := by
  rintro ⟨c,t,p⟩ ⟨d,u,q⟩ he
  let i := virtualIndex π (rowLane p) c
  let j := virtualIndex π (rowLane q) d
  let s := shift (prefixCount π x y (rowLane p) c.val) p
  let z := shift (prefixCount π x y (rowLane q) d.val) q
  let P := localLane (x i) (y (π i)) t s
  let Q := localLane (x j) (y (π j)) u z
  change (physicalIndex π (usesRow t P) i,t,P) =
    (physicalIndex π (usesRow u Q) j,u,Q) at he
  have ht := congrArg (fun v : BankSite k => v.2.1) he
  have hp := congrArg (fun v : BankSite k => v.2.2) he
  have hi := congrArg (fun v : BankSite k => v.1) he
  change t = u at ht
  change P = Q at hp
  change physicalIndex π (usesRow t P) i = physicalIndex π (usesRow u Q) j at hi
  rw [← ht, ← hp] at hi
  have hij := physicalIndex_injective π _ hi
  have hloc : localLane (x i) (y (π i)) t s = localLane (x i) (y (π i)) t z := by
    change localLane (x i) (y (π i)) t s = localLane (x j) (y (π j)) u z at hp
    simpa only [← ht, ← hij] using hp
  have hsz := localLane_injective _ _ _ hloc
  have hr : rowLane p = rowLane q := by
    simpa only [s, z, rowLane_shift] using congrArg rowLane hsz
  have hc : c = d := virtualIndex_injective π (rowLane p) (by simpa only [i, j, ← hr] using hij)
  have hpq : p = q := by
    have he := congrArg (shift (prefixCount π x y (rowLane p) c.val)) hsz
    simpa only [s, z, ← hc, ← hr, shift_twice] using he
  rw [ht,hc,hpq]

theorem bankNode_first {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (p : Lane) (c : Fin k) :
    bankNode π x y p c 0 = (c,0,shift (prefixCount π x y (rowLane p) c.val) p) := by
  simp [bankNode, localLane_first, usesRow, rowLane_shift, physicalIndex_virtual]

theorem bankNode_last {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) (p : Lane) (c : Fin k) :
    bankNode π x y p c (Fin.last 17) =
      (c,Fin.last 17,shift (prefixCount π x y (rowLane p) (c.val+1)) p) := by
  simp only [bankNode, localLane_last]
  have h := prefixCount_step π x y (rowLane p) c
  unfold blockBit at h
  rw [shift_add, Nat.add_comm, ← h]
  simp [usesRow, rowLane_shift, physicalIndex_virtual]

abbrev LocalArc := Fin 17 × Lane
abbrev RedSlot := {s : LocalArc // redArc s.1 s.2 = true}
abbrev BlueSlot := {s : LocalArc // blueArc s.1 s.2 = true}

theorem redSlot_card : Fintype.card RedSlot = 8 := by decide +kernel

theorem red_odd : ∀ s : RedSlot, s.val.1.val % 2 = 1 := by decide +kernel

theorem blue_odd : ∀ s : BlueSlot, s.val.1.val % 2 = 1 := by decide +kernel

def orderedBankEdge {k : ℕ} (u v : BankSite k) : BankSite k × BankSite k :=
  if u.2.1.val % 2 = 0 then (u,v) else (v,u)

def redLeft {k : ℕ} (z : Fin k × RedSlot) : BankSite k :=
  (z.1, z.2.val.1.succ, z.2.val.2)

def redRight {k : ℕ} (z : Fin k × RedSlot) : BankSite k :=
  (z.1, z.2.val.1.castSucc, z.2.val.2)

def redPerm {k : ℕ} (π : Perm (Fin k)) : Perm (Fin k × RedSlot) where
  toFun z := ((if usesRow z.2.val.1.succ z.2.val.2 then π else π.symm) z.1,z.2)
  invFun z := ((if usesRow z.2.val.1.succ z.2.val.2 then π.symm else π) z.1,z.2)
  left_inv := by rintro ⟨i,s⟩; cases h : usesRow s.val.1.succ s.val.2 <;> simp [h]
  right_inv := by rintro ⟨i,s⟩; cases h : usesRow s.val.1.succ s.val.2 <;> simp [h]

def redEdge {k : ℕ} (π : Perm (Fin k)) (z : Fin k × RedSlot) :
    BankSite k × BankSite k := (redLeft z, redRight (redPerm π z))

def blueEdge {k : ℕ} (x y : Bits k) (z : Fin k × BlueSlot) : BankSite k × BankSite k :=
  let (i,s) := z
  let (t,p) := s.val
  ((i,t.succ,localStep (x i) (y i) t p),(i,t.castSucc,p))

def blueTime (g : Fin 6) : Fin 17 := ![1,5,5,9,13,13] g

def blueLane (g : Fin 6) (q : Fin 2) : Lane :=
  ![![1,3], ![0,1], ![2,3], ![1,3], ![0,1], ![2,3]] g q

theorem blue_banks : ∀ (s : BlueSlot) (x y : Bool),
    ∃ g q r, blueTime g = s.val.1 ∧ blueLane g q = s.val.2 ∧
      blueLane g r = localStep x y s.val.1 s.val.2 := by decide +kernel

theorem blue_site_injective : Function.Injective
    (fun z : Fin 6 × Fin 2 => (blueTime z.1, blueLane z.1 z.2)) := by decide +kernel

theorem blue_red_separate : ∀ (g : Fin 6) (q : Fin 2) (s : RedSlot),
    blueTime g ≠ s.val.1 ∨ blueLane g q ≠ s.val.2 := by decide +kernel

def fixedBankEdge {k : ℕ} (i : Fin k) (t : Fin 17) (p : Lane) :
    BankSite k × BankSite k := orderedBankEdge (i,t.castSucc,p) (i,t.succ,p)

theorem bankNode_local_arc {k : ℕ} (π : Perm (Fin k)) (x y : Bits k)
    (p : Lane) (c : Fin k) (t : Fin 17) :
    let e := orderedBankEdge (bankNode π x y p c t.castSucc) (bankNode π x y p c t.succ)
    (∃ i q, blueArc t q = false ∧ redArc t q = false ∧ e = fixedBankEdge i t q) ∨
      (∃ z, e = redEdge π z) ∨ (∃ z, e = blueEdge x y z) := by
  dsimp only
  let i := virtualIndex π (rowLane p) c
  let q := localLane (x i) (y (π i)) t.castSucc (shift (prefixCount π x y (rowLane p) c.val) p)
  let q' := localStep (x i) (y (π i)) t q
  have he : orderedBankEdge (bankNode π x y p c t.castSucc) (bankNode π x y p c t.succ) =
      orderedBankEdge (physicalIndex π (usesRow t.castSucc q) i,t.castSucc,q)
        (physicalIndex π (usesRow t.succ q') i,t.succ,q') := by
    simp only [bankNode, i, q', q, localLane_step]
  rw [he]
  cases hb : blueArc t q
  · have hl : q' = q := fixed_localStep t q hb _ _
    rw [hl]
    cases hr : redArc t q
    · left
      have hs : usesRow t.castSucc q = usesRow t.succ q := by
        simpa [redArc] using hr
      refine ⟨physicalIndex π (usesRow t.castSucc q) i, q, hb, hr, ?_⟩
      rw [hs]
      rfl
    · right
      left
      let s : RedSlot := ⟨(t,q), hr⟩
      have hd := red_odd s
      have hs : usesRow t.castSucc q ≠ usesRow t.succ q := by simpa [redArc] using hr
      refine ⟨(physicalIndex π (usesRow t.succ q) i,s), ?_⟩
      cases h₀ : usesRow t.castSucc q <;> cases h₁ : usesRow t.succ q <;>
        simp [redEdge, redLeft, redRight, redPerm, s, orderedBankEdge, physicalIndex,
          show t.val % 2 = 1 from hd, h₀, h₁] at hs ⊢
  · right
    right
    let s : BlueSlot := ⟨(t,q), hb⟩
    have hd := blue_odd s
    have hq := blue_localStep t q hb (x i) (y (π i))
    change usesRow t.succ q' = usesRow t.castSucc q at hq
    rw [hq]
    refine ⟨(physicalIndex π (usesRow t.castSucc q) i,s),?_⟩
    have hlocal : localStep (x i) (y (π i)) t q =
          localStep (x (physicalIndex π (usesRow t.castSucc q) i))
            (y (physicalIndex π (usesRow t.castSucc q) i)) t q := by
      cases h : usesRow t.castSucc q
      · simpa [physicalIndex, h] using blue_col_step t q hb h (x i) (x (π i)) (y (π i))
      · simpa [physicalIndex, h] using blue_row_step t q hb h (x i) (y (π i)) (y i)
    simp [blueEdge, s, q', orderedBankEdge, show t.val % 2 = 1 from hd, hlocal]

end Bank

section SpanningLayout

abbrev ChainLength (k : ℕ) := 18*k-1
abbrev PathLength (D Q : ℕ) := 3*D+4+2*Q
abbrev Venue (D Q : ℕ) :=
  (Lane × Fin (D+1)) ⊕ (Fin (2*Q+1) ⊕ (Unit ⊕ Fin (2*D+3+2*Q+1)))

def capSeg {D Q : ℕ} (i : Fin (2*Q+1)) : Venue D Q := .inr (.inl i)
def capJoin {D Q : ℕ} : Venue D Q := .inr (.inr (.inl ()))
def tailSeg {D Q : ℕ} (i : Fin (2*D+3+2*Q+1)) : Venue D Q := .inr (.inr (.inr i))

def venuePosition {D Q : ℕ} (v : Venue D Q) : Fin 2 × ℕ :=
  match v with
  | .inl (p,r) => if p = 0 then (0,r.val) else if p = 1 then (0,2*D+2+2*Q-r.val)
      else if p = 2 then (1,r.val) else (0,2*D+4+2*Q+r.val)
  | .inr (.inl i) => (0,D+1+i.val)
  | .inr (.inr (.inl _)) => (0,2*D+3+2*Q)
  | .inr (.inr (.inr i)) => (1,D+1+i.val)

def venueWeave (D Q : ℕ) (z : Fin 2 × Fin (PathLength D Q+1)) : Venue D Q :=
  let t := z.2.val
  if z.1 = 0 then
    if h : t ≤ D then .inl (0,⟨t,by omega⟩)
    else if h : t ≤ D+1+2*Q then capSeg ⟨t-D-1, by omega⟩
    else if h : t ≤ 2*D+2+2*Q then .inl (1,⟨2*D+2+2*Q-t,by omega⟩)
    else if t = 2*D+3+2*Q then capJoin
    else .inl (3,⟨t-(2*D+4+2*Q),by have ht := z.2.isLt; dsimp [t, PathLength] at *; omega⟩)
  else if h : t ≤ D then .inl (2,⟨t,by omega⟩)
  else tailSeg ⟨t-D-1,by have ht := z.2.isLt; dsimp [t, PathLength] at *; omega⟩

theorem venuePosition_weave (D Q : ℕ) (z : Fin 2 × Fin (PathLength D Q+1)) :
    venuePosition (venueWeave D Q z) = (z.1,z.2.val) := by
  rcases z with ⟨p,t⟩
  fin_cases p <;> simp only [venueWeave] <;> split_ifs <;>
    simp_all [venuePosition, capSeg, capJoin, tailSeg, Fin.isValue] <;> omega

theorem venueWeave_injective (D Q : ℕ) : Function.Injective (venueWeave D Q) := by
  intro z w he
  have h := congrArg venuePosition he
  rw [venuePosition_weave, venuePosition_weave] at h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ (Fin.ext h₂)

theorem venueWeave_bijective (D Q : ℕ) : Function.Bijective (venueWeave D Q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨venueWeave_injective D Q, ?_⟩
  simp [Venue, Lane, PathLength]
  omega

theorem venuePosition_injective (D Q : ℕ) :
    Function.Injective (@venuePosition D Q) := by
  intro v w he
  obtain ⟨z,rfl⟩ := (venueWeave_bijective D Q).2 v
  obtain ⟨u,rfl⟩ := (venueWeave_bijective D Q).2 w
  rw [venuePosition_weave,venuePosition_weave] at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have h : z = u := Prod.ext h₁ (Fin.ext h₂)
  rw [h]

theorem venuePosition_bounded {D Q : ℕ} (v : Venue D Q) :
    (venuePosition v).2 ≤ PathLength D Q := by
  obtain ⟨z,rfl⟩ := (venueWeave_bijective D Q).2 v
  rw [venuePosition_weave]
  exact Nat.le_of_lt_succ z.2.isLt

theorem venueWeave_starts (D Q : ℕ) :
    venueWeave D Q (0,0) = .inl (0,0) ∧ venueWeave D Q (1,0) = .inl (2,0) := by
  simp [venueWeave]

theorem venueWeave_ends (D Q : ℕ) :
    venueWeave D Q (0,Fin.last (PathLength D Q)) = .inl (3,Fin.last D) ∧
      venueWeave D Q (1,Fin.last (PathLength D Q)) = tailSeg (Fin.last (2*D+3+2*Q)) := by
  constructor <;> apply venuePosition_injective <;> rw [venuePosition_weave] <;>
    norm_num [venuePosition, tailSeg, PathLength] <;> omega

set_option maxHeartbeats 1000000 in
theorem venueWeave_adjacent {D Q : ℕ} (R : Venue D Q → Venue D Q → Prop)
    (sym : ∀ {u v}, R u v → R v u)
    (track : ∀ (p : Lane) (i : Fin D), R (.inl (p,i.castSucc)) (.inl (p,i.succ)))
    (cap0 : R (.inl (0,Fin.last D)) (capSeg 0))
    (capMid : ∀ i : Fin (2*Q), R (capSeg i.castSucc) (capSeg i.succ))
    (cap1 : R (.inl (1,Fin.last D)) (capSeg (Fin.last (2*Q))))
    (capA : R (.inl (1,0)) capJoin)
    (capB : R (.inl (3,0)) capJoin)
    (tail0 : R (.inl (2,Fin.last D)) (tailSeg 0))
    (tail : ∀ i : Fin (2*D+3+2*Q), R (tailSeg i.castSucc) (tailSeg i.succ))
    (p : Fin 2) (i : Fin (PathLength D Q)) :
    R (venueWeave D Q (p,i.castSucc)) (venueWeave D Q (p,i.succ)) := by
  fin_cases p
  · by_cases h₁ : i.val < D
    · convert track 0 ⟨i.val,h₁⟩ using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, Fin.ext_iff])
    by_cases h₂ : i.val = D
    · convert cap0 using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, capSeg, Fin.ext_iff]; omega)
    by_cases h₃ : i.val < D+1+2*Q
    · convert capMid ⟨i.val-D-1,by omega⟩ using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, capSeg, Fin.ext_iff]; omega)
    by_cases h₄ : i.val = D+1+2*Q
    · convert sym cap1 using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, capSeg, Fin.ext_iff]; omega)
    by_cases h₅ : i.val < 2*D+2+2*Q
    · convert sym (track 1 ⟨2*D+1+2*Q-i.val,by omega⟩) using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, Fin.ext_iff]; omega)
    by_cases h₆ : i.val = 2*D+2+2*Q
    · convert capA using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, capJoin, Fin.ext_iff]; omega)
    by_cases h₇ : i.val = 2*D+3+2*Q
    · convert sym capB using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, capJoin, Fin.ext_iff]; omega)
    convert track 3 ⟨i.val-(2*D+4+2*Q),by have hi := i.isLt; dsimp [PathLength] at hi; omega⟩ using 1 <;>
      (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, Fin.ext_iff]; omega)
  · by_cases h₁ : i.val < D
    · convert track 2 ⟨i.val,h₁⟩ using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, Fin.ext_iff])
    by_cases h₂ : i.val = D
    · convert tail0 using 1 <;>
        (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, tailSeg, Fin.ext_iff]; omega)
    convert tail ⟨i.val-(D+1),by have hi := i.isLt; dsimp [PathLength] at hi; omega⟩ using 1 <;>
      (apply venuePosition_injective; rw [venuePosition_weave]; norm_num [venuePosition, tailSeg, Fin.ext_iff]; omega)

end SpanningLayout

section VenueBank

open Equiv

def depth {k : ℕ} (hk : 0 < k) : Fin k × Fin 18 ≃ Fin (ChainLength k + 1) :=
  finProdFinEquiv.trans (finCongr (by dsimp [ChainLength]; omega))

theorem depth_val {k : ℕ} (hk : 0 < k) (c : Fin k) (t : Fin 18) :
    (depth hk (c,t)).val = t.val + 18*c.val := rfl

def railSite {k Q : ℕ} (hk : 0 < k) (v : BankSite k) : Venue (ChainLength k) Q :=
  .inl (v.2.2, depth hk (v.1,v.2.1))

theorem railSite_injective {k Q : ℕ} (hk : 0 < k) :
    Function.Injective (@railSite k Q hk) := by
  rintro ⟨c,t,p⟩ ⟨d,u,q⟩ he
  have hp := Sum.inl.inj he
  have hl := congrArg Prod.fst hp
  have ht := (depth hk).injective (congrArg Prod.snd hp)
  have hc := congrArg Prod.fst ht
  have hu := congrArg Prod.snd ht
  exact Prod.ext hc (Prod.ext hu hl)

def totalCount {k : ℕ} (π : Perm (Fin k)) (x y : Bits k) : ℕ :=
  ∑ i : Fin k, (x i && y (π i)).toNat

def venueMove {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k) :
    Venue (ChainLength k) Q → Venue (ChainLength k) Q
  | .inl (p,r) =>
      let ct := (depth hk).symm r
      railSite hk (bankNode π x y (shift (totalCount π x y) p) ct.1 ct.2)
  | .inr v => .inr v

theorem venueMove_injective {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k) :
    Function.Injective (@venueMove k Q hk π x y) := by
  rintro (⟨p,r⟩ | u) (⟨q,s⟩ | v) he
  · have hb := railSite_injective hk he
    let ct := (depth hk).symm r
    let ds := (depth hk).symm s
    have h : (ct.1,ct.2,shift (totalCount π x y) p) =
        (ds.1,ds.2,shift (totalCount π x y) q) :=
      bankNode_injective π x y hb
    have hc := congrArg Prod.fst h
    have hz := congrArg (fun v : BankSite k => v.2.1) h
    have hct : ct = ds := Prod.ext hc hz
    have hr : r = s := (depth hk).symm.injective hct
    have hq := congrArg (fun v : BankSite k => shift (totalCount π x y) v.2.2) h
    have hp : p = q := by simpa only [shift_twice] using hq
    rw [hp,hr]
  · cases he
  · cases he
  · exact he

theorem venueMove_first {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k) (p : Lane) :
    @venueMove k Q hk π x y (.inl (p,0)) = .inl (shift (totalCount π x y) p,0) := by
  let c : Fin k := ⟨0,hk⟩
  have h0 : depth hk (c,0) = 0 := by
    apply Fin.ext
    rw [depth_val]
    rfl
  have hv : (depth hk).symm 0 = (c,0) := (Equiv.symm_apply_eq _).2 h0.symm
  have hc (r : Bool) : prefixCount π x y r c.val = 0 := by simp [prefixCount,c]
  simp [venueMove, hv, bankNode_first, hc, railSite, h0, shift]

theorem venueMove_last {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k) (p : Lane) :
    @venueMove k Q hk π x y (.inl (p, Fin.last (ChainLength k))) =
      .inl (p, Fin.last (ChainLength k)) := by
  let c : Fin k := ⟨k-1,by omega⟩
  have hz : depth hk (c, Fin.last 17) = Fin.last (ChainLength k) := by
    apply Fin.ext
    have hc : c.val = k-1 := rfl
    simp only [depth_val, Fin.val_last, ChainLength, hc]
    omega
  have hv : (depth hk).symm (Fin.last (ChainLength k)) = (c, Fin.last 17) :=
    (Equiv.symm_apply_eq _).2 hz.symm
  have hc : c.val+1 = k := by dsimp [c]; omega
  simp only [venueMove, hv, bankNode_last, hc, prefixCount_full, totalCount, shift_twice, railSite, hz]

theorem venuePosition_rail_parity {D Q : ℕ} (p : Lane) (i : Fin (D+1)) :
    (venuePosition (.inl (p,i) : Venue D Q)).2 % 2 = i.val % 2 := by
  have hi := i.isLt
  fin_cases p <;> norm_num [venuePosition] <;> omega

theorem venueMove_parity {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k)
    (v : Venue (ChainLength k) Q) :
    (venuePosition (venueMove hk π x y v)).2 % 2 = (venuePosition v).2 % 2 := by
  rcases v with ⟨p,r⟩ | u
  · let ct := (depth hk).symm r
    have hr : depth hk ct = r := (depth hk).apply_symm_apply r
    have hr' : r.val = ct.2.val + 18*ct.1.val := by rw [← hr]; exact depth_val hk _ _
    simp only [venueMove, railSite, bankNode, venuePosition_rail_parity, depth_val]
    change (_ + 18 * _ : ℕ) % 2 = r.val % 2
    rw [hr']
    dsimp [ct]
    omega
  · rfl

theorem railSite_parity {k Q : ℕ} (hk : 0 < k) (v : BankSite k) :
    (venuePosition (@railSite k Q hk v)).2 % 2 = v.2.1.val % 2 := by
  simp only [railSite, venuePosition_rail_parity, depth_val]
  omega

def venueNumber {D Q : ℕ} (odd : (PathLength D Q) % 2 = 1) (v : Venue D Q) :
    Fin (PathLength D Q+1) :=
  ⟨2*((venuePosition v).2/2)+(venuePosition v).1.val,
    by have hb := venuePosition_bounded v; have hp := (venuePosition v).1.isLt; omega⟩

theorem venueNumber_inj_shore {D Q : ℕ} (odd : (PathLength D Q) % 2 = 1)
    {u v : Venue D Q} (hpar : (venuePosition u).2 % 2 = (venuePosition v).2 % 2)
    (he : venueNumber odd u = venueNumber odd v) : u = v := by
  apply venuePosition_injective
  have hc := congrArg Fin.val he
  have h₁ := (venuePosition u).1.isLt
  have h₂ := (venuePosition v).1.isLt
  change 2*((venuePosition u).2/2)+(venuePosition u).1.val =
    2*((venuePosition v).2/2)+(venuePosition v).1.val at hc
  exact Prod.ext (Fin.ext (by omega)) (by omega)

def venueLabel {D Q : ℕ} (odd : (PathLength D Q) % 2 = 1)
    (L R : Perm (Fin (PathLength D Q+1))) (v : Venue D Q) :
    Fin (PathLength D Q+1) ⊕ Fin (PathLength D Q+1) :=
  if (venuePosition v).2 % 2 = 0 then .inl (L (venueNumber odd v)) else .inr (R (venueNumber odd v))

theorem venueLabel_injective {D Q : ℕ} (odd : (PathLength D Q) % 2 = 1)
    (L R : Perm (Fin (PathLength D Q+1))) :
    Function.Injective (venueLabel odd L R) := by
  intro u v he
  unfold venueLabel at he
  split at he <;> split at he
  · exact venueNumber_inj_shore odd (by omega) (L.injective (Sum.inl.inj he))
  · cases he
  · cases he
  · exact venueNumber_inj_shore odd (by omega) (R.injective (Sum.inr.inj he))

theorem extends_injections {A B : Type*} [Finite A] [Fintype B]
    (f g : B ↪ A) : ∃ p : Perm A, ∀ x, p (f x) = g x := by
  classical
  let e := f.toEquivRange.symm.trans g.toEquivRange
  refine ⟨e.extendSubtype, fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ (Set.mem_range_self x)]
  change (g.toEquivRange (f.toEquivRange.symm (f.toEquivRange x))).val = g x
  rw [Equiv.symm_apply_apply]
  rfl

end VenueBank

section VenueEdges

abbrev VenueEdge (D Q : ℕ) := Venue D Q × Venue D Q
abbrev FixedSlot := {s : LocalArc // blueArc s.1 s.2 = false ∧ redArc s.1 s.2 = false}

theorem fixedSlot_card : Fintype.card FixedSlot = 48 := by decide +kernel

theorem blueSlot_card : Fintype.card BlueSlot = 12 := by decide +kernel

def orderedVenueEdge {D Q : ℕ} (u v : Venue D Q) : VenueEdge D Q :=
  if (venuePosition u).2 % 2 = 0 then (u,v) else (v,u)

theorem orderedVenueEdge_symm {D Q : ℕ} {u v : Venue D Q}
    (h : (venuePosition u).2 % 2 ≠ (venuePosition v).2 % 2) :
    orderedVenueEdge u v = orderedVenueEdge v u := by
  unfold orderedVenueEdge
  split <;> split <;> first | rfl | omega

def liftBankEdge {k Q : ℕ} (hk : 0 < k) (e : BankSite k × BankSite k) :
    VenueEdge (ChainLength k) Q := Prod.map (railSite hk) (railSite hk) e

theorem orderedVenueEdge_rail {k Q : ℕ} (hk : 0 < k) (u v : BankSite k) :
    @orderedVenueEdge (ChainLength k) Q (railSite hk u) (railSite hk v) =
      liftBankEdge hk (orderedBankEdge u v) := by
  simp only [orderedVenueEdge, orderedBankEdge, railSite_parity, liftBankEdge]
  split <;> rfl

noncomputable def enumImage {A B : Type*} [Fintype A] (f : A → B) : Finset B := by
  classical
  exact univ.image f

theorem mem_enumImage {A B : Type*} [Fintype A] {f : A → B} {y : B} :
    y ∈ enumImage f ↔ ∃ x, f x = y := by
  classical
  simp [enumImage]

theorem card_enumImage_le {A B : Type*} [Fintype A] (f : A → B) :
    (enumImage f).card ≤ Fintype.card A := by
  classical
  simpa [enumImage] using card_image_le (s := (univ : Finset A)) (f := f)

def gapLink {k Q : ℕ} (hk : 0 < k) (z : Fin (k-1) × Lane) :
    VenueEdge (ChainLength k) Q :=
  let c : Fin k := ⟨z.1.val,by have h := z.1.isLt; omega⟩
  let d : Fin k := ⟨z.1.val+1,by have h := z.1.isLt; omega⟩
  (railSite hk (d,0,z.2), railSite hk (c,Fin.last 17,z.2))

def capBoundary {D Q : ℕ} (i : Fin 4) : VenueEdge D Q :=
  ![orderedVenueEdge (.inl (0,Fin.last D)) (capSeg 0),
    orderedVenueEdge (.inl (1,Fin.last D)) (capSeg (Fin.last (2*Q))),
    orderedVenueEdge (.inl (1,0)) capJoin,
    orderedVenueEdge (.inl (3,0)) capJoin] i

def padEdge {D Q : ℕ} : Fin 4 ⊕ (Fin (2*Q) ⊕ Fin (2*D+3+2*Q+1)) → VenueEdge D Q
  | .inl i => capBoundary i
  | .inr (.inl i) => orderedVenueEdge (capSeg i.castSucc) (capSeg i.succ)
  | .inr (.inr i) => Fin.cases (orderedVenueEdge (.inl (2,Fin.last D)) (tailSeg 0))
      (fun j => orderedVenueEdge (tailSeg j.castSucc) (tailSeg j.succ)) i

noncomputable def constantEdges {k Q : ℕ} (hk : 0 < k) : Finset (VenueEdge (ChainLength k) Q) := by
  classical
  exact enumImage (fun z : Fin k × FixedSlot =>
      liftBankEdge hk (fixedBankEdge z.1 z.2.val.1 z.2.val.2)) ∪
    enumImage (gapLink hk) ∪ enumImage padEdge

noncomputable def senderEdges {k Q : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    Finset (VenueEdge (ChainLength k) Q) :=
  enumImage (fun z => liftBankEdge hk (redEdge π z))

noncomputable def receiverEdges {k Q : ℕ} (hk : 0 < k) (x y : Bits k) :
    Finset (VenueEdge (ChainLength k) Q) :=
  enumImage (fun z => liftBankEdge hk (blueEdge x y z))

noncomputable def venueEdges {k Q : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (x y : Bits k) :
    Finset (VenueEdge (ChainLength k) Q) := by
  classical
  exact constantEdges hk ∪ senderEdges hk π ∪ receiverEdges hk x y

theorem venueEdges_card {k Q : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (x y : Bits k) :
    (@venueEdges k Q hk π x y).card ≤ 2*PathLength (ChainLength k) Q := by
  classical
  let F := enumImage (fun z : Fin k × FixedSlot =>
    @liftBankEdge k Q hk (fixedBankEdge z.1 z.2.val.1 z.2.val.2))
  let G := enumImage (@gapLink k Q hk)
  let P := enumImage (@padEdge (ChainLength k) Q)
  let R := @senderEdges k Q hk π
  let B := @receiverEdges k Q hk x y
  change (F ∪ G ∪ P ∪ R ∪ B).card ≤ _
  have hBound₁ := card_union_le F G
  have hBound₂ := card_union_le (F ∪ G) P
  have hBound₃ := card_union_le (F ∪ G ∪ P) R
  have hBound₄ := card_union_le (F ∪ G ∪ P ∪ R) B
  have hf := card_enumImage_le (fun z : Fin k × FixedSlot =>
    @liftBankEdge k Q hk (fixedBankEdge z.1 z.2.val.1 z.2.val.2))
  have hg := card_enumImage_le (@gapLink k Q hk)
  have hp := card_enumImage_le (@padEdge (ChainLength k) Q)
  have hr := card_enumImage_le (fun z => @liftBankEdge k Q hk (redEdge π z))
  have hb := card_enumImage_le (fun z => @liftBankEdge k Q hk (blueEdge x y z))
  change F.card ≤ _ at hf
  change G.card ≤ _ at hg
  change P.card ≤ _ at hp
  change R.card ≤ _ at hr
  change B.card ≤ _ at hb
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, fixedSlot_card, redSlot_card,
    blueSlot_card, ChainLength] at hf hg hp hr hb
  dsimp [PathLength, ChainLength]
  omega

theorem moved_track_edge {k Q : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (x y : Bits k)
    (p : Lane) (i : Fin (ChainLength k)) :
    orderedVenueEdge (@venueMove k Q hk π x y (.inl (p,i.castSucc)))
      (venueMove hk π x y (.inl (p,i.succ))) ∈ venueEdges hk π x y := by
  classical
  let v := (depth hk).symm i.castSucc
  let c := v.1
  let t := v.2
  let q := shift (totalCount π x y) p
  have hd : depth hk (c,t) = i.castSucc := (depth hk).apply_symm_apply i.castSucc
  have hi : i.val = t.val + 18*c.val := by
    have h := congrArg Fin.val hd
    simpa only [depth_val, Fin.val_castSucc] using h.symm
  change orderedVenueEdge (railSite hk (bankNode π x y q c t))
    (railSite hk (bankNode π x y q ((depth hk).symm i.succ).1 ((depth hk).symm i.succ).2)) ∈ _
  by_cases ht : t.val = 17
  · have hcd : c.val + 1 < k := by
      have hip := i.isLt
      dsimp [ChainLength] at hip
      omega
    let d : Fin k := ⟨c.val+1,hcd⟩
    have ht' : t = Fin.last 17 := Fin.ext ht
    have hnext : (depth hk).symm i.succ = (d,0) := by
      apply (Equiv.symm_apply_eq _).2
      apply Fin.ext
      simp only [depth_val, Fin.val_succ, d, Fin.val_zero]
      omega
    rw [hnext, ht', bankNode_last, bankNode_first, orderedVenueEdge_rail]
    let z : Fin (k-1) × Lane := (⟨c.val, by omega⟩,shift (prefixCount π x y (rowLane q) (c.val+1)) q)
    have he : @liftBankEdge k Q hk
        (orderedBankEdge (c, Fin.last 17, shift (prefixCount π x y (rowLane q) (c.val+1)) q)
          (d, 0, shift (prefixCount π x y (rowLane q) d.val) q)) = gapLink hk z := by
      simp [liftBankEdge, orderedBankEdge, gapLink, z, d]
    rw [he]
    apply mem_union_left
    apply mem_union_left
    apply mem_union_left
    apply mem_union_right
    exact mem_enumImage.mpr ⟨z,rfl⟩
  · let a : Fin 17 := ⟨t.val,by have hh := t.isLt; omega⟩
    have ht' : t = a.castSucc := Fin.ext rfl
    have hnext : (depth hk).symm i.succ = (c,a.succ) := by
      apply (Equiv.symm_apply_eq _).2
      apply Fin.ext
      change i.val+1 = t.val+1 + 18*c.val
      omega
    rw [hnext]
    nth_rewrite 1 [ht']
    rw [orderedVenueEdge_rail]
    rcases bankNode_local_arc π x y q c a with ⟨j,r,hb,hr,he⟩ | ⟨z,he⟩ | ⟨z,he⟩
    · rw [he]
      apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      apply mem_union_left
      exact mem_enumImage.mpr ⟨(j, ⟨(a,r),hb,hr⟩),rfl⟩
    · rw [he]
      apply mem_union_left
      apply mem_union_right
      exact mem_enumImage.mpr ⟨z,rfl⟩
    · rw [he]
      apply mem_union_right
      exact mem_enumImage.mpr ⟨z,rfl⟩

end VenueEdges

section SpanningGraph

open Equiv

theorem moved_path_edge {k Q : ℕ} (hk : 0 < k) (π : Perm (Fin k)) (x y : Bits k)
    (p : Fin 2) (i : Fin (PathLength (ChainLength k) Q)) :
    let f := venueMove hk π x y ∘ venueWeave (ChainLength k) Q
    orderedVenueEdge (f (p,i.castSucc)) (f (p,i.succ)) ∈ venueEdges hk π x y := by
  classical
  dsimp only [Function.comp_apply]
  let D := ChainLength k
  let move := @venueMove k Q hk π x y
  let G := @venueEdges k Q hk π x y
  let R := fun (u v : Venue D Q) =>
    orderedVenueEdge (move u) (move v) ∈ G ∧ orderedVenueEdge (move v) (move u) ∈ G
  have hd : D % 2 = 1 := by dsimp [D, ChainLength]; omega
  have adj (u v : Venue D Q)
      (hp : (venuePosition u).2 % 2 ≠ (venuePosition v).2 % 2)
      (hm : orderedVenueEdge (move u) (move v) ∈ G) : R u v := by
    have hpm : (venuePosition (move u)).2 % 2 ≠ (venuePosition (move v)).2 % 2 := by
      simpa only [move, venueMove_parity] using hp
    exact ⟨hm, (orderedVenueEdge_symm hpm) ▸ hm⟩
  have pad (z : Fin 4 ⊕ (Fin (2*Q) ⊕ Fin (2*D+3+2*Q+1))) :
      padEdge z ∈ G := by
    apply mem_union_left
    apply mem_union_left
    apply mem_union_right
    exact mem_enumImage.mpr ⟨z, rfl⟩
  have track (q : Lane) (d : Fin D) : R (.inl (q,d.castSucc)) (.inl (q,d.succ)) := by
    apply adj
    · simp only [venuePosition_rail_parity, Fin.val_castSucc, Fin.val_succ]
      omega
    · exact moved_track_edge hk π x y q d
  have cap0 : R (.inl (0,Fin.last D)) (capSeg 0) := by
    apply adj
    · rw [venuePosition_rail_parity]
      simp only [venuePosition, capSeg, Fin.val_last, Fin.val_zero]
      omega
    · change orderedVenueEdge (venueMove hk π x y (.inl (0,Fin.last D))) (capSeg 0) ∈ G
      rw [venueMove_last]
      exact pad (.inl 0)
  have capMid (d : Fin (2*Q)) : R (capSeg d.castSucc) (capSeg d.succ) := by
    apply adj
    · simp only [capSeg, venuePosition, Fin.val_castSucc, Fin.val_succ]
      omega
    · exact pad (.inr (.inl d))
  have cap1 : R (.inl (1,Fin.last D)) (capSeg (Fin.last (2*Q))) := by
    apply adj
    · rw [venuePosition_rail_parity]
      simp only [venuePosition, capSeg, Fin.val_last]
      omega
    · change orderedVenueEdge (venueMove hk π x y (.inl (1,Fin.last D))) (capSeg (Fin.last (2*Q))) ∈ G
      rw [venueMove_last]
      exact pad (.inl 1)
  have capA : R (.inl (1,0)) capJoin := by
    apply adj
    · simp [venuePosition, capJoin]
    · have h : shift (totalCount π x y) (1 : Lane) =
          if totalCount π x y % 2 = 0 then 1 else 3 := by simp [shift, j]
      change orderedVenueEdge (venueMove hk π x y (.inl (1,0))) capJoin ∈ G
      rw [venueMove_first, h]
      split
      · exact pad (.inl 2)
      · exact pad (.inl 3)
  have capB : R (.inl (3,0)) capJoin := by
    apply adj
    · simp [venuePosition, capJoin]
    · have h : shift (totalCount π x y) (3 : Lane) =
          if totalCount π x y % 2 = 0 then 3 else 1 := by simp [shift, j]
      change orderedVenueEdge (venueMove hk π x y (.inl (3,0))) capJoin ∈ G
      rw [venueMove_first, h]
      split
      · exact pad (.inl 3)
      · exact pad (.inl 2)
  have tail0 : R (.inl (2,Fin.last D)) (tailSeg 0) := by
    apply adj
    · rw [venuePosition_rail_parity]
      simp only [venuePosition, tailSeg, Fin.val_last, Fin.val_zero]
      omega
    · change orderedVenueEdge (venueMove hk π x y (.inl (2,Fin.last D))) (tailSeg 0) ∈ G
      rw [venueMove_last]
      exact pad (.inr (.inr 0))
  have tail (d : Fin (2*D+3+2*Q)) : R (tailSeg d.castSucc) (tailSeg d.succ) := by
    apply adj
    · simp only [tailSeg, venuePosition, Fin.val_castSucc, Fin.val_succ]
      omega
    · exact pad (.inr (.inr d.succ))
  exact (venueWeave_adjacent R (fun h => h.symm) track cap0 capMid cap1 capA capB tail0 tail p i).1

def labelEdge {D Q : ℕ} (odd : (PathLength D Q) % 2 = 1)
    (L R : Perm (Fin (PathLength D Q+1))) (e : VenueEdge D Q) :
    Fin (PathLength D Q+1) × Fin (PathLength D Q+1) :=
  (L (venueNumber odd e.1), R (venueNumber odd e.2))

def startPort {D Q : ℕ} (i : Fin 2) : Venue D Q :=
  if i = 0 then .inl (0,0) else .inl (2,0)

def endPort {D Q : ℕ} (i : Fin 2) : Venue D Q :=
  if i = 0 then tailSeg (Fin.last (2*D+3+2*Q)) else .inl (3,Fin.last D)

def PathFamily {len : ℕ} (s l t r : Fin (len+1)) :
    Finset (Fin (len+1) × Fin (len+1)) → Prop := fun D =>
  D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (Fin (len+1) ⊕ Fin (len+1)),
    f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
    ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
     (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
      (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
      (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1)

set_option maxHeartbeats 1500000 in
theorem path_graph_realization {k Q : ℕ} (hk : 0 < k)
    (odd : PathLength (ChainLength k) Q % 2 = 1)
    (L R : Perm (Fin (PathLength (ChainLength k) Q+1)))
    (π : Perm (Fin k)) (x y : Bits k) :
    let G := (venueEdges hk π x y).image (labelEdge odd L R)
    let s := L (venueNumber odd (startPort 0))
    let l := L (venueNumber odd (startPort 1))
    let t := R (venueNumber odd (endPort 0))
    let r := R (venueNumber odd (endPort 1))
    PathFamily s l t r G ∧ (Good G s t ↔ pairingTruth π x y = true) := by
  dsimp only
  let D := ChainLength k
  let len := PathLength D Q
  let move := @venueMove k Q hk π x y
  let f := move ∘ venueWeave D Q
  let lbl := venueLabel odd L R
  let lab := labelEdge odd L R
  let G := (@venueEdges k Q hk π x y).image lab
  have hpar (z : Fin 2 × Fin (len+1)) : (venuePosition (f z)).2 % 2 = z.2.val % 2 := by
    change (venuePosition (move (venueWeave D Q z))).2 % 2 = z.2.val % 2
    rw [venueMove_parity, venuePosition_weave]
  let P : Paths (Fin (len+1)) len :=
    { walk := lbl ∘ f
      unique := (venueLabel_injective odd L R).comp
        ((venueMove_injective hk π x y).comp (venueWeave_injective D Q))
      step := fun z => lab (orderedVenueEdge (f (z.1,z.2.castSucc)) (f (z.1,z.2.succ)))
      joins := by
        intro p i
        have h₀ := hpar (p,i.castSucc)
        have h₁ := hpar (p,i.succ)
        by_cases hi : i.val % 2 = 0
        · have hj : (i.val+1)%2 ≠ 0 := by omega
          simp [Along, lbl, lab, venueLabel, labelEdge, orderedVenueEdge, h₀, h₁, hi, hj]
        · have hj : (i.val+1)%2 = 0 := by omega
          simp [Along, lbl, lab, venueLabel, labelEdge, orderedVenueEdge, h₀, h₁, hi, hj] }
  have hP : P.edges = G := by
    apply eq_of_subset_of_card_le
    · intro e he
      have hex : ∃ z ∈ (univ : Finset (Fin 2 × Fin len)), P.step z = e := by
        letI : DecidableEq (Fin (len+1)) := Classical.decEq _
        exact mem_image.mp he
      obtain ⟨⟨p,i⟩,_,rfl⟩ := hex
      exact mem_image.mpr ⟨_, moved_path_edge hk π x y p i, rfl⟩
    · rw [P.card_edges]
      exact card_image_le.trans (venueEdges_card hk π x y)
  have hbij : Function.Bijective P.walk := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨P.unique, by simp [Nat.two_mul]⟩
  let F := Equiv.ofBijective P.walk hbij
  let s := L (venueNumber odd (startPort 0))
  let l := L (venueNumber odd (startPort 1))
  let t := R (venueNumber odd (endPort 0))
  let r := R (venueNumber odd (endPort 1))
  have hend₀ : P.walk (0,Fin.last len) = Sum.inr r := by
    have h := hpar (0,Fin.last len)
    have he : f (0,Fin.last len) = .inl (3,Fin.last D) := by
      change move (venueWeave D Q (0,Fin.last (PathLength D Q))) = _
      rw [(venueWeave_ends D Q).1]
      exact venueMove_last hk π x y 3
    have hn : (venuePosition (f (0,Fin.last len))).2 % 2 ≠ 0 := by
      rw [h]
      change len % 2 ≠ 0
      exact (show len % 2 = 1 from odd) ▸ (by decide : (1 : ℕ) ≠ 0)
    change lbl (f (0,Fin.last len)) = _
    unfold lbl venueLabel
    rw [ite_eq_right hn, he]
    rfl
  have hend₁ : P.walk (1,Fin.last len) = Sum.inr t := by
    have h := hpar (1,Fin.last len)
    have he : f (1,Fin.last len) = tailSeg (Fin.last (2*D+3+2*Q)) := by
      change move (venueWeave D Q (1,Fin.last (PathLength D Q))) = _
      rw [(venueWeave_ends D Q).2]
      rfl
    have hn : (venuePosition (f (1,Fin.last len))).2 % 2 ≠ 0 := by
      rw [h]
      change len % 2 ≠ 0
      exact (show len % 2 = 1 from odd) ▸ (by decide : (1 : ℕ) ≠ 0)
    change lbl (f (1,Fin.last len)) = _
    unfold lbl venueLabel
    rw [ite_eq_right hn, he]
    rfl
  have hstart (p q : Fin 2) (h : f (p,0) = startPort q) :
      P.walk (p,0) = Sum.inl (L (venueNumber odd (startPort q))) := by
    have hz : (venuePosition (f (p,0))).2 % 2 = 0 := hpar (p,0)
    change lbl (f (p,0)) = _
    unfold lbl venueLabel
    rw [ite_eq_left hz, h]
  have hcert (e : Perm (Fin 2)) (hs : P.walk (e 0,0) = Sum.inl s)
      (hl : P.walk (e 1,0) = Sum.inl l)
      (he : (P.walk (e 0,Fin.last len) = Sum.inr t ∧ P.walk (e 1,Fin.last len) = Sum.inr r) ∨
        (P.walk (e 0,Fin.last len) = Sum.inr r ∧ P.walk (e 1,Fin.last len) = Sum.inr t)) :
      PathFamily s l t r G := by
    refine ⟨hP ▸ P.card_edges, (Equiv.prodCongr e (Equiv.refl _)).trans F, hs, hl, he, ?_⟩
    intro p i
    exact ⟨P.step (e p,i), hP ▸ P.step_mem (e p) i, P.joins (e p) i⟩
  change PathFamily s l t r G ∧ (Good G s t ↔ pairingTruth π x y = true)
  by_cases he : totalCount π x y % 2 = 0
  · have hs := hstart 0 0 (by simp [f, move, (venueWeave_starts D Q).1, venueMove_first, shift, he, startPort])
    have hl := hstart 1 1 (by simp [f, move, (venueWeave_starts D Q).2, venueMove_first, shift, he, startPort])
    refine ⟨hcert (Equiv.refl _) hs hl (Or.inr ⟨hend₀,hend₁⟩), ?_⟩
    rw [← hP, P.good_endpoints s t 0 1 0 (Fin.last len) hs hend₁]
    change ((0 : Fin 2) ≠ 1 ↔ decide (totalCount π x y % 2 = 0) = true)
    simp [he]
  · have hs := hstart 1 0 (by simp [f, move, (venueWeave_starts D Q).2, venueMove_first, shift, he, startPort, j])
    have hl := hstart 0 1 (by simp [f, move, (venueWeave_starts D Q).1, venueMove_first, shift, he, startPort, j])
    refine ⟨hcert (Equiv.swap 0 1) (by simpa using hs) (by simpa using hl) (Or.inl ?_), ?_⟩
    · exact ⟨by simpa using hend₁, by simpa using hend₀⟩
    · rw [← hP, P.good_endpoints s t 1 1 0 (Fin.last len) hs hend₁]
      change ((1 : Fin 2) ≠ 1 ↔ decide (totalCount π x y % 2 = 0) = true)
      simp [he]

end SpanningGraph

section Anchors

open Equiv

abbrev BlueIndex (k : ℕ) := Fin k × Fin 6 × Fin 2
abbrev BankIndex (k : ℕ) := BlueIndex k ⊕ (Fin k × RedSlot)
abbrev Anchor (k : ℕ) := Fin 2 ⊕ BankIndex k

def anchorArc {k : ℕ} : BankIndex k → Fin k × LocalArc
  | .inl (i,g,q) => (i, blueTime g, blueLane g q)
  | .inr (i,s) => (i, s.val)

theorem anchorArc_injective (k : ℕ) : Function.Injective (@anchorArc k) := by
  rintro (⟨i,g,q⟩ | ⟨i,s⟩) (⟨j,h,r⟩ | ⟨j,t⟩) he
  · have hi := congrArg Prod.fst he
    have hp := congrArg Prod.snd he
    have hg : (g,q) = (h,r) := blue_site_injective hp
    exact congrArg Sum.inl (Prod.ext hi hg)
  · have ht := congrArg (fun a : Fin k × LocalArc => a.2.1) he
    have hp := congrArg (fun a : Fin k × LocalArc => a.2.2) he
    exact False.elim ((blue_red_separate g q t).elim (fun hn => hn ht) (fun hn => hn hp))
  · have ht := congrArg (fun a : Fin k × LocalArc => a.2.1) he
    have hp := congrArg (fun a : Fin k × LocalArc => a.2.2) he
    exact False.elim ((blue_red_separate h r s).elim (fun hn => hn ht.symm) (fun hn => hn hp.symm))
  · have hi := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    exact congrArg Sum.inr (Prod.ext hi (Subtype.ext hs))

theorem anchorArc_time {k : ℕ} (z : BankIndex k) :
    0 < (anchorArc z).2.1.val ∧ (anchorArc z).2.1.val < 16 ∧
      (anchorArc z).2.1.val % 2 = 1 := by
  rcases z with ⟨i,g,q⟩ | ⟨i,s⟩
  · exact (show ∀ g, 0 < (blueTime g).val ∧ (blueTime g).val < 16 ∧
        (blueTime g).val % 2 = 1 by decide) g
  · exact (show ∀ s : RedSlot, 0 < s.val.1.val ∧ s.val.1.val < 16 ∧
        s.val.1.val % 2 = 1 by decide +kernel) s

def anchorRail {k : ℕ} (left : Bool) (z : BankIndex k) : BankSite k :=
  let (i,t,p) := anchorArc z
  (i, if left then t.succ else t.castSucc, p)

theorem anchorRail_injective {k : ℕ} (left : Bool) :
    Function.Injective (@anchorRail k left) := by
  intro u v he
  apply anchorArc_injective k
  have hi := congrArg Prod.fst he
  have hp := congrArg (fun v : BankSite k => v.2.2) he
  have ht := congrArg (fun v : BankSite k => v.2.1.val) he
  have htime : (anchorArc u).2.1 = (anchorArc v).2.1 := by
    apply Fin.ext
    cases left <;> simp [anchorRail] at ht <;> omega
  exact Prod.ext hi (Prod.ext htime hp)

theorem anchorRail_time {k : ℕ} (left : Bool) (z : BankIndex k) :
    let d := (anchorRail left z).2.1.val
    0 < d ∧ d < 17 ∧ d % 2 = if left then 0 else 1 := by
  have h := anchorArc_time z
  rcases h with ⟨h₁,h₂,h₃⟩
  cases left
  · change 0 < (anchorArc z).2.1.val ∧ (anchorArc z).2.1.val < 17 ∧
      (anchorArc z).2.1.val % 2 = 1
    omega
  · change 0 < (anchorArc z).2.1.val+1 ∧ (anchorArc z).2.1.val+1 < 17 ∧
      ((anchorArc z).2.1.val+1) % 2 = 0
    omega

def anchorVenue {k Q : ℕ} (hk : 0 < k) (left : Bool) (z : Anchor k) :
    Venue (ChainLength k) Q :=
  match z with
  | .inl i => if left then startPort i else endPort i
  | .inr u => railSite hk (anchorRail left u)

theorem anchorVenue_parity {k Q : ℕ} (hk : 0 < k) (left : Bool) (z : Anchor k) :
    (venuePosition (@anchorVenue k Q hk left z)).2 % 2 = if left then 0 else 1 := by
  rcases z with i | z
  · have hh : (ChainLength k) % 2 = 1 := by dsimp [ChainLength]; omega
    cases left <;> fin_cases i <;> norm_num [anchorVenue, startPort, endPort, venuePosition, tailSeg] <;> omega
  · exact (railSite_parity hk _).trans (anchorRail_time left z).2.2

theorem anchorVenue_injective {k Q : ℕ} (hk : 0 < k) (left : Bool) :
    Function.Injective (@anchorVenue k Q hk left) := by
  have sep (i : Fin 2) (z : BankIndex k) :
      @anchorVenue k Q hk left (.inl i) ≠ anchorVenue hk left (.inr z) := by
    intro he
    have ht := anchorRail_time left z
    have hi := (anchorRail left z).1.isLt
    cases left <;> fin_cases i <;>
      simp [anchorVenue, startPort, endPort, tailSeg, railSite] at he
    all_goals
      have hh := congrArg Fin.val he.2
      simp only [depth_val, Fin.val_last, Fin.val_zero, ChainLength] at hh
      omega
  rintro (i | z) (j | w) he
  · cases left <;> fin_cases i <;> fin_cases j <;>
      simp_all [anchorVenue, startPort, endPort, tailSeg]
  · exact False.elim (sep i w he)
  · exact False.elim (sep j z he.symm)
  · exact congrArg Sum.inr (anchorRail_injective left (railSite_injective hk he))

def anchorNumber {k Q : ℕ} (hk : 0 < k) (odd : PathLength (ChainLength k) Q % 2 = 1)
    (left : Bool) : Anchor k ↪ Fin (PathLength (ChainLength k) Q+1) where
  toFun z := venueNumber odd (anchorVenue hk left z)
  inj' := by
    intro u v he
    exact anchorVenue_injective hk left (venueNumber_inj_shore odd
      ((anchorVenue_parity hk left u).trans (anchorVenue_parity hk left v).symm) he)

def anchorValue {k n : ℕ} (p : Fin 2 → Fin n) (b : BlueIndex k → Fin n)
    (r : Fin k × RedSlot → Fin n) : Anchor k → Fin n :=
  Sum.elim p (Sum.elim b r)

theorem anchorValue_injective {k n : ℕ} (p : Fin 2 → Fin n) (b : BlueIndex k → Fin n)
    (r : Fin k × RedSlot → Fin n) (hp : Function.Injective p) (hb : Function.Injective b)
    (hr : Function.Injective r) (hpb : ∀ i j, p i ≠ b j)
    (hpr : ∀ i j, p i ≠ r j) (hbr : ∀ i j, b i ≠ r j) :
    Function.Injective (anchorValue p b r) := by
  rintro (i | j | z) (i' | j' | z') he
  · exact congrArg Sum.inl (hp he)
  · exact False.elim (hpb i j' he)
  · exact False.elim (hpr i z' he)
  · exact False.elim (hpb i' j he.symm)
  · exact congrArg (fun j : BlueIndex k => Sum.inr (Sum.inl j)) (hb he)
  · exact False.elim (hbr j z' he)
  · exact False.elim (hpr i' z he.symm)
  · exact False.elim (hbr j' z he.symm)
  · exact congrArg (fun z : Fin k × RedSlot => Sum.inr (Sum.inr z)) (hr he)

end Anchors

section InjectiveInputs

open Equiv

theorem labelled_blue_injective {k Q : ℕ} (hk : 0 < k) (odd : PathLength (ChainLength k) Q % 2 = 1)
    (L R : Perm (Fin (PathLength (ChainLength k) Q+1))) :
    Function.Injective (fun xy : Bits k × Bits k =>
      (@receiverEdges k Q hk xy.1 xy.2).image (labelEdge odd L R)) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  let lab := labelEdge odd L R
  have cmp (z : Fin k × BlueSlot) :
      localStep (x z.1) (y z.1) z.2.val.1 z.2.val.2 =
        localStep (x' z.1) (y' z.1) z.2.val.1 z.2.val.2 := by
    let e := @liftBankEdge k Q hk (blueEdge x y z)
    have hm : lab e ∈ (@receiverEdges k Q hk x y).image lab :=
      mem_image.mpr ⟨e, mem_enumImage.mpr ⟨z,rfl⟩,rfl⟩
    change (@receiverEdges k Q hk x y).image lab =
      (@receiverEdges k Q hk x' y').image lab at he
    rw [he] at hm
    obtain ⟨e',he',heq⟩ := mem_image.mp hm
    obtain ⟨z',rfl⟩ := mem_enumImage.mp he'
    have hp (u v : Bits k) (a : Fin k × BlueSlot) :
        let w := @liftBankEdge k Q hk (blueEdge u v a)
        (venuePosition w.1).2 % 2 = 0 ∧ (venuePosition w.2).2 % 2 = 1 := by
      change (venuePosition (railSite hk (a.1,a.2.val.1.succ,_)
          : Venue (ChainLength k) Q)).2 % 2 = 0 ∧
        (venuePosition (railSite hk (a.1,a.2.val.1.castSucc,a.2.val.2)
          : Venue (ChainLength k) Q)).2 % 2 = 1
      simp only [railSite_parity, Fin.val_succ, Fin.val_castSucc]
      have h := blue_odd a.2
      omega
    have hl := congrArg Prod.fst heq
    have hr := congrArg Prod.snd heq
    have hl' := railSite_injective hk (venueNumber_inj_shore odd
      ((hp x' y' z').1.trans (hp x y z).1.symm) (L.injective hl))
    have hr' := railSite_injective hk (venueNumber_inj_shore odd
      ((hp x' y' z').2.trans (hp x y z).2.symm) (R.injective hr))
    change (z'.1,z'.2.val.1.castSucc,z'.2.val.2) =
      (z.1,z.2.val.1.castSucc,z.2.val.2) at hr'
    have hidx := congrArg Prod.fst hr'
    have htime := congrArg (fun u : BankSite k => u.2.1.val) hr'
    have hlane := congrArg (fun u : BankSite k => u.2.2) hr'
    have hz : z' = z := Prod.ext hidx (Subtype.ext (Prod.ext (Fin.ext htime) hlane))
    subst z'
    exact (congrArg (fun u : BankSite k => u.2.2) hl').symm
  have rb : ∀ x y x' y', localStep x y 1 1 = localStep x' y' 1 1 → x = x' := by decide
  have cb : ∀ x y x' y', localStep x y 5 0 = localStep x' y' 5 0 → y = y' := by decide
  exact Prod.ext
    (funext fun i => rb _ _ _ _ (cmp (i,⟨(1,1),by decide⟩)))
    (funext fun i => cb _ _ _ _ (cmp (i,⟨(5,0),by decide⟩)))

theorem constant_receiver_disjoint {k Q : ℕ} (hk : 0 < k)
    (odd : PathLength (ChainLength k) Q % 2 = 1)
    (L R : Perm (Fin (PathLength (ChainLength k) Q+1))) (x y : Bits k) :
    Disjoint ((@constantEdges k Q hk).image (labelEdge odd L R))
      ((@receiverEdges k Q hk x y).image (labelEdge odd L R)) := by
  let lab := labelEdge odd L R
  let F := (@constantEdges k Q hk).image lab
  let X := (@senderEdges k Q hk 1).image lab
  let Y := (@receiverEdges k Q hk x y).image lab
  let D := ChainLength k
  have hg := (path_graph_realization hk odd L R 1 x y).1.1
  change ((@venueEdges k Q hk 1 x y).image lab).card = _ at hg
  unfold venueEdges at hg
  simp only [image_union] at hg
  change (F ∪ X ∪ Y).card = 2 * PathLength D Q at hg
  have hf : F.card ≤ 48*k + (k-1)*4 + (4 + (2*Q + (2*D+3+2*Q+1))) := by
    apply card_image_le.trans
    unfold constantEdges
    have a := card_enumImage_le (fun z : Fin k × FixedSlot =>
      @liftBankEdge k Q hk (fixedBankEdge z.1 z.2.val.1 z.2.val.2))
    have b := card_enumImage_le (@gapLink k Q hk)
    have c := card_enumImage_le (@padEdge D Q)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, fixedSlot_card] at a b c
    refine (card_union_le _ _).trans ?_
    exact Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (by omega) b)) c
  have hx : X.card ≤ 8*k := by
    apply card_image_le.trans
    simpa only [senderEdges, Fintype.card_prod, Fintype.card_fin, redSlot_card, Nat.mul_comm] using
      card_enumImage_le (fun z => @liftBankEdge k Q hk (redEdge 1 z))
  have hy : Y.card ≤ 12*k := by
    apply card_image_le.trans
    simpa only [receiverEdges, Fintype.card_prod, Fintype.card_fin, blueSlot_card, Nat.mul_comm] using
      card_enumImage_le (fun z => @liftBankEdge k Q hk (blueEdge x y z))
  have ht := card_union_le F X
  have hi := card_union_add_card_inter (F ∪ X) Y
  have hz : ((F ∪ X) ∩ Y).card = 0 := by
    dsimp [PathLength, D, ChainLength] at hg hf
    omega
  exact (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz)).mono_left (subset_union_left)

theorem pairing_truth_separates {k : ℕ} {π σ : Perm (Fin k)}
    (he : ∀ x y, pairingTruth π x y = pairingTruth σ x y) : π = σ := by
  ext i
  let x : Bits k := fun j => decide (j=i)
  let y : Bits k := fun j => decide (j=π i)
  have h (ρ : Perm (Fin k)) : pairingTruth ρ x y = true ↔ ρ i ≠ π i := by
    have hterm (j : Fin k) : (x j && y (ρ j)).toNat =
        if j = i then (y (ρ i)).toNat else 0 := by
      by_cases h : j = i <;> simp [x, h]
    unfold pairingTruth
    simp_rw [hterm]
    rw [sum_ite_eq' univ i]
    simp [y]
    by_cases h : ρ i = π i <;> simp [h]
  have hp : pairingTruth π x y ≠ true := fun hπ => (h π).mp hπ rfl
  by_contra hn
  exact hp ((he x y).symm ▸ (h σ).mpr (fun hn' => hn (congrArg Fin.val hn'.symm)))

end InjectiveInputs

section CutMatrix

open Equiv

theorem assign_anchors {k Q : ℕ} (hk : 0 < k)
    (odd : PathLength (ChainLength k) Q % 2 = 1) (left : Bool)
    {n : ℕ} (hn : n = PathLength (ChainLength k) Q+1)
    (p q : Fin n) (hpq : p ≠ q)
    (b : BlueIndex k → Fin n) (r : Fin k × RedSlot → Fin n)
    (hbi : Function.Injective b) (hri : Function.Injective r)
    (hb : ∀ z, b z ∉ ({p,q} : Finset (Fin n)))
    (hr : ∀ z, r z ∉ ({p,q} : Finset (Fin n)) ∪ enumImage b) :
    ∃ L : Perm (Fin n), ∀ z,
      L (finCongr hn.symm (venueNumber odd (anchorVenue hk left z))) =
        anchorValue ![p,q] b r z := by
  subst n
  have hp : Function.Injective (![p,q] : Fin 2 → Fin _) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hpq, hpq.symm]
  have hpin (i : Fin 2) : (![p,q] : Fin 2 → Fin _) i ∈ ({p,q} : Finset (Fin _)) := by
    fin_cases i <;> simp
  have hpb (i : Fin 2) (z : BlueIndex k) : (![p,q] : Fin 2 → Fin _) i ≠ b z :=
    fun he => hb z (he ▸ hpin i)
  have hpr (i : Fin 2) (z : Fin k × RedSlot) : (![p,q] : Fin 2 → Fin _) i ≠ r z :=
    fun he => hr z (he ▸ mem_union_left _ (hpin i))
  have hbr (i : BlueIndex k) (z : Fin k × RedSlot) : b i ≠ r z :=
    fun he => hr z (he ▸ mem_union_right _ (mem_enumImage.mpr ⟨i,rfl⟩))
  let f := anchorNumber hk odd left
  let g : Anchor k ↪ Fin _ := ⟨anchorValue ![p,q] b r,
    anchorValue_injective _ _ _ hp hbi hri hpb hpr hbr⟩
  obtain ⟨L,hL⟩ := extends_injections f g
  exact ⟨L, hL⟩

set_option maxHeartbeats 2000000 in
theorem exists_cut_matrix {k len Q : ℕ} (hk : 0 < k) (hlen : len = PathLength (ChainLength k) Q)
    (odd : len % 2 = 1) (hbig : 1024*k ≤ len+1)
    (s l t r : Fin (len+1)) (hsl : s ≠ l) (htr : t ≠ r)
    (A : Finset (Fin (len+1) × Fin (len+1)))
    (ha : (len+1)*(len+1) ≤ 3*A.card) (hb : (len+1)*(len+1) ≤ 3*Aᶜ.card) :
    ∃ (P : Finset (Perm (Fin k))) (X : Perm (Fin k) → Finset (Fin (len+1) × Fin (len+1)))
      (Y : (Bits k × Bits k) → Finset (Fin (len+1) × Fin (len+1))),
      P.Nonempty ∧ k.factorial ≤ 4^(8*k)*P.card ∧ Function.Injective X ∧ Function.Injective Y ∧
      (∀ π ∈ P, X π ⊆ A) ∧ (∀ xy, Y xy ⊆ Aᶜ) ∧
      ∀ π xy, PathFamily s l t r (X π ∪ Y xy) ∧
        (Good (X π ∪ Y xy) s t ↔ pairingTruth π xy.1 xy.2 = true) := by
  subst len
  let D := ChainLength k
  let n := PathLength D Q+1
  change 1024*k ≤ n at hbig
  let PL : Finset (Fin n) := {s,l}
  let PR : Finset (Fin n) := {t,r}
  have hPL : PL.card ≤ 2 := by simp [PL, hsl]
  have hPR : PR.card ≤ 2 := by simp [PR, htr]
  obtain ⟨bl,br,bli,bri,bln,brn,hblue⟩ :=
    pack_dense_rectangles (n := n) (by omega) (k*6) (fun _ => Aᶜ) (fun _ => hb) PL PR (by omega)
  let bi : Fin k × Fin 6 ≃ Fin (k*6) := finProdFinEquiv
  let blueL : BlueIndex k → Fin n := fun z => bl (bi (z.1,z.2.1)) z.2.2
  let blueR : BlueIndex k → Fin n := fun z => br (bi (z.1,z.2.1)) z.2.2
  have binj (b : Fin (k*6) → Fin 2 → Fin n)
      (h : ∀ i a j b', b i a = b j b' → i = j ∧ a = b') :
      Function.Injective (fun z : BlueIndex k => b (bi (z.1,z.2.1)) z.2.2) := by
    rintro ⟨i,g,q⟩ ⟨j,g',q'⟩ he
    obtain ⟨h₀,h₁⟩ := h _ _ _ _ he
    have h₂ := bi.injective h₀
    have h₃ := congrArg Prod.fst h₂
    have h₄ := congrArg Prod.snd h₂
    exact Prod.ext h₃ (Prod.ext h₄ h₁)
  let banL := PL ∪ enumImage blueL
  let banR := PR ∪ enumImage blueR
  have hcL : banL.card ≤ 12*k+2 := by
    have h := card_enumImage_le blueL
    have h' := card_union_le PL (enumImage blueL)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    change banL.card ≤ PL.card + (enumImage blueL).card at h'
    omega
  have hcR : banR.card ≤ 12*k+2 := by
    have h := card_enumImage_le blueR
    have h' := card_union_le PR (enumImage blueR)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    change banR.card ≤ PR.card + (enumImage blueR).card at h'
    omega
  let e : Fin k × RedSlot ≃ Fin (8*k) := (Fintype.equivFin _).trans
    (finCongr (by simp [redSlot_card, Nat.mul_comm]))
  let ρ : Perm (Fin k) → Perm (Fin (8*k)) := fun π => e.symm.trans ((redPerm π).trans e)
  have hn : n = 2*(n/2) := by
    have hh : (n-1) % 2 = 1 := by simpa [n] using odd
    have hn' : 0 < n := by dsimp [n]; omega
    omega
  have hnn : n*n = 4*(n/2)^2 := by
    calc
      _ = (2*(n/2))*(2*(n/2)) := congrArg₂ (· * ·) hn hn
      _ = _ := by ring
  have hhalf : 0 < n/2 := by omega
  have hports : 12*(banL.card+banR.card+2*(8*k)) ≤ n := by omega
  obtain ⟨bank,hbank⟩ := exists_dense_wirings (n := n) ρ A banL banR ha
    hports (pow_pos hhalf _) hnn
  let P := liveWirings ρ A banL banR bank
  have hPcount : k.factorial ≤ 4^(8*k)*P.card := by simpa [P,Fintype.card_perm] using hbank
  have hP : P.Nonempty := by
    apply card_pos.mp
    have hp := Nat.factorial_pos k
    by_contra! hz
    have hc : P.card = 0 := by omega
    simp [hc] at hPcount
    omega
  let redL : Fin k × RedSlot → Fin n := fun z => (bank (e z)).1
  let redR : Fin k × RedSlot → Fin n := fun z => (bank (e z)).2
  have valid (π : Perm (Fin k)) (hπ : π ∈ P) :
      (∀ z, (redL z, redR (redPerm π z)) ∈ freshEdges A banL banR) ∧
      Function.Injective redL ∧ Function.Injective redR := by
    have ht := mem_matchingLayouts.mp (mem_filter.mp hπ).2
    refine ⟨fun z => ?_, ?_, ?_⟩
    · have hh := ht.1 (e z)
      simpa [ρ, redL, redR] using hh
    · intro u v he
      exact e.injective (ht.2.1 he)
    · intro u v he
      have h' : e ((redPerm π).symm u) = e ((redPerm π).symm v) := by
        apply ht.2.2
        simpa [ρ, redR] using he
      exact (redPerm π).symm.injective (e.injective h')
  obtain ⟨π₀,hπ₀⟩ := hP
  obtain ⟨hv,hli,hri⟩ := valid π₀ hπ₀
  have redLn (z : Fin k × RedSlot) : redL z ∉ banL := by
    exact (mem_filter.mp (hv z)).2.1
  have redRn (z : Fin k × RedSlot) : redR z ∉ banR := by
    have hh := (mem_filter.mp (hv ((redPerm π₀).symm z))).2.2
    simpa using hh
  obtain ⟨L,hL⟩ := assign_anchors hk odd true (n := n) rfl s l hsl blueL redL
    (binj _ bli) hli (fun z => bln _ _) redLn
  obtain ⟨R,hR⟩ := assign_anchors hk odd false (n := n) rfl t r htr blueR redR
    (binj _ bri) hri (fun z => brn _ _) redRn
  let lab := labelEdge odd L R
  let F := (@constantEdges k Q hk).image lab
  let RS := fun π => (@senderEdges k Q hk π).image lab
  let BT := fun xy : Bits k × Bits k => (@receiverEdges k Q hk xy.1 xy.2).image lab
  let X := fun π => (F ∩ A) ∪ RS π
  let Y := fun xy => (F \ A) ∪ BT xy
  have hgraph (π : Perm (Fin k)) (xy : Bits k × Bits k) :
      X π ∪ Y xy = (@venueEdges k Q hk π xy.1 xy.2).image lab := by
    unfold venueEdges
    simp only [image_union]
    ext u
    change u ∈ (F ∩ A) ∪ RS π ∪ ((F \ A) ∪ BT xy) ↔ u ∈ F ∪ RS π ∪ BT xy
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have hprop (π : Perm (Fin k)) (xy : Bits k × Bits k) :
      PathFamily s l t r (X π ∪ Y xy) ∧
        (Good (X π ∪ Y xy) s t ↔ pairingTruth π xy.1 xy.2 = true) := by
    rw [hgraph]
    have hs : L (venueNumber odd (startPort 0)) = s := hL (.inl 0)
    have hl : L (venueNumber odd (startPort 1)) = l := hL (.inl 1)
    have ht : R (venueNumber odd (endPort 0)) = t := hR (.inl 0)
    have hr : R (venueNumber odd (endPort 1)) = r := hR (.inl 1)
    simpa only [hs,hl,ht,hr] using path_graph_realization hk odd L R π xy.1 xy.2
  have hXi : Function.Injective X := by
    intro π σ he
    apply pairing_truth_separates
    intro x y
    apply Bool.eq_iff_iff.mpr
    rw [← (hprop π (x,y)).2, ← (hprop σ (x,y)).2, he]
  have hYi : Function.Injective Y := by
    intro xy zw he
    apply labelled_blue_injective hk odd L R
    change BT xy = BT zw
    have hdis (u : Bits k × Bits k) : Disjoint (F \ A) (BT u) :=
      (constant_receiver_disjoint hk odd L R u.1 u.2).mono_left sdiff_subset
    have hcut (u : Bits k × Bits k) : Y u \ (F \ A) = BT u := by
      ext e
      have hm (h : e ∈ BT u) : e ∉ F \ A := fun hh => disjoint_left.mp (hdis u) hh h
      simp only [mem_sdiff] at hm
      simp only [Y, mem_sdiff, mem_union]
      tauto
    rw [← hcut xy, he, hcut]
  refine ⟨P,X,Y,⟨π₀,hπ₀⟩,hPcount,hXi,hYi,?_,?_,hprop⟩
  · intro π hπ u hu
    rcases mem_union.mp hu with hu | hu
    · exact (mem_inter.mp hu).2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨z,rfl⟩ := mem_enumImage.mp hv
      have h₁ : L (venueNumber odd (railSite hk (redLeft z))) = redL z := hL (.inr (.inr z))
      have h₂ : R (venueNumber odd (railSite hk (redRight (redPerm π z)))) =
          redR (redPerm π z) := hR (.inr (.inr (redPerm π z)))
      change (L (venueNumber odd (railSite hk (redLeft z))),
        R (venueNumber odd (railSite hk (redRight (redPerm π z))))) ∈ A
      rw [h₁,h₂]
      exact (mem_filter.mp ((valid π hπ).1 z)).1
  · intro xy u hu
    rcases mem_union.mp hu with hu | hu
    · exact mem_compl.mpr (mem_sdiff.mp hu).2
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨⟨i,z⟩,rfl⟩ := mem_enumImage.mp hv
      obtain ⟨g,q,q',hg,hq,hq'⟩ := blue_banks z (xy.1 i) (xy.2 i)
      have h₁ := hL (.inr (.inl (i,g,q')))
      have h₂ := hR (.inr (.inl (i,g,q)))
      change L (venueNumber odd (railSite hk (i,(blueTime g).succ,blueLane g q'))) =
        blueL (i,g,q') at h₁
      change R (venueNumber odd (railSite hk (i,(blueTime g).castSucc,blueLane g q))) =
        blueR (i,g,q) at h₂
      rw [hg,hq'] at h₁
      rw [hg,hq] at h₂
      change (L (venueNumber odd (railSite hk (i,z.val.1.succ,localStep (xy.1 i) (xy.2 i) z.val.1 z.val.2))),
        R (venueNumber odd (railSite hk (i,z.val.1.castSucc,z.val.2)))) ∈ Aᶜ
      rw [h₁,h₂]
      exact hblue (bi (i,g)) q' q

end CutMatrix

section ProtocolTransfer

open Equiv

theorem mem_classical_filter {α : Type*} (p : α → Prop) (s : Finset α) (x : α) :
    x ∈ @Finset.filter α p (fun a => Classical.propDecidable (p a)) s ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (fun a => Classical.propDecidable (p a)) s x

set_option maxHeartbeats 2000000 in
theorem matrix_protocols {α : Type*} {k : ℕ}
    (P : Finset (Perm (Fin k))) (X : Perm (Fin k) → α) (Y : (Bits k × Bits k) → α)
    (PropertiesX PropertiesY : α → Prop) (F G : α → α → Prop)
    (hp : P.Nonempty) (hP : k.factorial ≤ 4^(8*k)*P.card)
    (hX : Function.Injective X) (hY : Function.Injective Y)
    (hleft : ∀ π ∈ P, PropertiesX (X π)) (hright : ∀ xy, PropertiesY (Y xy))
    (hmatrix : ∀ π xy, F (X π) (Y xy) ∧ (G (X π) (Y xy) ↔ pairingTruth π xy.1 xy.2 = true)) :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    ∃ S T : Finset α, S.Nonempty ∧ T.Nonempty ∧
      k.factorial ≤ 4^(8*k)*S.card ∧ T.card = 4^k ∧
      (∀ x ∈ S, PropertiesX x) ∧ (∀ y ∈ T, PropertiesY y) ∧
      (∀ x ∈ S, ∀ y ∈ T, F x y) ∧
      let pairs := S ×ˢ T
      (∀ c h seeds : ℕ, 0 < c → 0 < h → 0 < seeds →
        ∀ (send : Fin seeds → α → Fin c → Fin h)
          (back : Fin seeds → α → Fin h → Fin c)
          (out : Fin seeds → α → Fin h → Bool)
          (wire : Fin seeds → α → α → Fin c),
          (∀ u, ∀ x ∈ S, ∀ y ∈ T, ∀ v : Fin c,
            (back u y (send u x v) = v ↔ v = wire u x y)) →
          let hits := ∑ u : Fin seeds, (pairs.filter (fun xy =>
            out u xy.2 (send u xy.1 (wire u xy.1 xy.2)) = true ↔ G xy.1 xy.2)).card
          let p : ℝ := (hits : ℝ) / ((seeds*pairs.card : ℕ) : ℝ)
          ∀ d : ℕ, 1 ≤ d →
            let B := (univ.filter (fun π : Perm (Fin k) =>
              let τ := (1 : Perm (Fin k))⁻¹ * π
              τ.support.card - τ.cycleType.card < d)).card
            (2*p-1)^2 ≤ (c : ℝ)/(2:ℝ)^d + (c : ℝ)*h*B/S.card) ∧
      ∀ b : ℕ, b ≤ k →
        let h := (k.factorial / b.factorial) * (b.choose (b/2))
        ∃ (sel : α → Fin (2^b)) (send : α → Fin (2^b) → Fin h) (out : α → Fin h → Bool),
          ∀ x ∈ S, ∀ y ∈ T, (out y (send x (sel y)) = true ↔ G x y) := by
  classical
  dsimp only
  let S := P.image X
  let T := (univ : Finset (Bits k × Bits k)).image Y
  let readX := Function.invFun X
  let readY := Function.invFun Y
  have hrX : Function.LeftInverse readX X := Function.leftInverse_invFun hX
  have hrY : Function.LeftInverse readY Y := Function.leftInverse_invFun hY
  have hSX {x : α} (hx : x ∈ S) : X (readX x) = x := by
    obtain ⟨π,_,rfl⟩ := mem_image.mp hx
    rw [hrX]
  have hSY {y : α} (hy : y ∈ T) : Y (readY y) = y := by
    obtain ⟨xy,_,rfl⟩ := mem_image.mp hy
    rw [hrY]
  let truth := fun x y => pairingTruth (readX x) (readY y).1 (readY y).2
  have htruth {x y : α} (hx : x ∈ S) (hy : y ∈ T) : G x y ↔ truth x y = true := by
    have hh := (hmatrix (readX x) (readY y)).2
    rw [hSX hx,hSY hy] at hh
    exact hh
  have hs : S.Nonempty := hp.image X
  have ht : T.Nonempty := univ_nonempty.image Y
  have hsCard : S.card = P.card := card_image_of_injective _ hX
  have htCard : T.card = 4^k := by
    change ((univ : Finset (Bits k × Bits k)).image Y).card = _
    rw [card_image_of_injective _ hY]
    simp only [Bits, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← mul_pow]
    rfl
  refine ⟨S,T,hs,ht,hsCard.symm ▸ hP,htCard,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨π,hπ,rfl⟩ := mem_image.mp hx
    exact hleft π hπ
  · intro y hy
    obtain ⟨xy,_,rfl⟩ := mem_image.mp hy
    exact hright xy
  · intro x hx y hy
    obtain ⟨π,_,rfl⟩ := mem_image.mp hx
    obtain ⟨xy,_,rfl⟩ := mem_image.mp hy
    exact (hmatrix π xy).1
  · intro c h seeds _ _ hseed send back out wire hwire d _
    let near := fun x z => permutationDistance (readX x) (readX z) < d
    let evalDist (dec : DecidableEq (Fin k)) (π : Perm (Fin k)) : ℕ := by
      letI := dec
      exact let τ := (1 : Perm (Fin k))⁻¹ * π
            τ.support.card - τ.cycleType.card
    let distOne := evalDist (fun a b => Classical.propDecidable (a = b))
    have hdec : (fun a b : Fin k => Classical.propDecidable (a = b)) =
        instDecidableEqFin k := Subsingleton.elim _ _
    have hd1 (π : Perm (Fin k)) : distOne π = permutationDistance π 1 :=
      congrArg (fun dec => evalDist dec π) hdec
    let ball : Finset (Perm (Fin k)) := by
      letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
      exact univ.filter (fun π : Perm (Fin k) =>
        let τ := (1 : Perm (Fin k))⁻¹ * π
        τ.support.card - τ.cycleType.card < d)
    let B := ball.card
    have ball_mem (π : Perm (Fin k)) : π ∈ ball ↔ distOne π < d := by
      letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
      change π ∈ univ.filter (fun q => distOne q < d) ↔ distOne π < d
      exact mem_filter.trans (and_iff_right (mem_univ _))
    let γ := 1/(2:ℝ)^d
    have hγ : 0 ≤ γ := by dsimp [γ]; positivity
    have hb (x : α) (_ : x ∈ S) : (S.filter (near x)).card ≤ B := by
      apply card_le_card_of_injOn (fun z => (readX z)⁻¹ * readX x)
      · intro z hz
        have hh := (mem_filter.mp hz).2
        apply (ball_mem _).2
        rw [hd1]
        simpa [near, permutationDistance] using hh
      · intro u hu v hv he
        have hh : readX u = readX v := inv_injective (mul_right_cancel he)
        simpa only [hSX (mem_filter.mp hu).1, hSX (mem_filter.mp hv).1] using congrArg X hh
    have hgram (x : α) (_ : x ∈ S) (z : α) (_ : z ∈ S) :
        (∑ y ∈ T, boolSign (truth x y) * boolSign (truth z y)) ≤
          (T.card : ℝ) * (γ + if near x z then 1 else 0) := by
      have he : (∑ y ∈ T, boolSign (truth x y) * boolSign (truth z y)) =
          ∑ xy : Bits k × Bits k,
            boolSign (pairingTruth (readX x) xy.1 xy.2) *
              boolSign (pairingTruth (readX z) xy.1 xy.2) := by
        change (∑ y ∈ (univ : Finset (Bits k × Bits k)).image Y, _) = _
        rw [sum_image]
        · apply sum_congr rfl
          intro xy _
          have hy : readY (Y xy) = xy := hrY xy
          simp only [truth, hy]
        · exact fun a _ b _ h => hY h
      have hg := permutation_gram (readX x) (readX z)
      let q := permutationDistance (readX x) (readX z)
      have hTcast : (T.card : ℝ) = (4:ℝ)^k := by exact_mod_cast htCard
      rw [he, hTcast]
      refine hg.trans ?_
      change (4:ℝ)^k / (2:ℝ)^q ≤ (4:ℝ)^k * (γ + if near x z then 1 else 0)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases hh : near x z
      · rw [ite_eq_left hh]
        have hq : (1:ℝ) ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
        have hi := (inv_le_one₀ (by positivity : 0 < (2:ℝ)^q)).2 hq
        linarith
      · rw [ite_eq_right hh, add_zero]
        have hq : d ≤ q := Nat.le_of_not_gt hh
        have hi : (2:ℝ)^d ≤ (2:ℝ)^q := pow_le_pow_right₀ (by norm_num) hq
        simpa [γ, one_div] using inv_anti₀ (by positivity) hi
    have bound := seeded_protocol hseed S T hs ht send back out wire hwire truth near B γ hγ hb hgram
    dsimp only at bound
    have hitEq (u : Fin seeds) :
        (@Finset.filter _ (fun xy =>
          (out u xy.2 (send u xy.1 (wire u xy.1 xy.2)) = true ↔ G xy.1 xy.2))
          (fun _ => Classical.propDecidable _) (S ×ˢ T)).card =
        ((S ×ˢ T).filter (fun xy =>
          out u xy.2 (send u xy.1 (wire u xy.1 xy.2)) = truth xy.1 xy.2)).card := by
      congr 1
      ext xy
      simp only [mem_filter]
      constructor
      · rintro ⟨hm,he⟩
        have hm' := mem_product.mp hm
        exact ⟨hm, Bool.eq_iff_iff.mpr (he.trans (htruth hm'.1 hm'.2))⟩
      · rintro ⟨hm,he⟩
        have hm' := mem_product.mp hm
        exact ⟨hm, (Bool.eq_iff_iff.mp he).trans (htruth hm'.1 hm'.2).symm⟩
    simp_rw [hitEq]
    simpa only [γ, div_eq_mul_inv, one_mul] using bound
  · intro b hb
    obtain ⟨sel,send,out,hprotocol⟩ := exact_pairing_protocol k b hb
    refine ⟨sel ∘ readY, fun x => send (readX x), fun y => out (readY y), ?_⟩
    intro x hx y hy
    change out (readY y) (send (readX x) (sel (readY y))) = true ↔ G x y
    rw [hprotocol]
    exact (htruth hx hy).symm

end ProtocolTransfer

end PEqualNP.Outside.L_lib_3081

open PEqualNP.Outside.L_lib_3081

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_3081 : letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ (k : ℕ) (A : Finset E), 0 < k → 1024*k ≤ n →
    n*n ≤ 3*A.card → n*n ≤ 3*Aᶜ.card →
    let I := Fin k
    let dist := fun (π σ : Equiv.Perm I) =>
      let τ := σ⁻¹ * π
      τ.support.card - τ.cycleType.card
    ∃ S T : Finset (Finset E), S.Nonempty ∧ T.Nonempty ∧
      k.factorial ≤ 4^(8*k)*S.card ∧ T.card = 4^k ∧
      (∀ X ∈ S, X ⊆ A) ∧ (∀ Y ∈ T, Y ⊆ Aᶜ) ∧
      (∀ X ∈ S, ∀ Y ∈ T, X ∪ Y ∈ F) ∧
      let pairs := S ×ˢ T
      (∀ c h seeds : ℕ, 0 < c → 0 < h → 0 < seeds →
        ∀ (send : Fin seeds → Finset E → Fin c → Fin h)
          (back : Fin seeds → Finset E → Fin h → Fin c)
          (out : Fin seeds → Finset E → Fin h → Bool)
          (wire : Fin seeds → Finset E → Finset E → Fin c),
          (∀ u, ∀ X ∈ S, ∀ Y ∈ T, ∀ v : Fin c,
            (back u Y (send u X v) = v ↔ v = wire u X Y)) →
          let hits := ∑ u : Fin seeds, (pairs.filter (fun xy =>
            out u xy.2 (send u xy.1 (wire u xy.1 xy.2)) = true ↔ good (xy.1 ∪ xy.2))).card
          let p : ℝ := (hits : ℝ) / ((seeds*pairs.card : ℕ) : ℝ)
          ∀ d : ℕ, 1 ≤ d →
            let B := (Finset.univ.filter (fun π : Equiv.Perm I => dist π 1 < d)).card
            (2*p-1)^2 ≤ (c : ℝ)/(2:ℝ)^d + (c : ℝ)*h*B/S.card) ∧
      ∀ b : ℕ, b ≤ k →
        let h := (k.factorial / b.factorial) * (b.choose (b/2))
        ∃ (sel : Finset E → Fin (2^b)) (send : Finset E → Fin (2^b) → Fin h)
          (out : Finset E → Fin h → Bool),
          ∀ X ∈ S, ∀ Y ∈ T, (out Y (send X (sel Y)) = true ↔ good (X ∪ Y)) := by
  classical
  dsimp only
  intro m s l t r hsl htr k A hk hbig ha hb
  let E := Fin (2*m+1+1) × Fin (2*m+1+1)
  let comp : Finset E := by
    letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
    exact Aᶜ
  let U (x y : Finset E) : Finset E := by
    letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
    exact x ∪ y
  have hComp : comp = Aᶜ := by
    ext u
    have hh : u ∈ comp ↔ u ∉ A := by
      letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
      exact Finset.mem_compl
    exact hh.trans Finset.mem_compl.symm
  have hU (x y : Finset E) : U x y = x ∪ y := by
    ext u
    have hh : u ∈ U x y ↔ u ∈ x ∨ u ∈ y := by
      letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
      exact Finset.mem_union
    exact hh.trans Finset.mem_union.symm
  have hb' : (2*m+1+1)*(2*m+1+1) ≤ 3*Aᶜ.card := by
    rw [← hComp]
    exact hb
  let Q := m - 27*k
  have hlen : 2*m+1 = PathLength (ChainLength k) Q := by
    dsimp [PathLength, ChainLength, Q]
    omega
  obtain ⟨P,X,Y,hP,hcard,hX,hY,hleft,hright,hcut⟩ :=
    exists_cut_matrix hk hlen (by omega) hbig s l t r hsl htr A ha hb'
  exact matrix_protocols P X Y (fun x => x ⊆ A) (fun y => y ⊆ comp)
    (fun x y => U x y ∈ @Finset.filter _ (PathFamily s l t r)
      (fun _ => Classical.propDecidable _) Finset.univ)
    (fun x y => Good (U x y) s t) hP hcard hX hY hleft (fun xy => hComp.symm ▸ hright xy)
    (fun π xy => by
      rw [hU]
      exact ⟨(mem_classical_filter _ _ _).2 ⟨Finset.mem_univ _, (hcut π xy).1⟩, (hcut π xy).2⟩)
