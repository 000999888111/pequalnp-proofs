import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2692
open Finset

section
variable {k : ℕ} (d : ℕ) (A : Finset (Finset (Fin k))) (w : Finset (Fin k) → ℕ)

def at' (d : ℕ) (T X : Finset (Fin k)) : ℕ := (T ∩ X).card - d
def R (X : Finset (Fin k)) : ℕ := ∑ T ∈ A, w T * at' d T X

theorem at_small {p U : Finset (Fin k)} (hp : p.card = d + 1) : at' d U p = if p ⊆ U then 1 else 0 := by
  unfold at'
  split_ifs with h
  · rw [inter_eq_right.2 h, hp]; omega
  · have : (U ∩ p).card < p.card := card_lt_card ⟨inter_subset_right, fun h' => h (fun x hx => (mem_inter.1 (h' hx)).1)⟩
    omega

theorem ext_bound (X C Z U : Finset (Fin k)) (hZ : Z ⊆ X) (hC : C ⊆ Z) (hCd : C.card = d) :
    ∑ x ∈ Z \ C, at' d U (insert x C) ≤ at' d U X := by
  have e : ∀ x ∈ Z \ C, at' d U (insert x C) = if insert x C ⊆ U then 1 else 0 := fun x hx =>
    at_small d (by rw [card_insert_of_notMem (mem_sdiff.1 hx).2, hCd])
  rw [sum_congr rfl e, ← card_filter]
  by_cases hCU : C ⊆ U
  · have hd : Disjoint C ((Z \ C).filter fun x => insert x C ⊆ U) := by
      rw [disjoint_left]; intro x h1 h2
      exact (mem_sdiff.1 (mem_filter.1 h2).1).2 h1
    have hs : C ∪ ((Z \ C).filter fun x => insert x C ⊆ U) ⊆ U ∩ X := by
      intro x hx
      rcases mem_union.1 hx with h | h
      · exact mem_inter.2 ⟨hCU h, hZ (hC h)⟩
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        exact mem_inter.2 ⟨h2 (mem_insert_self _ _), hZ (mem_sdiff.1 h1).1⟩
    have := card_le_card hs
    rw [card_union_of_disjoint hd, hCd] at this
    unfold at'; omega
  · rw [filter_eq_empty_iff.2 (fun x _ h => hCU ((subset_insert _ _).trans h))]; simp

theorem share (T p X : Finset (Fin k)) (hmin : ∀ p' ⊆ T, p'.card = d + 1 → R d A w p ≤ R d A w p') :
    at' d T X * R d A w p ≤ R d A w X := by
  by_cases hz : (T ∩ X).card ≤ d
  · have : at' d T X = 0 := by unfold at'; omega
    rw [this]; omega
  · obtain ⟨C, hC, hCd⟩ := exists_subset_card_eq (show d ≤ (T ∩ X).card by omega)
    have hcard : ((T ∩ X) \ C).card = at' d T X := by rw [card_sdiff_of_subset hC, hCd]; rfl
    calc at' d T X * R d A w p = ∑ x ∈ (T ∩ X) \ C, R d A w p := by rw [sum_const, hcard, smul_eq_mul]
      _ ≤ ∑ x ∈ (T ∩ X) \ C, R d A w (insert x C) := sum_le_sum fun x hx => hmin _
          (insert_subset (mem_inter.1 (mem_sdiff.1 hx).1).1 (hC.trans inter_subset_left))
          (by rw [card_insert_of_notMem (mem_sdiff.1 hx).2, hCd])
      _ = ∑ U ∈ A, w U * ∑ x ∈ (T ∩ X) \ C, at' d U (insert x C) := by
          unfold R; rw [sum_comm]; exact sum_congr rfl fun U _ => by rw [mul_sum]
      _ ≤ R d A w X := sum_le_sum fun U _ => Nat.mul_le_mul_left _ (ext_bound d X C (T ∩ X) U inter_subset_right hC hCd)

theorem aux (hA : ∀ T ∈ A, d < T.card ∧ 0 < w T) :
    ∃ pick : Finset (Fin k) → Finset (Fin k),
      (∀ T ∈ A, pick T ⊆ T ∧ (pick T).card = d + 1 ∧ 0 < R d A w (pick T) ∧ ∀ X, at' d T X * R d A w (pick T) ≤ R d A w X) ∧
      (∑ T ∈ A, (w T : ℚ) / (R d A w (pick T) : ℚ)) ≤ ((((univ : Finset (Fin k)).powersetCard (d + 1)).filter fun X => 0 < R d A w X).card : ℚ) := by
  have h1 : ∀ T : Finset (Fin k), ∃ p, d < T.card → (p ⊆ T ∧ p.card = d + 1 ∧ ∀ p' ⊆ T, p'.card = d + 1 → R d A w p ≤ R d A w p') := by
    intro T
    by_cases h : d < T.card
    · obtain ⟨p, hp, hm⟩ := exists_min_image (T.powersetCard (d + 1)) (R d A w) (powersetCard_nonempty.2 h)
      obtain ⟨a, b⟩ := mem_powersetCard.1 hp
      exact ⟨p, fun _ => ⟨a, b, fun p' ha hb => hm p' (mem_powersetCard.2 ⟨ha, hb⟩)⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose pick hpick using h1
  have wle : ∀ T ∈ A, ∀ q : Finset (Fin k), (∑ U ∈ A.filter fun U => pick U = q, w U) ≤ R d A w q := by
    intro T _ q
    unfold R
    refine (sum_le_sum (g := fun U => w U * at' d U q) fun U hU => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    obtain ⟨hU, e⟩ := mem_filter.1 hU
    obtain ⟨a, b, _⟩ := hpick U (hA U hU).1
    rw [e] at a b
    rw [at_small d b, if_pos a, mul_one]
  have hpos : ∀ T ∈ A, 0 < R d A w (pick T) := fun T hT => by
    refine lt_of_lt_of_le (hA T hT).2 (le_trans ?_ (wle T hT (pick T)))
    exact single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨hT, rfl⟩)
  refine ⟨pick, fun T hT => ?_, ?_⟩
  · obtain ⟨a, b, c⟩ := hpick T (hA T hT).1
    exact ⟨a, b, hpos T hT, fun X => share d A w T (pick T) X c⟩
  · rw [← sum_fiberwise_of_maps_to (s := A) (t := ((univ : Finset (Fin k)).powersetCard (d + 1)).filter fun X => 0 < R d A w X) (g := pick)
      (fun T hT => mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, (hpick T (hA T hT).1).2.1⟩, hpos T hT⟩)]
    rw [card_eq_sum_ones]
    push_cast
    refine sum_le_sum fun q hq => ?_
    have hq0 : (0 : ℚ) < R d A w q := by exact_mod_cast (mem_filter.1 hq).2
    have : ∑ T ∈ A with pick T = q, (w T : ℚ) / (R d A w (pick T) : ℚ) = (∑ T ∈ A with pick T = q, (w T : ℚ)) / R d A w q := by
      rw [sum_div]; exact sum_congr rfl fun T hT => by rw [(mem_filter.1 hT).2]
    rw [this, div_le_one hq0]
    rcases (A.filter fun U => pick U = q).eq_empty_or_nonempty with h | ⟨T, hT⟩
    · rw [h]; simp
    · exact_mod_cast wle T (mem_filter.1 hT).1 q

end
end PEqualNP.Outside.L_lib_2692

theorem PEqualNP.Outside.L_lib_2692 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k d : ℕ,
  let S := Finset (Fin k)
  let atom := fun (T X : S) => (T ∩ X).card - d
  ∀ (A : Finset S) (w : S → ℕ), (∀ T ∈ A, d < T.card ∧ 0 < w T) →
    let R := fun X : S => ∑ T ∈ A, w T * atom T X
    let live := ((Finset.univ : S).powersetCard (d+1)).filter (fun X => 0 < R X)
    ∃ pick : S → S,
      (∀ T ∈ A, pick T ⊆ T ∧ (pick T).card = d+1 ∧ 0 < R (pick T) ∧
        ∀ X : S, atom T X * R (pick T) ≤ R X) ∧
      (∑ T ∈ A, (w T : ℚ) / (R (pick T) : ℚ)) ≤ (live.card : ℚ)) := by
  intro k d S atom A w hA R live
  have hat : atom = PEqualNP.Outside.L_lib_2692.at' d := by
    funext T X; simp only [atom, PEqualNP.Outside.L_lib_2692.at']; congr!
  have hR : R = PEqualNP.Outside.L_lib_2692.R d A w := by
    funext X; simp only [R, PEqualNP.Outside.L_lib_2692.R]; rw [hat]
  obtain ⟨pick, h1, h2⟩ := PEqualNP.Outside.L_lib_2692.aux d A w hA
  refine ⟨pick, ?_, ?_⟩
  · rw [hat, hR]; exact h1
  · have hl : live.card = (((Finset.univ : Finset (Fin k)).powersetCard (d + 1)).filter fun X => 0 < PEqualNP.Outside.L_lib_2692.R d A w X).card := by
      simp only [live]; rw [hR]; congr!
    rw [hl, hR]; exact h2
