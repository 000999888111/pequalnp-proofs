import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3246

def Fits {G : Type} [Group G] {n : Nat} (I : Finset (Fin n)) (x y : Fin n → G) : Prop :=
  ∃ g : G, ∀ i ∈ I, g * x i ≠ y i

def Same {G : Type} [Group G] {n : Nat} (I : Finset (Fin n)) (x z : Fin n → G) : Prop :=
  ∃ g : G, ∀ i ∈ I, z i = g * x i

theorem small {G : Type} [Group G] [Fintype G] {n : Nat} (I : Finset (Fin n))
    (hI : I.card < Fintype.card G) (x y : Fin n → G) : Fits I x y := by
  classical
  have hlt : (I.image (fun i => y i * (x i)⁻¹)).card < (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_image_le hI
  obtain ⟨g, -, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨g, fun i hi e => hg ?_⟩
  refine Finset.mem_image.2 ⟨i, hi, ?_⟩
  rw [← e]
  group

theorem same_fits {G : Type} [Group G] {n : Nat} (I : Finset (Fin n)) (x z : Fin n → G)
    (hs : Same I x z) (y : Fin n → G) : Fits I x y ↔ Fits I z y := by
  obtain ⟨h, hh⟩ := hs
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g * h⁻¹, fun i hi => ?_⟩
    rw [hh i hi]
    have := hg i hi
    simpa [mul_assoc] using this
  · rintro ⟨g, hg⟩
    refine ⟨g * h, fun i hi => ?_⟩
    have := hg i hi
    rw [hh i hi] at this
    simpa [mul_assoc] using this

theorem mono {G : Type} [Group G] {n : Nat} {T I : Finset (Fin n)} (hT : T ⊆ I)
    {x y : Fin n → G} (h : Fits I x y) : Fits T x y := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun i hi => hg i (hT hi)⟩

theorem part2 {G : Type} [Group G] [Fintype G] {n : Nat} (I : Finset (Fin n))
    (x z : Fin n → G) (hI : Fintype.card G ≤ I.card) (hs : ¬ Same I x z) :
    ∃ (T : Finset (Fin n)) (y : Fin n → G), T ⊆ I ∧ T.card = Fintype.card G ∧
      ¬ Fits T x y ∧ Fits I z y := by
  classical
  let d : Fin n → G := fun i => z i * (x i)⁻¹
  have hzd : ∀ i, z i = d i * x i := fun i => by simp [d]
  obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ I, ∃ b ∈ I, d a ≠ d b := by
    by_contra hc
    push_neg at hc
    have hq : 0 < Fintype.card G := Fintype.card_pos
    obtain ⟨a, ha⟩ : I.Nonempty := by
      rw [← Finset.card_pos]; omega
    exact hs ⟨d a, fun i hi => by rw [hzd i, hc i hi a ha]⟩
  have hab' : a ≠ b := fun e => hab (by rw [e])
  have hq2 : 2 ≤ Fintype.card G := by
    have : ({d a, d b} : Finset G).card = 2 := Finset.card_pair hab
    rw [← this, ← Finset.card_univ]
    exact Finset.card_le_univ _
  have hsub : ({a, b} : Finset (Fin n)) ⊆ I := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ha
    · rw [Finset.mem_singleton.1 hi]; exact hb
  obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq hsub
    (by rw [Finset.card_pair hab']; exact hq2) hI
  have haT : a ∈ T := hT1 (by simp)
  have hbT : b ∈ T := hT1 (by simp)
  obtain ⟨f, hfi, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : ↥T => (Finset.univ : Finset G).erase (d i.val))).1 (by
    intro s
    have hsT : s.card ≤ Fintype.card G := by
      rw [← hT3]
      calc s.card ≤ (Finset.univ : Finset ↥T).card := Finset.card_le_univ _
        _ = T.card := by rw [Finset.card_univ, Fintype.card_coe]
    rcases Nat.lt_or_ge s.card (Fintype.card G) with hlt | hge
    · rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · simp
      · have : ((Finset.univ : Finset G).erase (d i.val)).card ≤
            (s.biUnion (fun i : ↥T => (Finset.univ : Finset G).erase (d i.val))).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem
            (fun i : ↥T => (Finset.univ : Finset G).erase (d i.val)) hi)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this
        omega
    · have hsu : s = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_coe]; omega
      have : (s.biUnion (fun i : ↥T => (Finset.univ : Finset G).erase (d i.val))) =
          Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro g
        rw [Finset.mem_biUnion]
        by_cases hg : g = d a
        · refine ⟨⟨b, hbT⟩, by rw [hsu]; exact Finset.mem_univ _, ?_⟩
          rw [Finset.mem_erase]
          exact ⟨fun e => hab (hg.symm.trans e), Finset.mem_univ _⟩
        · refine ⟨⟨a, haT⟩, by rw [hsu]; exact Finset.mem_univ _, ?_⟩
          rw [Finset.mem_erase]
          exact ⟨hg, Finset.mem_univ _⟩
      rw [this, Finset.card_univ]
      exact hsT)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hfi, ?_⟩
    rw [Fintype.card_coe, hT3]
  have hfd : ∀ i : ↥T, f i ≠ d i.val := fun i => (Finset.mem_erase.1 (hfm i)).1
  let alt : G → G := fun u => if u = d a then d b else d a
  have halt : ∀ u, alt u ≠ u := by
    intro u
    by_cases hu : u = d a
    · simp only [alt, if_pos hu]; rw [hu]; exact fun e => hab e.symm
    · simp only [alt, if_neg hu]; exact fun e => hu e.symm
  let y : Fin n → G := fun i => if h : i ∈ T then f ⟨i, h⟩ * x i else alt (z i)
  refine ⟨T, y, hT2, hT3, ?_, ⟨1, fun i hi => ?_⟩⟩
  · rintro ⟨g, hg⟩
    obtain ⟨i, hi⟩ := hfb.2 g
    apply hg i.val i.property
    simp only [y, dif_pos i.property, hi]
  · rw [one_mul]
    by_cases h : i ∈ T
    · simp only [y, dif_pos h]
      intro e
      apply hfd ⟨i, h⟩
      rw [hzd i] at e
      exact (mul_right_cancel e).symm
    · simp only [y, dif_neg h]
      exact fun e => halt (z i) e.symm

theorem part1 {G : Type} [Group G] [Fintype G] {n : Nat} (I : Finset (Fin n))
    (x z : Fin n → G) :
    (∀ y : Fin n → G, Fits I x y ↔ Fits I z y) ↔ I.card < Fintype.card G ∨ Same I x z := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨T, y, hT, -, hx, hz⟩ := part2 I x z hc.1 hc.2
    exact hx (mono hT ((h y).2 hz))
  · rintro (h | h) y
    · exact ⟨fun _ => small I h z y, fun _ => small I h x y⟩
    · exact same_fits I x z h y

theorem card_sec {α β γ : Type} {F : Fintype α} [Fintype γ] {dB : DecidableEq β}
    (f : α → β) (M : α → γ) (R : γ → α) (hMR : ∀ c, M (R c) = c)
    (hf : ∀ x z, f x = f z ↔ M x = M z) :
    ((@Finset.univ α F).image f).card = Fintype.card γ := by
  have e : (@Finset.univ α F).image f = (Finset.univ : Finset γ).image (fun c => f (R c)) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨M x, (hf _ _).2 (hMR _)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨R c, rfl⟩
  rw [e, Finset.card_image_of_injective _ (fun c c' h => by
    rw [← hMR c, ← hMR c']; exact (hf _ _).1 h), Finset.card_univ]

theorem same_iff_M {G : Type} [Group G] {m : Nat} (x z : Fin (m + 1) → G) :
    Same Finset.univ x z ↔
      (fun i : Fin m => (x 0)⁻¹ * x i.succ) = (fun i : Fin m => (z 0)⁻¹ * z i.succ) := by
  constructor
  · rintro ⟨g, hg⟩
    funext i
    rw [hg 0 (Finset.mem_univ _), hg i.succ (Finset.mem_univ _)]
    group
  · intro h
    refine ⟨z 0 * (x 0)⁻¹, fun i _ => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · group
    · have this : (x 0)⁻¹ * x j.succ = (z 0)⁻¹ * z j.succ := congrFun h j
      rw [mul_assoc, this]
      group

theorem count_small {G : Type} [Group G] [Fintype G] {n : Nat} {F : Fintype (Fin n → G)}
    {dB : DecidableEq ((Fin n → G) → Bool)}
    {dF : ∀ x y : Fin n → G, Decidable (Fits Finset.univ x y)}
    (hn : n < Fintype.card G) :
    ((@Finset.univ _ F).image (fun x y => @decide (Fits Finset.univ x y) (dF x y))).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨fun _ => true, ?_⟩
  ext b
  rw [Finset.mem_image, Finset.mem_singleton]
  have hc : (Finset.univ : Finset (Fin n)).card < Fintype.card G := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hn
  constructor
  · rintro ⟨x, -, rfl⟩
    funext y
    exact decide_eq_true (small _ hc x y)
  · rintro rfl
    refine ⟨fun _ => 1, Finset.mem_univ _, ?_⟩
    funext y
    exact decide_eq_true (small _ hc _ y)

theorem count_big {G : Type} [Group G] [Fintype G] {n : Nat} {F : Fintype (Fin n → G)}
    {dB : DecidableEq ((Fin n → G) → Bool)}
    {dF : ∀ x y : Fin n → G, Decidable (Fits Finset.univ x y)}
    (hn : Fintype.card G ≤ n) :
    ((@Finset.univ _ F).image (fun x y => @decide (Fits Finset.univ x y) (dF x y))).card =
      Fintype.card G ^ (n - 1) := by
  have hq : 0 < Fintype.card G := Fintype.card_pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hc : ¬ (Finset.univ : Finset (Fin (m + 1))).card < Fintype.card G := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rw [card_sec (γ := Fin m → G) _ (fun x i => (x 0)⁻¹ * x i.succ) (fun v => Fin.cons 1 v)]
  · rw [Fintype.card_fun, Fintype.card_fin]
  · intro v
    funext i
    simp
  · intro x z
    rw [← same_iff_M, funext_iff]
    simp only [decide_eq_decide]
    rw [part1]
    constructor
    · rintro (h | h)
      · exact absurd h hc
      · exact h
    · exact Or.inr

end PEqualNP.Outside.L_lib_3246

theorem PEqualNP.Outside.L_lib_3246 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (G : Type) [Group G] [Fintype G] (n : Nat),
  let word := Fin n → G
  let fits := fun (I : Finset (Fin n)) (x y : word) =>
    ∃ g : G, ∀ i ∈ I, g * x i ≠ y i
  let same := fun (I : Finset (Fin n)) (x z : word) =>
    ∃ g : G, ∀ i ∈ I, z i = g * x i
  let bit := fun (x y : word) => decide (fits Finset.univ x y)
  (∀ (I : Finset (Fin n)) (x z : word),
    ((∀ y : word, fits I x y ↔ fits I z y) ↔
      I.card < Fintype.card G ∨ same I x z) ∧
    (Fintype.card G ≤ I.card → ¬ same I x z →
      ∃ (T : Finset (Fin n)) (y : word), T ⊆ I ∧ T.card = Fintype.card G ∧
        ¬ fits T x y ∧ fits I z y)) ∧
  ((Finset.univ : Finset word).image bit).card =
    if n < Fintype.card G then 1 else Fintype.card G ^ (n-1)) := by
  intro G _ _ n word fits same bit
  refine ⟨fun I x z => ⟨PEqualNP.Outside.L_lib_3246.part1 I x z,
    PEqualNP.Outside.L_lib_3246.part2 I x z⟩, ?_⟩
  split_ifs with h
  · exact PEqualNP.Outside.L_lib_3246.count_small h
  · exact PEqualNP.Outside.L_lib_3246.count_big (by omega)
