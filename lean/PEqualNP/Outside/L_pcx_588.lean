import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_588_aux

open Classical

abbrev Match (q : Nat) := { p : Equiv.Perm (Fin (2 * q)) // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i }

def respects (q : Nat) (p : Match q) (X : Finset (Fin (2 * q))) : Prop :=
  ∀ i : Fin (2 * q), i ∈ X ↔ p.val i ∈ X

def transv (q : Nat) (p : Match q) (S : Finset (Fin (2 * q))) : Prop :=
  ∀ i : Fin (2 * q), i ∈ S ↔ p.val i ∉ S

noncomputable def ind (q : Nat) (X : Finset (Fin (2 * q))) (p : Match q) : ℚ :=
  if respects q p X then 1 else 0

noncomputable def sgnInd (q : Nat) (p : Match q) (X : Finset (Fin (2 * q))) : ℚ :=
  ((-1 : ℚ) ^ (X.card / 2)) * ind q X p

noncomputable def walsh (q : Nat) (f : Finset (Fin (2 * q)) → ℚ) (S : Finset (Fin (2 * q))) : ℚ :=
  ∑ X : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (X ∩ S).card) * f X

noncomputable def B0 (q : Nat) (hq : 0 < q) : Finset (Finset (Fin (2 * q))) :=
  Finset.univ.filter (fun S => S.card = q ∧ (⟨0, by omega⟩ : Fin (2 * q)) ∈ S)

noncomputable def Bal (q : Nat) : Finset (Finset (Fin (2 * q))) :=
  Finset.univ.filter (fun S => S.card = q)

lemma card_Bal (q : Nat) : (Bal q).card = (2 * q).choose q := by
  have hEq : Bal q = Finset.powersetCard q (Finset.univ : Finset (Fin (2 * q))) := by
    ext S; simp [Bal, Finset.mem_powersetCard]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma two_mul_card_B0 (q : Nat) (hq : 0 < q) : 2 * (B0 q hq).card = (2 * q).choose q := by
  have hU : Bal q = B0 q hq ∪ (B0 q hq).image compl := by
    ext S
    simp only [Bal, B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcard
      by_cases hv : (⟨0, by omega⟩ : Fin (2 * q)) ∈ S
      · left; exact ⟨hcard, hv⟩
      · right
        refine ⟨Sᶜ, ⟨?_, ?_⟩, compl_compl S⟩
        · rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
        · simp only [Finset.mem_compl]; exact hv
    · rintro (⟨hc, _⟩ | ⟨T, ⟨hc, _⟩, rfl⟩)
      · exact hc
      · rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  have hdisj : Disjoint (B0 q hq) ((B0 q hq).image compl) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hS1 hS2
    rcases hS2 with ⟨T, ⟨_, hTv⟩, rfl⟩
    exact (Finset.mem_compl.mp hS1.2) hTv
  have hcard_img : ((B0 q hq).image compl).card = (B0 q hq).card :=
    Finset.card_image_of_injective _ compl_injective
  rw [← card_Bal q, hU, Finset.card_union_of_disjoint hdisj, hcard_img]
  omega

lemma respects_compl (q : Nat) (p : Match q) (X : Finset (Fin (2 * q))) :
    respects q p Xᶜ ↔ respects q p X := by
  simp only [respects, Finset.mem_compl, not_iff_not]

lemma respects_even_card (q : Nat) (p : Match q) (X : Finset (Fin (2 * q))) :
    respects q p X → X.card % 2 = 0 := by
  induction hn : X.card using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    intro hresp
    by_cases hem : X = ∅
    · subst hem; simp at hn; omega
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hpa : p.val a ∈ X := (hresp a).mp ha
      have hne : p.val a ≠ a := p.property.2 a
      let X' : Finset (Fin (2 * q)) := (X.erase a).erase (p.val a)
      have hpa' : p.val a ∈ X.erase a := Finset.mem_erase.mpr ⟨hne, hpa⟩
      have hcard' : X'.card + 2 = m := by
        have h1 : (X.erase a).card + 1 = X.card := Finset.card_erase_add_one ha
        have h2 : X'.card + 1 = (X.erase a).card := Finset.card_erase_add_one hpa'
        omega
      have hresp' : respects q p X' := by
        intro i
        simp only [X', Finset.mem_erase]
        have hinv := p.property.1
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun heq => h2 (by rw [← hinv i, heq, hinv a]),
                  fun heq => h1 (by rw [← hinv i, heq]),
                  (hresp i).mp h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun heq => h2 (by rw [heq, hinv a]),
                  fun heq => h1 (by rw [heq]),
                  (hresp i).mpr h3⟩
      have hmod := ih X'.card (by omega) X' rfl hresp'
      omega

lemma odd_cut_identity (q : Nat) (Y : Finset (Fin (2 * q))) (p : Match q) :
    ∑ u ∈ Y, ind q (Y.erase u) p = ∑ v ∈ Yᶜ, ind q (insert v Y) p := by
  let Cross : Finset (Fin (2 * q)) := Y.filter (fun u => p.val u ∉ Y)
  have hL : ∀ u ∈ Y, respects q p (Y.erase u) ↔ Cross = {u} := by
    intro u hu
    constructor
    · intro hresp
      ext x
      simp only [Cross, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxY, hpx⟩
        by_contra hne
        have hxE : x ∈ Y.erase u := Finset.mem_erase.mpr ⟨hne, hxY⟩
        have hpxE := (hresp x).mp hxE
        exact hpx (Finset.mem_erase.mp hpxE).2
      · rintro rfl
        refine ⟨hu, ?_⟩
        intro hpu
        have hpuE : p.val x ∈ Y.erase x := Finset.mem_erase.mpr ⟨p.property.2 x, hpu⟩
        have huE := (hresp x).mpr hpuE
        exact (Finset.mem_erase.mp huE).1 rfl
    · intro hC i
      have huC : u ∈ Cross := by rw [hC]; simp
      have hpu_not : p.val u ∉ Y := (Finset.mem_filter.mp huC).2
      simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hiu, hiY⟩
        have hpiY : p.val i ∈ Y := by
          by_contra hnot
          have hiC : i ∈ Cross := Finset.mem_filter.mpr ⟨hiY, hnot⟩
          rw [hC, Finset.mem_singleton] at hiC
          exact hiu hiC
        refine ⟨fun heq => hpu_not (by rw [← heq, p.property.1]; exact hiY), hpiY⟩
      · rintro ⟨hpiu, hpiY⟩
        have hiY : i ∈ Y := by
          by_contra hnot
          have hpiC : p.val i ∈ Cross := Finset.mem_filter.mpr ⟨hpiY, by rwa [p.property.1]⟩
          rw [hC, Finset.mem_singleton] at hpiC
          exact hpiu hpiC
        refine ⟨fun heq => hpu_not (by rw [← heq]; exact hpiY), hiY⟩
  have hR : ∀ v ∈ Yᶜ, respects q p (insert v Y) ↔ Cross = {p.val v} := by
    intro v hv
    have hv_not : v ∉ Y := Finset.mem_compl.mp hv
    constructor
    · intro hresp
      ext x
      simp only [Cross, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxY, hpx⟩
        have hxI : x ∈ insert v Y := Finset.mem_insert_of_mem hxY
        have hpxI := (hresp x).mp hxI
        rcases Finset.mem_insert.mp hpxI with h1 | h2
        · rw [← h1, p.property.1]
        · exact absurd h2 hpx
      · rintro rfl
        have hpvI : p.val v ∈ insert v Y := (hresp v).mp (Finset.mem_insert_self v Y)
        have hpvY : p.val v ∈ Y := by
          rcases Finset.mem_insert.mp hpvI with h1 | h2
          · exact absurd h1 (p.property.2 v)
          · exact h2
        refine ⟨hpvY, ?_⟩
        rw [p.property.1]; exact hv_not
    · intro hC i
      have hpvC : p.val v ∈ Cross := by rw [hC]; simp
      have hpvY : p.val v ∈ Y := (Finset.mem_filter.mp hpvC).1
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hiY)
        · right; exact hpvY
        · by_cases hipv : i = p.val v
          · left; rw [hipv, p.property.1]
          · right
            by_contra hnot
            have hiC : i ∈ Cross := Finset.mem_filter.mpr ⟨hiY, hnot⟩
            rw [hC, Finset.mem_singleton] at hiC
            exact hipv hiC
      · rintro (hpi_v | hpiY)
        · right; rw [← p.property.1 i, hpi_v]; exact hpvY
        · by_cases hi_v : i = v
          · left; exact hi_v
          · right
            by_contra hnot
            have hpiC : p.val i ∈ Cross := Finset.mem_filter.mpr ⟨hpiY, by rwa [p.property.1]⟩
            rw [hC, Finset.mem_singleton] at hpiC
            exact hi_v (p.val.injective hpiC)
  by_cases hc1 : Cross.card = 1
  · obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp hc1
    have hu0_mem : u0 ∈ Cross := by rw [hu0]; simp
    have hu0Y : u0 ∈ Y := (Finset.mem_filter.mp hu0_mem).1
    have hpu0Yc : p.val u0 ∈ Yᶜ := Finset.mem_compl.mpr (Finset.mem_filter.mp hu0_mem).2
    have hLHS : ∑ u ∈ Y, ind q (Y.erase u) p = 1 := by
      rw [show (∑ u ∈ Y, ind q (Y.erase u) p) = ∑ u ∈ Y, if u = u0 then (1 : ℚ) else 0 by
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only [ind]
        rw [hL u hu, hu0]
        by_cases h : u = u0
        · subst h; simp
        · have hne : ({u0} : Finset (Fin (2 * q))) ≠ {u} := fun heq => h (Finset.singleton_injective heq).symm
          simp [h, hne]]
      simp [hu0Y]
    have hRHS : ∑ v ∈ Yᶜ, ind q (insert v Y) p = 1 := by
      rw [show (∑ v ∈ Yᶜ, ind q (insert v Y) p) = ∑ v ∈ Yᶜ, if v = p.val u0 then (1 : ℚ) else 0 by
        refine Finset.sum_congr rfl fun v hv => ?_
        dsimp only [ind]
        rw [hR v hv, hu0]
        by_cases h : v = p.val u0
        · subst h; simp [p.property.1]
        · have hne : ({u0} : Finset (Fin (2 * q))) ≠ {p.val v} := by
            intro heq
            have : u0 = p.val v := Finset.singleton_injective heq
            exact h (by rw [this, p.property.1])
          simp [h, hne]]
      simp [hpu0Yc]
    rw [hLHS, hRHS]
  · have hLHS : ∑ u ∈ Y, ind q (Y.erase u) p = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      dsimp only [ind]
      have hnot : ¬ respects q p (Y.erase u) := by
        rw [hL u hu]; intro heq; rw [heq, Finset.card_singleton] at hc1; exact hc1 rfl
      simp [hnot]
    have hRHS : ∑ v ∈ Yᶜ, ind q (insert v Y) p = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      dsimp only [ind]
      have hnot : ¬ respects q p (insert v Y) := by
        rw [hR v hv]; intro heq; rw [heq, Finset.card_singleton] at hc1; exact hc1 rfl
      simp [hnot]
    rw [hLHS, hRHS]

lemma up_injective (q k : Nat) (hk : k < q) (g : Finset (Fin (2 * q)) → ℚ)
    (hsupp : ∀ X, X.card ≠ k → g X = 0)
    (hup : ∀ Y : Finset (Fin (2 * q)), Y.card = k + 1 → ∑ u ∈ Y, g (Y.erase u) = 0) :
    ∀ X, g X = 0 := by
  let L : Nat → Finset (Finset (Fin (2 * q))) := fun m =>
    Finset.powersetCard m (Finset.univ : Finset (Fin (2 * q)))
  let U : (Finset (Fin (2 * q)) → ℚ) → Finset (Fin (2 * q)) → ℚ := fun f Y =>
    ∑ u ∈ Y, f (Y.erase u)
  let D : (Finset (Fin (2 * q)) → ℚ) → Finset (Fin (2 * q)) → ℚ := fun f X =>
    ∑ v ∈ Xᶜ, f (insert v X)
  have hAdj : ∀ (m : Nat) (f1 f2 : Finset (Fin (2 * q)) → ℚ),
      ∑ Y ∈ L (m + 1), f1 Y * U f2 Y = ∑ X ∈ L m, D f1 X * f2 X := by
    intro m f1 f2
    have hL1 : ∑ Y ∈ L (m + 1), f1 Y * U f2 Y =
        ∑ Y ∈ L (m + 1), ∑ u ∈ Y, f1 Y * f2 (Y.erase u) := by
      refine Finset.sum_congr rfl fun Y _ => ?_; dsimp only [U]; rw [Finset.mul_sum]
    have hR1 : ∑ X ∈ L m, D f1 X * f2 X =
        ∑ X ∈ L m, ∑ v ∈ Xᶜ, f1 (insert v X) * f2 X := by
      refine Finset.sum_congr rfl fun X _ => ?_; dsimp only [D]; rw [Finset.sum_mul]
    rw [hL1, hR1]
    have hsigL : ∑ Y ∈ L (m + 1), ∑ u ∈ Y, f1 Y * f2 (Y.erase u) =
        ∑ p ∈ (L (m + 1)).sigma (fun Y => Y), f1 p.1 * f2 (p.1.erase p.2) :=
      Finset.sum_sigma' (L (m + 1)) (fun Y => Y) (fun Y u => f1 Y * f2 (Y.erase u))
    have hsigR : ∑ X ∈ L m, ∑ v ∈ Xᶜ, f1 (insert v X) * f2 X =
        ∑ p ∈ (L m).sigma (fun X => Xᶜ), f1 (insert p.2 p.1) * f2 p.1 :=
      Finset.sum_sigma' (L m) (fun X => Xᶜ) (fun X v => f1 (insert v X) * f2 X)
    rw [hsigL, hsigR]
    refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨Y, u⟩ hp
      simp only [Finset.mem_sigma, L, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_compl, Finset.mem_erase] at hp ⊢
      exact ⟨by rw [Finset.card_erase_of_mem hp.2, hp.1]; omega, fun h => h.1 rfl⟩
    · rintro ⟨Y1, u1⟩ hp1 ⟨Y2, u2⟩ hp2 heq
      simp only [Finset.mem_sigma] at hp1 hp2
      have hu : u1 = u2 := by simpa using congrArg Sigma.snd heq
      subst hu
      have hY : Y1.erase u1 = Y2.erase u1 := by simpa using congrArg Sigma.fst heq
      have hYeq : Y1 = Y2 := by
        rw [← Finset.insert_erase hp1.2, ← Finset.insert_erase hp2.2, hY]
      subst hYeq; rfl
    · rintro ⟨X, v⟩ hp
      simp only [Finset.mem_sigma, L, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_compl] at hp
      refine ⟨⟨insert v X, v⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, L, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨by rw [Finset.card_insert_of_notMem hp.2, hp.1], Finset.mem_insert_self v X⟩
      · simp [Finset.erase_insert hp.2]
    · rintro ⟨Y, u⟩ hp
      simp only [Finset.mem_sigma] at hp
      rw [Finset.insert_erase hp.2]
  have hDU : ∀ X ∈ L k, D (U g) X = ((2 * q - 2 * k : Nat) : ℚ) * g X + ∑ u ∈ X, D g (X.erase u) := by
    intro X hX
    have hXcard : X.card = k := (Finset.mem_powersetCard.mp hX).2
    have hXc_card : Xᶜ.card = 2 * q - k := by rw [Finset.card_compl, Fintype.card_fin, hXcard]
    have h1 : D (U g) X = ((2 * q - k : Nat) : ℚ) * g X +
        ∑ v ∈ Xᶜ, ∑ u ∈ X, g (insert v (X.erase u)) := by
      dsimp only [D, U]
      have hsplit : ∀ v ∈ Xᶜ, ∑ u ∈ insert v X, g ((insert v X).erase u) =
          g X + ∑ u ∈ X, g (insert v (X.erase u)) := by
        intro v hv
        have hvX : v ∉ X := Finset.mem_compl.mp hv
        rw [Finset.sum_insert hvX, Finset.erase_insert hvX]
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        have hne : v ≠ u := fun heq => hvX (heq ▸ hu)
        rw [Finset.erase_insert_of_ne hne]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hXc_card]
    have h2 : ∑ u ∈ X, D g (X.erase u) = (k : ℚ) * g X +
        ∑ u ∈ X, ∑ v ∈ Xᶜ, g (insert v (X.erase u)) := by
      dsimp only [D]
      have hsplit : ∀ u ∈ X, ∑ v ∈ (X.erase u)ᶜ, g (insert v (X.erase u)) =
          g X + ∑ v ∈ Xᶜ, g (insert v (X.erase u)) := by
        intro u hu
        have hcompl : (X.erase u)ᶜ = insert u Xᶜ := by
          ext w; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert, not_and]
          by_cases hw : w = u
          · subst hw; simp [hu]
          · simp [hw]
        have huXc : u ∉ Xᶜ := by simp [hu]
        rw [hcompl, Finset.sum_insert huXc, Finset.insert_erase hu]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hXcard]
    rw [h1, h2, Finset.sum_comm]
    have hcast : ((2 * q - k : Nat) : ℚ) = ((2 * q - 2 * k : Nat) : ℚ) + (k : ℚ) := by
      exact_mod_cast (show 2 * q - k = (2 * q - 2 * k) + k by omega)
    rw [hcast]; ring
  have hLHS0 : ∑ X ∈ L k, D (U g) X * g X = 0 := by
    rw [← hAdj k (U g) g]
    refine Finset.sum_eq_zero fun Y hY => ?_
    have hYc : Y.card = k + 1 := (Finset.mem_powersetCard.mp hY).2
    have hUY : U g Y = 0 := hup Y hYc
    simp [hUY]
  have hnonneg_down : 0 ≤ ∑ X ∈ L k, (∑ u ∈ X, D g (X.erase u)) * g X := by
    cases k with
    | zero =>
      have h0 : ∑ X ∈ L 0, (∑ u ∈ X, D g (X.erase u)) * g X = 0 := by
        refine Finset.sum_eq_zero fun X hX => ?_
        have hXc : X.card = 0 := (Finset.mem_powersetCard.mp hX).2
        rw [Finset.card_eq_zero.mp hXc]; simp
      rw [h0]
    | succ m =>
      have hEq : ∑ X ∈ L (m + 1), (∑ u ∈ X, D g (X.erase u)) * g X =
          ∑ Z ∈ L m, (D g Z) * (D g Z) := by
        have h1 : ∑ X ∈ L (m + 1), (∑ u ∈ X, D g (X.erase u)) * g X =
            ∑ X ∈ L (m + 1), g X * U (D g) X := by
          refine Finset.sum_congr rfl fun X _ => by dsimp only [U]; ring
        rw [h1, hAdj m g (D g)]
      rw [hEq]
      exact Finset.sum_nonneg fun Z _ => mul_self_nonneg _
  have hsum_eq : 0 = ((2 * q - 2 * k : Nat) : ℚ) * ∑ X ∈ L k, g X * g X +
      ∑ X ∈ L k, (∑ u ∈ X, D g (X.erase u)) * g X := by
    rw [← hLHS0]
    rw [show (∑ X ∈ L k, D (U g) X * g X) =
        ∑ X ∈ L k, (((2 * q - 2 * k : Nat) : ℚ) * (g X * g X) + (∑ u ∈ X, D g (X.erase u)) * g X) by
      refine Finset.sum_congr rfl fun X hX => by rw [hDU X hX]; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_coeff : (0 : ℚ) < ((2 * q - 2 * k : Nat) : ℚ) := by
    exact_mod_cast (show 0 < 2 * q - 2 * k by omega)
  have hsq_nonneg : 0 ≤ ∑ X ∈ L k, g X * g X := Finset.sum_nonneg fun X _ => mul_self_nonneg _
  have hsq_zero : ∑ X ∈ L k, g X * g X = 0 := by nlinarith
  intro X
  by_cases hXc : X.card = k
  · have hXL : X ∈ L k := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXc⟩
    have h0 : g X * g X = 0 := by
      have hge := Finset.single_le_sum (f := fun Z => g Z * g Z) (fun Z _ => mul_self_nonneg _) hXL
      have hnn := mul_self_nonneg (g X)
      linarith
    exact mul_self_eq_zero.mp h0
  · exact hsupp X hXc

lemma exists_proj_of_submodule {α : Type} [Fintype α]
    (W : Submodule ℚ (α → ℚ)) :
    ∃ P : (α → ℚ) →ₗ[ℚ] W, ∀ w (hw : w ∈ W), P w = ⟨w, hw⟩ := by
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let e : (W × W') ≃ₗ[ℚ] (α → ℚ) := LinearEquiv.ofBijective (W.subtype.coprod W'.subtype)
    ⟨by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ h
        simp only [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.coe_subtype] at h
        have hx0 : x = 0 := by
          have hmem : x ∈ W ⊓ W' := ⟨hx, by
            have : x = -y := eq_neg_of_add_eq_zero_left h
            rw [this]; exact W'.neg_mem hy⟩
          rw [hcompl.inf_eq_bot] at hmem
          exact hmem
        have hy0 : y = 0 := by rw [hx0, zero_add] at h; exact h
        exact Prod.ext (Subtype.ext hx0) (Subtype.ext hy0),
      fun z => by
        have hz : z ∈ W ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  refine ⟨(LinearMap.fst ℚ W W').comp e.symm.toLinearMap, fun w hw => ?_⟩
  have he : e.symm w = (⟨w, hw⟩, 0) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change w = w + (0 : α → ℚ)
    exact (add_zero w).symm
  simp [he]

lemma mem_span_of_dual_vanish {α : Type} [Fintype α]
    (W : Submodule ℚ (α → ℚ)) (v : α → ℚ)
    (hdual : ∀ φ : (α → ℚ) →ₗ[ℚ] ℚ, (∀ w ∈ W, φ w = 0) → φ v = 0) :
    v ∈ W := by
  by_contra hv
  obtain ⟨P, hP⟩ := exists_proj_of_submodule W
  let projW' : (α → ℚ) →ₗ[ℚ] (α → ℚ) := LinearMap.id - W.subtype.comp P
  have hprojW : ∀ w ∈ W, projW' w = 0 := by
    intro w hw
    simp [projW', hP w hw]
  have hprojv_ne : projW' v ≠ 0 := by
    intro h0
    have h1 : v = (P v).1 := sub_eq_zero.mp h0
    exact hv (h1 ▸ (P v).2)
  have hex_i : ∃ i : α, projW' v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hprojv_ne (funext hall)
  obtain ⟨i, hi⟩ := hex_i
  let φ : (α → ℚ) →ₗ[ℚ] ℚ := (LinearMap.proj i).comp projW'
  have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by simp [φ, hprojW w hw]
  exact hi (hdual φ hφW)

lemma col_in_span_step (q k : Nat) (hk : 2 * k < q) (X : Finset (Fin (2 * q))) (hX : X.card = 2 * k) :
    ind q X ∈ Submodule.span ℚ { v : Match q → ℚ | ∃ Z : Finset (Fin (2 * q)), Z.card = 2 * k + 2 ∧ v = ind q Z } := by
  let W := Submodule.span ℚ { v : Match q → ℚ | ∃ Z : Finset (Fin (2 * q)), Z.card = 2 * k + 2 ∧ v = ind q Z }
  apply mem_span_of_dual_vanish W (ind q X)
  intro φ hφW
  let g : Finset (Fin (2 * q)) → ℚ := fun A => if A.card = 2 * k then φ (ind q A) else 0
  have hg0 : ∀ A, g A = 0 := by
    apply up_injective q (2 * k) hk g
    · intro A hne; simp [g, hne]
    · intro Y hY
      have h1 : ∑ u ∈ Y, g (Y.erase u) = ∑ u ∈ Y, φ (ind q (Y.erase u)) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hc : (Y.erase u).card = 2 * k := by rw [Finset.card_erase_of_mem hu, hY]; omega
        simp [g, hc]
      rw [h1, ← map_sum]
      have hsum_eq : (∑ u ∈ Y, ind q (Y.erase u)) = ∑ v ∈ Yᶜ, ind q (insert v Y) := by
        ext p; simp only [Finset.sum_apply]; exact odd_cut_identity q Y p
      rw [hsum_eq, map_sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hc : (insert v Y).card = 2 * k + 2 := by
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hv), hY]
      exact hφW _ (Submodule.subset_span ⟨insert v Y, hc, rfl⟩)
  have := hg0 X
  simpa [g, hX] using this

lemma span_middle_even (q : Nat) :
    Submodule.span ℚ (Set.range (ind q)) =
      Submodule.span ℚ { v : Match q → ℚ | ∃ X : Finset (Fin (2 * q)), X.card = 2 * (q / 2) ∧ v = ind q X } := by
  let r := 2 * (q / 2)
  let Wr := Submodule.span ℚ { v : Match q → ℚ | ∃ X : Finset (Fin (2 * q)), X.card = r ∧ v = ind q X }
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨X, rfl⟩
    have hdown : ∀ (d : Nat) (A : Finset (Fin (2 * q))), A.card + 2 * d = r → ind q A ∈ Wr := by
      intro d
      induction d with
      | zero =>
        intro A hA
        exact Submodule.subset_span ⟨A, by omega, rfl⟩
      | succ d ih =>
        intro A hA
        have hkeven : A.card % 2 = 0 := by omega
        let k := A.card / 2
        have hAk : A.card = 2 * k := by omega
        have hklt : 2 * k < q := by omega
        have hstep := col_in_span_step q k hklt A hAk
        have hsub : Submodule.span ℚ { v : Match q → ℚ | ∃ Z : Finset (Fin (2 * q)), Z.card = 2 * k + 2 ∧ v = ind q Z } ≤ Wr := by
          rw [Submodule.span_le]
          rintro _ ⟨Z, hZc, rfl⟩
          exact ih Z (by omega)
        exact hsub hstep
    by_cases hodd : X.card % 2 = 1
    · have h0 : ind q X = 0 := by
        ext p; dsimp only [ind, Pi.zero_apply]
        have hnot : ¬ respects q p X := fun hr => by have := respects_even_card q p X hr; omega
        simp [hnot]
      rw [h0]; exact Wr.zero_mem
    · by_cases hle : X.card ≤ r
      · exact hdown ((r - X.card) / 2) X (by omega)
      · have hcompl_eq : ind q X = ind q Xᶜ := by
          ext p; dsimp only [ind]; simp only [respects_compl]
        rw [hcompl_eq]
        have hc_card : Xᶜ.card = 2 * q - X.card := by rw [Finset.card_compl, Fintype.card_fin]
        have hc_le : Xᶜ.card ≤ r := by omega
        have hc_even : Xᶜ.card % 2 = 0 := by omega
        exact hdown ((r - Xᶜ.card) / 2) Xᶜ (by omega)
  · rw [Submodule.span_le]
    rintro _ ⟨X, _, rfl⟩
    exact Submodule.subset_span ⟨X, rfl⟩

lemma walsh_orthog (q : Nat) (A : Finset (Fin (2 * q))) :
    ∑ S : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (A ∩ S).card) =
      if A = ∅ then (2 : ℚ) ^ (2 * q) else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp only [Finset.empty_inter, Finset.card_empty, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hA, ↓reduceIte]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    let flip : Finset (Fin (2 * q)) → Finset (Fin (2 * q)) := fun S =>
      if a ∈ S then S.erase a else insert a S
    have hflip_inv : ∀ S, flip (flip S) = S := by
      intro S; dsimp only [flip]
      by_cases h : a ∈ S
      · simp [h, Finset.insert_erase h]
      · simp [h, Finset.erase_insert h]
    have hflip_neg : ∀ S, ((-1 : ℚ) ^ (A ∩ flip S).card) = - ((-1 : ℚ) ^ (A ∩ S).card) := by
      intro S; dsimp only [flip]
      by_cases h : a ∈ S
      · simp only [h, ↓reduceIte]
        have haI : a ∈ A ∩ S := Finset.mem_inter.mpr ⟨ha, h⟩
        have heq : A ∩ S.erase a = (A ∩ S).erase a := by ext x; simp [and_left_comm]
        rw [heq, Finset.card_erase_of_mem haI]
        have hpos : 1 ≤ (A ∩ S).card := Finset.card_pos.mpr ⟨a, haI⟩
        have h1 : (A ∩ S).card = (A ∩ S).card - 1 + 1 := by omega
        conv_rhs => rw [h1, pow_succ]
        ring
      · simp only [h, ↓reduceIte]
        have haI : a ∉ A ∩ S := fun hh => h (Finset.mem_inter.mp hh).2
        have heq : A ∩ insert a S = insert a (A ∩ S) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          by_cases hx : x = a
          · subst hx; simp [ha]
          · simp [hx]
        rw [heq, Finset.card_insert_of_notMem haI, pow_succ]
        ring
    have hsum_eq : ∑ S : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (A ∩ S).card) =
        ∑ S : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (A ∩ flip S).card) := by
      refine Finset.sum_bij (fun S _ => flip S) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun S _ => by rw [hflip_inv S])
      · intro S1 _ S2 _ heq; rw [← hflip_inv S1, ← hflip_inv S2, heq]
      · intro S _; exact ⟨flip S, Finset.mem_univ _, hflip_inv S⟩
    have hneg : ∑ S : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (A ∩ flip S).card) =
        - ∑ S : Finset (Fin (2 * q)), ((-1 : ℚ) ^ (A ∩ S).card) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun S _ => hflip_neg S
    linarith

lemma neg_one_pow_symmDiff_inter (q : Nat) (X Y S : Finset (Fin (2 * q))) :
    ((-1 : ℚ) ^ (X ∩ S).card) * ((-1 : ℚ) ^ (Y ∩ S).card) = ((-1 : ℚ) ^ ((symmDiff X Y) ∩ S).card) := by
  have hcard : (X ∩ S).card + (Y ∩ S).card = ((symmDiff X Y) ∩ S).card + 2 * (X ∩ Y ∩ S).card := by
    have h1 : (X ∩ S) ∪ (Y ∩ S) = ((symmDiff X Y) ∩ S) ∪ (X ∩ Y ∩ S) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
      tauto
    have hdisj : Disjoint ((symmDiff X Y) ∩ S) (X ∩ Y ∩ S) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_inter, Finset.mem_symmDiff] at h1 h2
      tauto
    have hu := Finset.card_union_add_card_inter (X ∩ S) (Y ∩ S)
    have hi : (X ∩ S) ∩ (Y ∩ S) = X ∩ Y ∩ S := by ext i; simp
    rw [h1, Finset.card_union_of_disjoint hdisj, hi] at hu
    omega
  rw [← pow_add, hcard, pow_add, pow_mul]
  norm_num

lemma walsh_involutive (q : Nat) (f : Finset (Fin (2 * q)) → ℚ) :
    walsh q (walsh q f) = ((2 : ℚ) ^ (2 * q)) • f := by
  ext X
  dsimp only [walsh, Pi.smul_apply, smul_eq_mul]
  calc ∑ S : Finset (Fin (2 * q)), (-1 : ℚ) ^ (S ∩ X).card * ∑ Y, (-1 : ℚ) ^ (Y ∩ S).card * f Y
      = ∑ Y : Finset (Fin (2 * q)), f Y * ∑ S, ((-1 : ℚ) ^ (X ∩ S).card * (-1 : ℚ) ^ (Y ∩ S).card) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.inter_comm S X]; ring
    _ = ∑ Y : Finset (Fin (2 * q)), f Y * (if symmDiff X Y = ∅ then (2 : ℚ) ^ (2 * q) else 0) := by
        refine Finset.sum_congr rfl fun Y _ => ?_
        congr 1
        rw [show (∑ S : Finset (Fin (2 * q)), (-1 : ℚ) ^ (X ∩ S).card * (-1 : ℚ) ^ (Y ∩ S).card) =
            ∑ S : Finset (Fin (2 * q)), (-1 : ℚ) ^ (symmDiff X Y ∩ S).card by
          refine Finset.sum_congr rfl fun S _ => neg_one_pow_symmDiff_inter q X Y S]
        exact walsh_orthog q (symmDiff X Y)
    _ = (2 : ℚ) ^ (2 * q) * f X := by
        have hsd : ∀ Y : Finset (Fin (2 * q)), (symmDiff X Y = ∅) ↔ Y = X := fun Y => by
          rw [← Finset.bot_eq_empty, symmDiff_eq_bot, eq_comm]
        simp_rw [hsd]
        simp [mul_comm]

lemma walsh_sgnInd (q : Nat) (p : Match q) (S : Finset (Fin (2 * q))) :
    walsh q (sgnInd q p) S = if transv q p S then (2 : ℚ) ^ q else 0 := by
  let Reps : Finset (Fin (2 * q)) := Finset.univ.filter (fun i => i < p.val i)
  have hdisj : Disjoint Reps (Reps.image p.val) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Reps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi1 hi2
    rcases hi2 with ⟨j, hj, rfl⟩
    rw [p.property.1] at hi1
    exact lt_asymm hj hi1
  have huniv : Reps ∪ Reps.image p.val = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Reps, Finset.mem_filter, true_and, Finset.mem_image]
    rcases lt_or_gt_of_ne (p.property.2 i).symm with hlt | hgt
    · left; exact hlt
    · right; exact ⟨p.val i, by rw [p.property.1]; exact hgt, p.property.1 i⟩
  have hReps_card : Reps.card = q := by
    have h1 := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ p.val.injective,
      Finset.card_univ, Fintype.card_fin] at h1
    omega
  let toSet : Finset (Fin (2 * q)) → Finset (Fin (2 * q)) := fun J => J ∪ J.image p.val
  have htoSet_disj : ∀ J ⊆ Reps, Disjoint J (J.image p.val) := fun J hJ =>
    Disjoint.mono hJ (Finset.image_subset_image hJ) hdisj
  have htoSet_card : ∀ J ⊆ Reps, (toSet J).card = 2 * J.card := fun J hJ => by
    dsimp only [toSet]
    rw [Finset.card_union_of_disjoint (htoSet_disj J hJ), Finset.card_image_of_injective _ p.val.injective]
    omega
  have htoSet_resp : ∀ J ⊆ Reps, respects q p (toSet J) := by
    intro J _ i
    simp only [toSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (hi | ⟨j, hj, rfl⟩)
      · right; exact ⟨i, hi, rfl⟩
      · left; rwa [p.property.1]
    · rintro (hpi | ⟨j, hj, hjeq⟩)
      · right; exact ⟨p.val i, hpi, p.property.1 i⟩
      · left; exact (p.val.injective hjeq) ▸ hj
  have hwalsh_sum : walsh q (sgnInd q p) S =
      ∑ J ∈ Reps.powerset, ((-1 : ℚ) ^ (toSet J ∩ S).card) * ((-1 : ℚ) ^ J.card) := by
    dsimp only [walsh, sgnInd, ind]
    rw [show (∑ X : Finset (Fin (2 * q)), (-1 : ℚ) ^ (X ∩ S).card * ((-1 : ℚ) ^ (X.card / 2) * if respects q p X then 1 else 0)) =
        ∑ X ∈ Finset.univ.filter (fun X => respects q p X), (-1 : ℚ) ^ (X ∩ S).card * (-1 : ℚ) ^ (X.card / 2) by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ => by split_ifs <;> ring]
    symm
    refine Finset.sum_bij (fun J _ => toSet J) ?_ ?_ ?_ ?_
    · intro J hJ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoSet_resp J (Finset.mem_powerset.mp hJ)⟩
    · intro J1 hJ1 J2 hJ2 heq
      have h1 : J1 = toSet J1 ∩ Reps := by
        ext i; simp only [toSet, Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hi; exact ⟨Or.inl hi, Finset.mem_powerset.mp hJ1 hi⟩
        · rintro ⟨hi | hip, hiR⟩
          · exact hi
          · exfalso
            have hiImg : i ∈ Reps.image p.val := Finset.image_subset_image (Finset.mem_powerset.mp hJ1) hip
            exact Finset.disjoint_left.mp hdisj hiR hiImg
      have h2 : J2 = toSet J2 ∩ Reps := by
        ext i; simp only [toSet, Finset.mem_inter, Finset.mem_union]
        constructor
        · intro hi; exact ⟨Or.inl hi, Finset.mem_powerset.mp hJ2 hi⟩
        · rintro ⟨hi | hip, hiR⟩
          · exact hi
          · exfalso
            have hiImg : i ∈ Reps.image p.val := Finset.image_subset_image (Finset.mem_powerset.mp hJ2) hip
            exact Finset.disjoint_left.mp hdisj hiR hiImg
      rw [h1, h2, heq]
    · intro X hX
      have hresp := (Finset.mem_filter.mp hX).2
      refine ⟨X ∩ Reps, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
      ext i
      simp only [toSet, Finset.mem_union, Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro (⟨hiX, _⟩ | ⟨j, ⟨hjX, _⟩, rfl⟩)
        · exact hiX
        · exact (hresp j).mp hjX
      · intro hiX
        have hiU : i ∈ Reps ∪ Reps.image p.val := by rw [huniv]; exact Finset.mem_univ i
        rcases Finset.mem_union.mp hiU with hiR | hiI
        · left; exact ⟨hiX, hiR⟩
        · rcases Finset.mem_image.mp hiI with ⟨j, hjR, rfl⟩
          right; exact ⟨j, ⟨(hresp j).mpr hiX, hjR⟩, rfl⟩
    · intro J hJ
      have hc := htoSet_card J (Finset.mem_powerset.mp hJ)
      rw [hc, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
  let fpair : Fin (2 * q) → ℚ := fun i =>
    - ((-1 : ℚ) ^ ((if i ∈ S then 1 else 0) + (if p.val i ∈ S then 1 else 0)))
  have hterm : ∀ J ∈ Reps.powerset,
      ((-1 : ℚ) ^ (toSet J ∩ S).card) * ((-1 : ℚ) ^ J.card) = ∏ i ∈ J, fpair i := by
    intro J hJ
    have hsub := Finset.mem_powerset.mp hJ
    have hdisjJ : Disjoint (J ∩ S) (J.image p.val ∩ S) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (htoSet_disj J hsub)
    have hU : toSet J ∩ S = (J ∩ S) ∪ (J.image p.val ∩ S) := by
      ext i; simp only [toSet, Finset.mem_inter, Finset.mem_union]; tauto
    have hc1 : (J ∩ S).card = ∑ i ∈ J, if i ∈ S then 1 else 0 := by
      rw [Finset.sum_boole]; simp [Finset.inter_comm, Finset.filter_mem_eq_inter]
    have hc2 : (J.image p.val ∩ S).card = ∑ i ∈ J, if p.val i ∈ S then 1 else 0 := by
      have hbi : (J.image p.val ∩ S).card = (J.filter (fun i => p.val i ∈ S)).card := by
        refine Finset.card_bij (fun x _ => p.val x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hx ⊢
          rcases hx.1 with ⟨j, hj, rfl⟩
          rw [p.property.1]; exact ⟨hj, hx.2⟩
        · intro x1 _ x2 _ h; exact p.val.injective h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image] at hj ⊢
          exact ⟨p.val j, ⟨⟨j, hj.1, rfl⟩, hj.2⟩, p.property.1 j⟩
      rw [hbi, Finset.sum_boole]; simp
    have htot_card : (toSet J ∩ S).card = ∑ i ∈ J, ((if i ∈ S then 1 else 0) + (if p.val i ∈ S then 1 else 0)) := by
      rw [hU, Finset.card_union_of_disjoint hdisjJ, hc1, hc2, Finset.sum_add_distrib]
    rw [htot_card, Finset.prod_eq_multiset_prod]
    have hprod_pow : ∀ (A : Finset (Fin (2 * q))) (a : Fin (2 * q) → Nat),
        ((-1 : ℚ) ^ (∑ i ∈ A, a i)) * ((-1 : ℚ) ^ A.card) =
          ∏ i ∈ A, (- ((-1 : ℚ) ^ (a i))) := by
      intro A a
      induction A using Finset.cons_induction with
      | empty => simp
      | cons x A hx ih =>
        rw [Finset.sum_cons, Finset.card_cons, Finset.prod_cons, pow_add, pow_succ, ← ih]
        ring
    rw [← Finset.prod_eq_multiset_prod]
    exact hprod_pow J _
  rw [hwalsh_sum, Finset.sum_congr rfl hterm]
  have hprod_sum : ∑ J ∈ Reps.powerset, ∏ i ∈ J, fpair i = ∏ i ∈ Reps, (1 + fpair i) := by
    rw [Finset.prod_congr rfl fun i _ => add_comm (1 : ℚ) (fpair i), Finset.prod_add]
    simp
  rw [hprod_sum]
  have hval : ∀ i : Fin (2 * q), 1 + fpair i = if (i ∈ S ↔ p.val i ∉ S) then 2 else 0 := by
    intro i; dsimp only [fpair]
    by_cases h1 : i ∈ S <;> by_cases h2 : p.val i ∈ S <;> simp [h1, h2] <;> norm_num
  by_cases htr : transv q p S
  · simp only [htr, ↓reduceIte]
    have h2 : ∀ i ∈ Reps, 1 + fpair i = (2 : ℚ) := fun i _ => by
      rw [hval i, ite_eq_left_iff.mpr (fun hn => absurd (htr i) hn)]
    rw [Finset.prod_congr rfl h2, Finset.prod_const, hReps_card]
  · simp only [htr, ↓reduceIte]
    have hex : ∃ i ∈ Reps, ¬ (i ∈ S ↔ p.val i ∉ S) := by
      obtain ⟨j, hj⟩ := not_forall.mp htr
      have hjU : j ∈ Reps ∪ Reps.image p.val := by rw [huniv]; exact Finset.mem_univ j
      rcases Finset.mem_union.mp hjU with hjR | hjI
      · exact ⟨j, hjR, hj⟩
      · rcases Finset.mem_image.mp hjI with ⟨i, hiR, rfl⟩
        refine ⟨i, hiR, fun h => hj ?_⟩
        rw [p.property.1]
        tauto
    obtain ⟨i0, hi0R, hi0not⟩ := hex
    exact Finset.prod_eq_zero hi0R (by rw [hval i0, ite_eq_right_iff.mpr (fun hp => absurd hp hi0not)])

lemma transv_card_eq (q : Nat) (p : Match q) (S : Finset (Fin (2 * q))) (htr : transv q p S) :
    S.card = q := by
  have hbi : S.card = Sᶜ.card := by
    refine Finset.card_bij (fun i _ => p.val i) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_compl.mpr ((htr i).mp hi)
    · intro i1 _ i2 _ h; exact p.val.injective h
    · intro j hj
      exact ⟨p.val j, (htr (p.val j)).mpr (by rw [p.property.1]; exact Finset.mem_compl.mp hj), p.property.1 j⟩
  have hle : S.card ≤ 2 * q := by simpa using Finset.card_le_univ S
  have hsum : S.card + Sᶜ.card = 2 * q := by rw [Finset.card_compl, Fintype.card_fin]; omega
  omega

lemma transv_compl (q : Nat) (p : Match q) (S : Finset (Fin (2 * q))) :
    transv q p Sᶜ ↔ transv q p S := by
  simp only [transv, Finset.mem_compl, not_not]
  constructor <;> intro h i <;> have := h i <;> tauto

lemma gram_formula (q : Nat) (S T : Finset (Fin (2 * q))) (hS : S.card = q) (hT : T.card = q) :
    (Finset.univ.filter (fun p : Match q => transv q p S ∧ transv q p T)).card =
      (S ∩ T).card.factorial * (q - (S ∩ T).card).factorial := by
  set A := S ∩ T
  set B := Sᶜ ∩ Tᶜ
  set C := S \ T
  set D := T \ S
  have hAC : A.card + C.card = q := by
    have h1 : A.card + C.card = S.card := Finset.card_inter_add_card_sdiff S T
    omega
  have hAD : A.card + D.card = q := by
    have h1 : (T ∩ S).card + D.card = T.card := Finset.card_inter_add_card_sdiff T S
    rw [Finset.inter_comm] at h1
    change A.card + D.card = T.card at h1
    omega
  have hU_card : (S ∪ T).card = 2 * q - A.card := by
    have h1 : (S ∪ T).card + A.card = S.card + T.card := Finset.card_union_add_card_inter S T
    omega
  have hB_eq : B = (S ∪ T)ᶜ := by ext i; simp [B]
  have hB_card : B.card = A.card := by
    rw [hB_eq, Finset.card_compl, Fintype.card_fin, hU_card]
    have : A.card ≤ q := by omega
    omega
  have hC_card : C.card = q - A.card := by omega
  have hD_card : D.card = q - A.card := by omega
  let eMatch : { p : Match q // transv q p S ∧ transv q p T } ≃ ({ x // x ∈ A } ≃ { x // x ∈ B }) × ({ x // x ∈ C } ≃ { x // x ∈ D }) :=
    { toFun := fun ⟨p, hpS, hpT⟩ =>
        ( { toFun := fun ⟨x, hx⟩ => ⟨p.val x, by
              simp only [A, B, Finset.mem_inter, Finset.mem_compl] at hx ⊢
              exact ⟨(hpS x).mp hx.1, (hpT x).mp hx.2⟩⟩
            invFun := fun ⟨y, hy⟩ => ⟨p.val y, by
              simp only [A, B, Finset.mem_inter, Finset.mem_compl] at hy ⊢
              exact ⟨(hpS (p.val y)).mpr (by rw [p.property.1]; exact hy.1),
                     (hpT (p.val y)).mpr (by rw [p.property.1]; exact hy.2)⟩⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (p.property.1 x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (p.property.1 y) },
          { toFun := fun ⟨x, hx⟩ => ⟨p.val x, by
              simp only [C, D, Finset.mem_sdiff] at hx ⊢
              exact ⟨by by_contra hnot; exact hx.2 ((hpT x).mpr hnot), (hpS x).mp hx.1⟩⟩
            invFun := fun ⟨y, hy⟩ => ⟨p.val y, by
              simp only [C, D, Finset.mem_sdiff] at hy ⊢
              exact ⟨(hpS (p.val y)).mpr (by rw [p.property.1]; exact hy.2), (hpT y).mp hy.1⟩⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (p.property.1 x)
            right_inv := fun ⟨y, _⟩ => Subtype.ext (p.property.1 y) } )
      invFun := fun ⟨eAB, eCD⟩ =>
        let f : Fin (2 * q) → Fin (2 * q) := fun x =>
          if hA : x ∈ A then (eAB ⟨x, hA⟩).1
          else if hB : x ∈ B then (eAB.symm ⟨x, hB⟩).1
          else if hC : x ∈ C then (eCD ⟨x, hC⟩).1
          else (eCD.symm ⟨x, by
            simp only [A, B, C, D, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hA hB hC ⊢
            tauto⟩).1
        have hf_inv : ∀ x, f (f x) = x := by
          intro x
          by_cases hA : x ∈ A
          · have hfx : f x = (eAB ⟨x, hA⟩).1 := by simp [f, hA]
            have hfxB : f x ∈ B := hfx ▸ (eAB ⟨x, hA⟩).2
            have hnotA : f x ∉ A := by
              simp only [A, B, Finset.mem_inter, Finset.mem_compl] at hfxB ⊢; tauto
            simp only [f, hnotA, hfxB, ↓reduceDIte]
            have : (⟨f x, hfxB⟩ : { y // y ∈ B }) = eAB ⟨x, hA⟩ := Subtype.ext hfx
            rw [this, Equiv.symm_apply_apply]
          · by_cases hB : x ∈ B
            · have hfx : f x = (eAB.symm ⟨x, hB⟩).1 := by simp [f, hA, hB]
              have hfxA : f x ∈ A := hfx ▸ (eAB.symm ⟨x, hB⟩).2
              simp only [f, hfxA, ↓reduceDIte]
              have : (⟨f x, hfxA⟩ : { y // y ∈ A }) = eAB.symm ⟨x, hB⟩ := Subtype.ext hfx
              rw [this, Equiv.apply_symm_apply]
            · by_cases hC : x ∈ C
              · have hfx : f x = (eCD ⟨x, hC⟩).1 := by simp [f, hA, hB, hC]
                have hfxD : f x ∈ D := hfx ▸ (eCD ⟨x, hC⟩).2
                have hnotA : f x ∉ A := by simp only [A, D, Finset.mem_inter, Finset.mem_sdiff] at hfxD ⊢; tauto
                have hnotB : f x ∉ B := by simp only [B, D, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hfxD ⊢; tauto
                have hnotC : f x ∉ C := by simp only [C, D, Finset.mem_sdiff] at hfxD ⊢; tauto
                simp only [f, hnotA, hnotB, hnotC, ↓reduceDIte]
                have : (⟨f x, hfxD⟩ : { y // y ∈ D }) = eCD ⟨x, hC⟩ := Subtype.ext hfx
                rw [this, Equiv.symm_apply_apply]
              · have hD : x ∈ D := by
                  simp only [A, B, C, D, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hA hB hC ⊢; tauto
                have hfx : f x = (eCD.symm ⟨x, hD⟩).1 := by simp [f, hA, hB, hC]
                have hfxC : f x ∈ C := hfx ▸ (eCD.symm ⟨x, hD⟩).2
                have hnotA : f x ∉ A := by simp only [A, C, Finset.mem_inter, Finset.mem_sdiff] at hfxC ⊢; tauto
                have hnotB : f x ∉ B := by simp only [B, C, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hfxC ⊢; tauto
                simp only [f, hnotA, hnotB, hfxC, ↓reduceDIte]
                have : (⟨f x, hfxC⟩ : { y // y ∈ C }) = eCD.symm ⟨x, hD⟩ := Subtype.ext hfx
                rw [this, Equiv.apply_symm_apply]
        have hf_ne : ∀ x, f x ≠ x := by
          intro x heq
          by_cases hA : x ∈ A
          · have hB : x ∈ B := heq ▸ (by simp only [f, hA, ↓reduceDIte]; exact (eAB ⟨x, hA⟩).2)
            simp only [A, B, Finset.mem_inter, Finset.mem_compl] at hA hB; tauto
          · by_cases hB : x ∈ B
            · have hA' : x ∈ A := heq ▸ (by simp only [f, hA, hB, ↓reduceDIte]; exact (eAB.symm ⟨x, hB⟩).2)
              exact hA hA'
            · by_cases hC : x ∈ C
              · have hD : x ∈ D := heq ▸ (by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD ⟨x, hC⟩).2)
                simp only [C, D, Finset.mem_sdiff] at hC hD; tauto
              · have hC' : x ∈ C := heq ▸ (by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD.symm _).2)
                exact hC hC'
        have hf_S : ∀ x, x ∈ S ↔ f x ∉ S := by
          intro x
          by_cases hA : x ∈ A
          · have hxS : x ∈ S := (Finset.mem_inter.mp hA).1
            have hfxB : f x ∈ B := by simp only [f, hA, ↓reduceDIte]; exact (eAB ⟨x, hA⟩).2
            have hfxS : f x ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp hfxB).1
            simp [hxS, hfxS]
          · by_cases hB : x ∈ B
            · have hxS : x ∉ S := Finset.mem_compl.mp (Finset.mem_inter.mp hB).1
              have hfxA : f x ∈ A := by simp only [f, hA, hB, ↓reduceDIte]; exact (eAB.symm ⟨x, hB⟩).2
              have hfxS : f x ∈ S := (Finset.mem_inter.mp hfxA).1
              simp [hxS, hfxS]
            · by_cases hC : x ∈ C
              · have hxS : x ∈ S := (Finset.mem_sdiff.mp hC).1
                have hfxD : f x ∈ D := by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD ⟨x, hC⟩).2
                have hfxS : f x ∉ S := (Finset.mem_sdiff.mp hfxD).2
                simp [hxS, hfxS]
              · have hD : x ∈ D := by
                  simp only [A, B, C, D, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hA hB hC ⊢; tauto
                have hxS : x ∉ S := (Finset.mem_sdiff.mp hD).2
                have hfxC : f x ∈ C := by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD.symm _).2
                have hfxS : f x ∈ S := (Finset.mem_sdiff.mp hfxC).1
                simp [hxS, hfxS]
        have hf_T : ∀ x, x ∈ T ↔ f x ∉ T := by
          intro x
          by_cases hA : x ∈ A
          · have hxT : x ∈ T := (Finset.mem_inter.mp hA).2
            have hfxB : f x ∈ B := by simp only [f, hA, ↓reduceDIte]; exact (eAB ⟨x, hA⟩).2
            have hfxT : f x ∉ T := Finset.mem_compl.mp (Finset.mem_inter.mp hfxB).2
            simp [hxT, hfxT]
          · by_cases hB : x ∈ B
            · have hxT : x ∉ T := Finset.mem_compl.mp (Finset.mem_inter.mp hB).2
              have hfxA : f x ∈ A := by simp only [f, hA, hB, ↓reduceDIte]; exact (eAB.symm ⟨x, hB⟩).2
              have hfxT : f x ∈ T := (Finset.mem_inter.mp hfxA).2
              simp [hxT, hfxT]
            · by_cases hC : x ∈ C
              · have hxT : x ∉ T := (Finset.mem_sdiff.mp hC).2
                have hfxD : f x ∈ D := by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD ⟨x, hC⟩).2
                have hfxT : f x ∈ T := (Finset.mem_sdiff.mp hfxD).1
                simp [hxT, hfxT]
              · have hD : x ∈ D := by
                  simp only [A, B, C, D, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hA hB hC ⊢; tauto
                have hxT : x ∈ T := (Finset.mem_sdiff.mp hD).1
                have hfxC : f x ∈ C := by simp only [f, hA, hB, hC, ↓reduceDIte]; exact (eCD.symm _).2
                have hfxT : f x ∉ T := (Finset.mem_sdiff.mp hfxC).2
                simp [hxT, hfxT]
        ⟨⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv, hf_ne⟩, hf_S, hf_T⟩
      left_inv := fun ⟨p, hpS, hpT⟩ => by
        apply Subtype.ext; apply Subtype.ext; ext x
        dsimp only [Equiv.coe_fn_mk]
        by_cases hA : x ∈ A
        · simp [hA]
        · by_cases hB : x ∈ B
          · simp [hA, hB]
          · by_cases hC : x ∈ C
            · simp [hA, hB, hC]
            · simp [hA, hB, hC]
      right_inv := fun ⟨eAB, eCD⟩ => by
        ext ⟨x, hx⟩
        · simp [hx]
        · have hnotA : x ∉ A := by simp only [A, C, Finset.mem_inter, Finset.mem_sdiff] at hx ⊢; tauto
          have hnotB : x ∉ B := by simp only [B, C, Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff] at hx ⊢; tauto
          simp [hnotA, hnotB, hx] }
  have hcard_filt : (Finset.univ.filter (fun p : Match q => transv q p S ∧ transv q p T)).card =
      Fintype.card { p : Match q // transv q p S ∧ transv q p T } := by
    rw [Fintype.card_subtype]
  rw [hcard_filt, Fintype.card_congr eMatch, Fintype.card_prod]
  have h1 : Fintype.card ({ x // x ∈ A } ≃ { x // x ∈ B }) = A.card.factorial := by
    have eB : { x // x ∈ A } ≃ { x // x ∈ B } := Fintype.equivOfCardEq (by simp [hB_card])
    have eP : ({ x // x ∈ A } ≃ { x // x ∈ B }) ≃ Equiv.Perm { x // x ∈ A } :=
      { toFun := fun g => g.trans eB.symm
        invFun := fun g => g.trans eB
        left_inv := fun g => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Fintype.card_congr eP, Fintype.card_perm, Fintype.card_coe]
  have h2 : Fintype.card ({ x // x ∈ C } ≃ { x // x ∈ D }) = (q - A.card).factorial := by
    have eD : { x // x ∈ C } ≃ { x // x ∈ D } := Fintype.equivOfCardEq (by simp [hC_card, hD_card])
    have eP : ({ x // x ∈ C } ≃ { x // x ∈ D }) ≃ Equiv.Perm { x // x ∈ C } :=
      { toFun := fun g => g.trans eD.symm
        invFun := fun g => g.trans eD
        left_inv := fun g => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Fintype.card_congr eP, Fintype.card_perm, Fintype.card_coe, hC_card]
  rw [h1, h2]

noncomputable def polyInt (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j / ((j + 1 : Nat) : ℝ)

lemma polyInt_eq_sum (P : Polynomial ℝ) (N : Nat) (hN : P.natDegree < N) :
    polyInt P = ∑ j ∈ Finset.range N, P.coeff j / ((j + 1 : Nat) : ℝ) := by
  dsimp only [polyInt]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
  have hlt : P.natDegree < j := by simp only [Finset.mem_range] at hnot; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_div]

lemma polyInt_add (P Q : Polynomial ℝ) : polyInt (P + Q) = polyInt P + polyInt Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hPQ : (P + Q).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_add_le P Q) (by omega)
  rw [polyInt_eq_sum (P + Q) N hPQ, polyInt_eq_sum P N (by omega), polyInt_eq_sum Q N (by omega),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_add, add_div]

lemma polyInt_smul (a : ℝ) (P : Polynomial ℝ) : polyInt (a • P) = a * polyInt P := by
  let N := P.natDegree + 1
  have haP : (a • P).natDegree < N := lt_of_le_of_lt (Polynomial.natDegree_smul_le a P) (by omega)
  rw [polyInt_eq_sum (a • P) N haP, polyInt_eq_sum P N (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Polynomial.coeff_smul, smul_eq_mul, mul_div_assoc]

lemma polyInt_sub (P Q : Polynomial ℝ) : polyInt (P - Q) = polyInt P - polyInt Q := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q, polyInt_add, polyInt_smul]; ring

lemma polyInt_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [polyInt]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, polyInt_add, ih]

lemma polyInt_deriv (P : Polynomial ℝ) :
    polyInt (Polynomial.derivative P) = P.eval 1 - P.eval 0 := by
  have hdeg : (Polynomial.derivative P).natDegree < P.natDegree + 1 := by
    have := Polynomial.natDegree_derivative_le P; omega
  rw [polyInt_eq_sum (Polynomial.derivative P) (P.natDegree + 1) hdeg]
  have h1 : ∑ j ∈ Finset.range (P.natDegree + 1), (Polynomial.derivative P).coeff j / ((j + 1 : Nat) : ℝ) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff (j + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_derivative]
    have hne : ((j + 1 : Nat) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [h1, Finset.sum_range_succ, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), add_zero]
  have hev1 : P.eval 1 = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [hev1, ← Polynomial.coeff_zero_eq_eval_zero, Finset.sum_range_succ']
  ring

lemma beta_poly (k m : Nat) :
    polyInt ((Polynomial.X : Polynomial ℝ) ^ k * (1 - Polynomial.X) ^ m) =
      ((k.factorial * m.factorial : Nat) : ℝ) / (((k + m + 1).factorial : Nat) : ℝ) := by
  have hd_X : ∀ n : Nat, Polynomial.derivative ((Polynomial.X : Polynomial ℝ) ^ (n + 1)) =
      ((n + 1 : Nat) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.derivative_mul, ih, Polynomial.derivative_X, mul_one,
        smul_mul_assoc, ← pow_succ]
      have hcast : ((n + 1 + 1 : Nat) : ℝ) = ((n + 1 : Nat) : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_smul, one_smul]
  have hd_sub : ∀ n : Nat, Polynomial.derivative ((1 - Polynomial.X : Polynomial ℝ) ^ (n + 1)) =
      - (((n + 1 : Nat) : ℝ) • (1 - Polynomial.X : Polynomial ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Polynomial.derivative_mul, ih, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X]
      have h1 : (1 - Polynomial.X : Polynomial ℝ) ^ (n + 1) = (1 - Polynomial.X) ^ n * (1 - Polynomial.X) := pow_succ _ _
      rw [h1, neg_mul, smul_mul_assoc]
      ext j
      simp only [Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_smul, Polynomial.coeff_mul,
        Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_zero, zero_sub, mul_neg, mul_one,
        smul_eq_mul, neg_add_rev]
      push_cast; ring
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.add_zero, Nat.cast_mul, Nat.cast_one]
    have hdeg : ((Polynomial.X : Polynomial ℝ) ^ k).natDegree < k + 1 := by simp
    rw [polyInt_eq_sum _ (k + 1) hdeg]
    have hsum : ∑ j ∈ Finset.range (k + 1), ((Polynomial.X : Polynomial ℝ) ^ k).coeff j / ((j + 1 : Nat) : ℝ) =
        1 / ((k + 1 : Nat) : ℝ) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; rw [Polynomial.coeff_X_pow, if_neg hj, zero_div]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
    rw [hsum, Nat.factorial_succ, Nat.cast_mul]
    have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
    field_simp
  | succ m ih =>
    let Q : Polynomial ℝ := (1 / ((k + 1 : Nat) : ℝ)) •
      ((Polynomial.X : Polynomial ℝ) ^ (k + 1) * (1 - Polynomial.X) ^ (m + 1))
    have hderiv : Polynomial.derivative Q =
        (Polynomial.X : Polynomial ℝ) ^ k * (1 - Polynomial.X) ^ (m + 1) -
        (((m + 1 : Nat) : ℝ) / ((k + 1 : Nat) : ℝ)) •
          ((Polynomial.X : Polynomial ℝ) ^ (k + 1) * (1 - Polynomial.X) ^ m) := by
      dsimp only [Q]
      rw [Polynomial.derivative_smul, Polynomial.derivative_mul, hd_X k, hd_sub m]
      have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
      ext j
      simp only [Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
        smul_mul_assoc, mul_neg, mul_smul_comm, smul_eq_mul]
      field_simp
      ring
    have hQ0 : Q.eval 0 = 0 := by simp [Q]
    have hQ1 : Q.eval 1 = 0 := by simp [Q]
    have h0 : polyInt (Polynomial.derivative Q) = 0 := by rw [polyInt_deriv, hQ1, hQ0, sub_self]
    rw [hderiv, polyInt_sub, polyInt_smul] at h0
    have hstep : polyInt ((Polynomial.X : Polynomial ℝ) ^ k * (1 - Polynomial.X) ^ (m + 1)) =
        (((m + 1 : Nat) : ℝ) / ((k + 1 : Nat) : ℝ)) *
          polyInt ((Polynomial.X : Polynomial ℝ) ^ (k + 1) * (1 - Polynomial.X) ^ m) := by linarith
    rw [hstep, ih (k + 1)]
    have h1 : k + 1 + m + 1 = k + (m + 1) + 1 := by omega
    rw [h1]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hden : ((k + (m + 1) + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

lemma polyInt_pos_of_nonneg (P : Polynomial ℝ)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x)
    (hpos : 0 < P.eval (1 / 4)) :
    0 < polyInt P := by
  have hpow_step : ∀ (j : Nat) (u v : ℝ), 0 ≤ u → u ≤ v →
      ((j + 1 : Nat) : ℝ) * (v - u) * u ^ j ≤ v ^ (j + 1) - u ^ (j + 1) ∧
      v ^ (j + 1) - u ^ (j + 1) ≤ ((j + 1 : Nat) : ℝ) * (v - u) * v ^ j := by
    intro j
    induction j with
    | zero => intro u v _ _; simp
    | succ j ih =>
      intro u v hu huv
      have hv : 0 ≤ v := le_trans hu huv
      have ⟨hlo, hhi⟩ := ih u v hu huv
      have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
      have hpow_le : u ^ (j + 1) ≤ v ^ (j + 1) := pow_le_pow_left₀ hu huv _
      have hdiff1 : v ^ (j + 2) - u ^ (j + 2) = v * (v ^ (j + 1) - u ^ (j + 1)) + (v - u) * u ^ (j + 1) := by ring
      have hdiff2 : v ^ (j + 2) - u ^ (j + 2) = u * (v ^ (j + 1) - u ^ (j + 1)) + (v - u) * v ^ (j + 1) := by ring
      have hlo1 : ((j + 1 : Nat) : ℝ) * (v - u) * u ^ (j + 1) ≤ v * (v ^ (j + 1) - u ^ (j + 1)) := by
        calc ((j + 1 : Nat) : ℝ) * (v - u) * u ^ (j + 1)
            = u * (((j + 1 : Nat) : ℝ) * (v - u) * u ^ j) := by ring
          _ ≤ u * (v ^ (j + 1) - u ^ (j + 1)) := mul_le_mul_of_nonneg_left hlo hu
          _ ≤ v * (v ^ (j + 1) - u ^ (j + 1)) := mul_le_mul_of_nonneg_right huv (by linarith)
      have hhi1 : u * (v ^ (j + 1) - u ^ (j + 1)) ≤ ((j + 1 : Nat) : ℝ) * (v - u) * v ^ (j + 1) := by
        calc u * (v ^ (j + 1) - u ^ (j + 1))
            ≤ v * (v ^ (j + 1) - u ^ (j + 1)) := mul_le_mul_of_nonneg_right huv (by linarith)
          _ ≤ v * (((j + 1 : Nat) : ℝ) * (v - u) * v ^ j) := mul_le_mul_of_nonneg_left hhi hv
          _ = ((j + 1 : Nat) : ℝ) * (v - u) * v ^ (j + 1) := by ring
      constructor
      · rw [hdiff1]; push_cast at hlo1 ⊢; linarith
      · rw [hdiff2]; push_cast at hhi1 ⊢; linarith
  have hriem_pow : ∀ (j N : Nat), 0 < N →
      |(1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) - 1 / ((j + 1 : Nat) : ℝ)| ≤ 1 / (N : ℝ) := by
    intro j N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hjpos : (0 : ℝ) < ((j + 1 : Nat) : ℝ) := by positivity
    have hlo_sum : ((j + 1 : Nat) : ℝ) * (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) ≤ 1 := by
      rw [Finset.mul_sum]
      have hle : ∑ r ∈ Finset.range N, ((j + 1 : Nat) : ℝ) * (1 / (N : ℝ)) * ((r : ℝ) / (N : ℝ)) ^ j ≤
          ∑ r ∈ Finset.range N, ((((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ (j + 1) - ((r : ℝ) / (N : ℝ)) ^ (j + 1)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hstep := (hpow_step j ((r : ℝ) / (N : ℝ)) (((r + 1 : Nat) : ℝ) / (N : ℝ))
          (by positivity) (by gcongr; push_cast; linarith)).1
        have hsub : ((r + 1 : Nat) : ℝ) / (N : ℝ) - (r : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp; ring
        rwa [hsub] at hstep
      have htel : ∑ r ∈ Finset.range N, ((((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ (j + 1) - ((r : ℝ) / (N : ℝ)) ^ (j + 1)) = 1 := by
        rw [Finset.sum_range_sub (fun r => ((r : ℝ) / (N : ℝ)) ^ (j + 1)) N]
        simp [div_self hNpos.ne']
      linarith
    have hhi_sum : 1 ≤ ((j + 1 : Nat) : ℝ) * (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, (((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ j) := by
      rw [Finset.mul_sum]
      have hge : ∑ r ∈ Finset.range N, ((((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ (j + 1) - ((r : ℝ) / (N : ℝ)) ^ (j + 1)) ≤
          ∑ r ∈ Finset.range N, ((j + 1 : Nat) : ℝ) * (1 / (N : ℝ)) * (((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ j := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hstep := (hpow_step j ((r : ℝ) / (N : ℝ)) (((r + 1 : Nat) : ℝ) / (N : ℝ))
          (by positivity) (by gcongr; push_cast; linarith)).2
        have hsub : ((r + 1 : Nat) : ℝ) / (N : ℝ) - (r : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
          push_cast; field_simp; ring
        rwa [hsub] at hstep
      have htel : ∑ r ∈ Finset.range N, ((((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ (j + 1) - ((r : ℝ) / (N : ℝ)) ^ (j + 1)) = 1 := by
        rw [Finset.sum_range_sub (fun r => ((r : ℝ) / (N : ℝ)) ^ (j + 1)) N]
        simp [div_self hNpos.ne']
      linarith
    have hshift : ∑ r ∈ Finset.range N, (((r + 1 : Nat) : ℝ) / (N : ℝ)) ^ j =
        (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) + (1 - (0 : ℝ) ^ j) := by
      have h1 := Finset.sum_range_sub (fun r => ((r : ℝ) / (N : ℝ)) ^ j) N
      rw [Finset.sum_sub_distrib] at h1
      simp only [Nat.cast_zero, zero_div, div_self hNpos.ne', one_pow] at h1
      linarith
    have h0j : (0 : ℝ) ≤ (0 : ℝ) ^ j := pow_nonneg le_rfl j
    have hS_le : (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) ≤ 1 / ((j + 1 : Nat) : ℝ) := by
      rw [le_div_iff₀ hjpos]; linarith
    have hS_ge : 1 / ((j + 1 : Nat) : ℝ) ≤ (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) + 1 / (N : ℝ) := by
      rw [div_le_iff₀ hjpos]
      have h1 : ((j + 1 : Nat) : ℝ) * (1 / (N : ℝ)) * ((∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) + 1) ≥ 1 := by
        have : (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) + (1 - (0 : ℝ) ^ j) ≤
            (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) + 1 := by linarith
        nlinarith [mul_nonneg hjpos.le (one_div_nonneg.mpr hNpos.le)]
      nlinarith
    rw [abs_le]; constructor <;> linarith
  have hpow_lip : ∀ (j : Nat) (x y : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      |x ^ j - y ^ j| ≤ (j : ℝ) * |x - y| := by
    intro j
    induction j with
    | zero => intro x y _ _; simp
    | succ j ih =>
      intro x y hx hy
      have h1 : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
      rw [h1]
      have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hy1 : |y ^ j| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hy.1 j)]
        exact pow_le_one₀ hy.1 hy.2
      calc |x * (x ^ j - y ^ j) + (x - y) * y ^ j|
          ≤ |x * (x ^ j - y ^ j)| + |(x - y) * y ^ j| := abs_add_le _ _
        _ = |x| * |x ^ j - y ^ j| + |x - y| * |y ^ j| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ((j : ℝ) * |x - y|) + |x - y| * 1 := by
            have hih := ih x y hx hy
            have hnn1 : 0 ≤ |x ^ j - y ^ j| := abs_nonneg _
            have hnn2 : 0 ≤ |x - y| := abs_nonneg _
            gcongr
        _ = ((j + 1 : Nat) : ℝ) * |x - y| := by push_cast; ring
  let C : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|
  let L : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (j : ℝ)
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hP_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - P.eval (1 / 4)| ≤ L * |x - 1 / 4| := by
    intro x hx
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j * x ^ j - P.coeff j * (1 / 4) ^ j)|
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * x ^ j - P.coeff j * (1 / 4) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * ((j : ℝ) * |x - 1 / 4|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_left (hpow_lip j x (1 / 4) hx ⟨by norm_num, by norm_num⟩) (abs_nonneg _)
      _ = L * |x - 1 / 4| := by
          dsimp only [L]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  let δ : ℝ := min (1 / 4) (P.eval (1 / 4) / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hpos (by linarith))
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lip : L * δ ≤ P.eval (1 / 4) / 2 := by
    have h1 : δ ≤ P.eval (1 / 4) / (2 * (L + 1)) := min_le_right _ _
    have h2 : (L + 1) * δ ≤ P.eval (1 / 4) / 2 := by
      have hposL : (0 : ℝ) < 2 * (L + 1) := by linarith
      have := (le_div_iff₀ hposL).mp h1
      linarith
    nlinarith
  have hP_ge : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 4 + δ → P.eval (1 / 4) / 2 ≤ P.eval x := by
    intro x hx1 hx2
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlip := hP_lip x hxIcc
    have habs : |x - 1 / 4| ≤ δ := by rw [abs_of_nonneg (by linarith)]; linarith
    have h1 : |P.eval x - P.eval (1 / 4)| ≤ P.eval (1 / 4) / 2 := by
      calc |P.eval x - P.eval (1 / 4)| ≤ L * |x - 1 / 4| := hlip
        _ ≤ L * δ := mul_le_mul_of_nonneg_left habs hL_nn
        _ ≤ P.eval (1 / 4) / 2 := hδ_lip
    linarith [(abs_le.mp h1).1]
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((C + 1) / (δ * (P.eval (1 / 4) / 2))))
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    exact_mod_cast this.le
  let N : Nat := 4 * K
  have hN_pos : 0 < N := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hR_err : |(1 / (N : ℝ)) * (∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ))) - polyInt P| ≤ C / (N : ℝ) := by
    have hR_eq : (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ))) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * ((1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j)) := by
      simp_rw [Polynomial.eval_eq_sum_range]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hR_eq]
    dsimp only [polyInt]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range (P.natDegree + 1),
            (P.coeff j * ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) - P.coeff j / ((j + 1 : Nat) : ℝ))|
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1),
            |P.coeff j * ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) - P.coeff j / ((j + 1 : Nat) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (1 / (N : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hfac : P.coeff j * ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) - P.coeff j / ((j + 1 : Nat) : ℝ) =
              P.coeff j * ((1 / (N : ℝ)) * (∑ r ∈ Finset.range N, ((r : ℝ) / (N : ℝ)) ^ j) - 1 / ((j + 1 : Nat) : ℝ)) := by ring
          rw [hfac, abs_mul]
          exact mul_le_mul_of_nonneg_left (hriem_pow j N hN_pos) (abs_nonneg _)
      _ = C / (N : ℝ) := by dsimp only [C]; rw [← Finset.sum_mul, mul_one_div]
  let M : Nat := Nat.floor (δ * (N : ℝ))
  let Good : Finset Nat := Finset.Ico K (K + M + 1)
  have hM_le : (M : ℝ) ≤ δ * (N : ℝ) := Nat.floor_le (by positivity)
  have hM_gt : δ * (N : ℝ) < ((M + 1 : Nat) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (δ * (N : ℝ))
  have hGood_sub : Good ⊆ Finset.range N := by
    intro r hr
    simp only [Good, Finset.mem_Ico, Finset.mem_range] at hr ⊢
    have hM_lt : (M : ℝ) ≤ (K : ℝ) := by
      have : δ * (N : ℝ) ≤ (1 / 4) * (4 * (K : ℝ)) := by
        have hNcast : (N : ℝ) = 4 * (K : ℝ) := by dsimp only [N]; push_cast; ring
        rw [hNcast]; nlinarith
      linarith
    have hM_nat : M ≤ K := by exact_mod_cast hM_lt
    omega
  have hR_ge : δ * (P.eval (1 / 4) / 2) ≤ (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ))) := by
    have hsub : ∑ r ∈ Good, P.eval ((r : ℝ) / (N : ℝ)) ≤ ∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hGood_sub fun r hr _ => ?_
      have hrlt : r < N := Finset.mem_range.mp hr
      exact hnn _ ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast hrlt.le)⟩
    have hgood_lb : ∑ r ∈ Good, (P.eval (1 / 4) / 2) ≤ ∑ r ∈ Good, P.eval ((r : ℝ) / (N : ℝ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      simp only [Good, Finset.mem_Ico] at hr
      have hNcast : (N : ℝ) = 4 * (K : ℝ) := by dsimp only [N]; push_cast; ring
      have hx1 : (1 / 4 : ℝ) ≤ (r : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_real, hNcast]
        have : (K : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
        linarith
      have hx2 : (r : ℝ) / (N : ℝ) ≤ 1 / 4 + δ := by
        rw [div_le_iff₀ hN_real]
        have hrle : (r : ℝ) ≤ (K : ℝ) + (M : ℝ) := by exact_mod_cast (show r ≤ K + M by omega)
        have h1 : (1 / 4 + δ) * (N : ℝ) = (K : ℝ) + δ * (N : ℝ) := by rw [hNcast]; ring
        linarith
      exact hP_ge _ hx1 hx2
    have hcard_good : Good.card = M + 1 := by simp [Good]; omega
    rw [Finset.sum_const, hcard_good, nsmul_eq_mul] at hgood_lb
    have hmul_le : ((M + 1 : Nat) : ℝ) * (P.eval (1 / 4) / 2) ≤ ∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ)) :=
      le_trans hgood_lb hsub
    have h1 : (δ * (N : ℝ)) * (P.eval (1 / 4) / 2) ≤ ∑ r ∈ Finset.range N, P.eval ((r : ℝ) / (N : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hM_gt.le (by linarith)) hmul_le
    have h2 : δ * (P.eval (1 / 4) / 2) = (1 / (N : ℝ)) * ((δ * (N : ℝ)) * (P.eval (1 / 4) / 2)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hN_real.le)
  have hC_lt : C / (N : ℝ) < δ * (P.eval (1 / 4) / 2) := by
    have hK_gt : (C + 1) / (δ * (P.eval (1 / 4) / 2)) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    have hden_pos : 0 < δ * (P.eval (1 / 4) / 2) := mul_pos hδ_pos (by linarith)
    have h1 : C + 1 < (K : ℝ) * (δ * (P.eval (1 / 4) / 2)) := (div_lt_iff₀ hden_pos).mp hK_gt
    have hNcast : (N : ℝ) = 4 * (K : ℝ) := by dsimp only [N]; push_cast; ring
    rw [div_lt_iff₀ hN_real, hNcast]
    nlinarith
  linarith [(abs_le.mp hR_err).2]

lemma bit_tensor_walsh (q : Nat) (a b : ℝ) (S T : Finset (Fin (2 * q)))
    (hS : S.card = q) (hT : T.card = q) :
    a ^ (2 * (S ∩ T).card) * b ^ (2 * (q - (S ∩ T).card)) =
      ∑ U : Finset (Fin (2 * q)),
        ((a + b) / 2) ^ (2 * q - U.card) * ((a - b) / 2) ^ U.card *
          ((-1 : ℝ) ^ (S ∩ U).card) * ((-1 : ℝ) ^ (T ∩ U).card) := by
  have hcard_same : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ S ↔ i ∈ T)).card = 2 * (S ∩ T).card := by
    have hEq : Finset.univ.filter (fun i : Fin (2 * q) => i ∈ S ↔ i ∈ T) = (S ∩ T) ∪ (Sᶜ ∩ Tᶜ) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_inter, Finset.mem_compl]; tauto
    have hdisj : Disjoint (S ∩ T) (Sᶜ ∩ Tᶜ) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_inter, Finset.mem_compl] at h1 h2; tauto
    have hB_eq : Sᶜ ∩ Tᶜ = (S ∪ T)ᶜ := by ext i; simp [not_or]
    have hU := Finset.card_union_add_card_inter S T
    have hB : (Sᶜ ∩ Tᶜ).card = (S ∩ T).card := by
      rw [hB_eq, Finset.card_compl, Fintype.card_fin]; omega
    rw [hEq, Finset.card_union_of_disjoint hdisj, hB]; omega
  have hcard_diff : (Finset.univ.filter (fun i : Fin (2 * q) => ¬ (i ∈ S ↔ i ∈ T))).card = 2 * (q - (S ∩ T).card) := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ S ↔ i ∈ T))
        (Finset.univ.filter (fun i : Fin (2 * q) => ¬ (i ∈ S ↔ i ∈ T))) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : (Finset.univ.filter (fun i : Fin (2 * q) => i ∈ S ↔ i ∈ T)) ∪
        (Finset.univ.filter (fun i : Fin (2 * q) => ¬ (i ∈ S ↔ i ∈ T))) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    have htot := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard_same, Finset.card_univ, Fintype.card_fin] at htot
    have hle : (S ∩ T).card ≤ q := by
      calc (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        _ = q := hS
    omega
  have hprod_lhs : ∏ i : Fin (2 * q), (if (i ∈ S ↔ i ∈ T) then a else b) =
      a ^ (2 * (S ∩ T).card) * b ^ (2 * (q - (S ∩ T).card)) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_same, hcard_diff]
  rw [← hprod_lhs]
  let β : Fin (2 * q) → ℝ := fun i =>
    ((a - b) / 2) * ((-1 : ℝ) ^ (if i ∈ S then 1 else 0)) * ((-1 : ℝ) ^ (if i ∈ T then 1 else 0))
  have hfac : ∀ i : Fin (2 * q), (if (i ∈ S ↔ i ∈ T) then a else b) = β i + ((a + b) / 2) := by
    intro i; dsimp only [β]
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ T <;> simp [h1, h2] <;> ring
  rw [Finset.prod_congr rfl fun i _ => hfac i]
  rw [Finset.prod_add]
  have hpow_univ : (Finset.univ : Finset (Fin (2 * q))).powerset = Finset.univ := by
    ext U; simp
  rw [hpow_univ]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hcompl_card : (Finset.univ \ U).card = 2 * q - U.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_const, hcompl_card]
  have hprod_β : ∏ i ∈ U, β i =
      ((a - b) / 2) ^ U.card * ((-1 : ℝ) ^ (S ∩ U).card) * ((-1 : ℝ) ^ (T ∩ U).card) := by
    dsimp only [β]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    have hpow_sum : ∀ (A : Finset (Fin (2 * q))),
        ∏ i ∈ U, ((-1 : ℝ) ^ (if i ∈ A then 1 else 0)) = (-1 : ℝ) ^ (A ∩ U).card := by
      intro A
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [Finset.sum_boole]
      simp [Finset.inter_comm, Finset.filter_mem_eq_inter]
    rw [hpow_sum S, hpow_sum T]
  rw [hprod_β]
  ring

lemma gram_pos_def (q : Nat) (hq : 0 < q) (c : { S // S ∈ B0 q hq } → ℚ) (hc : c ≠ 0) :
    0 < ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
      c S * c T * (((S.1 ∩ T.1).card.factorial * (q - (S.1 ∩ T.1).card).factorial : Nat) : ℚ) := by
  let chat : Finset (Fin (2 * q)) → ℝ := fun S =>
    if h1 : S ∈ B0 q hq then (c ⟨S, h1⟩ : ℝ)
    else if h2 : Sᶜ ∈ B0 q hq then (c ⟨Sᶜ, h2⟩ : ℝ)
    else 0
  have hchat_symm : ∀ S, chat Sᶜ = chat S := by
    intro S
    dsimp only [chat]
    by_cases h1 : S ∈ B0 q hq
    · have hnot : Sᶜ ∉ B0 q hq := by
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at h1 ⊢
        tauto
      simp [h1, hnot]
    · by_cases h2 : Sᶜ ∈ B0 q hq
      · simp [h1, h2]
      · simp [h1, h2]
  have hchat_Bal : ∀ S, S ∉ Bal q → chat S = 0 := by
    intro S hS
    have h1 : S ∉ B0 q hq := fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.1⟩)
    have h2 : Sᶜ ∉ B0 q hq := fun h => by
      have hc' := (Finset.mem_filter.mp h).2.1
      rw [Finset.card_compl, Fintype.card_fin] at hc'
      exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    simp [chat, h1, h2]
  have hsum_quad :
      (4 : ℝ) * ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
        (c S : ℝ) * (c T : ℝ) * (((S.1 ∩ T.1).card.factorial * (q - (S.1 ∩ T.1).card).factorial : Nat) : ℝ) =
      ∑ S ∈ Bal q, ∑ T ∈ Bal q,
        chat S * chat T * (((S ∩ T).card.factorial * (q - (S ∩ T).card).factorial : Nat) : ℝ) := by
    let gVal : Finset (Fin (2 * q)) → Finset (Fin (2 * q)) → ℝ := fun S T =>
      (((S ∩ T).card.factorial * (q - (S ∩ T).card).factorial : Nat) : ℝ)
    have hg_compl_R : ∀ S T : Finset (Fin (2 * q)), S.card = q → T.card = q → gVal S Tᶜ = gVal S T := by
      intro S T hS hT
      dsimp only [gVal]
      have h1 : (S ∩ Tᶜ).card = q - (S ∩ T).card := by
        have hsd : S ∩ Tᶜ = S \ T := by ext i; simp [Finset.mem_sdiff]
        have h2 := Finset.card_inter_add_card_sdiff S T
        rw [hsd]; omega
      have hle : (S ∩ T).card ≤ q := by
        calc (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
          _ = q := hS
      rw [h1, Nat.sub_sub_self hle, mul_comm]
    have hg_compl_L : ∀ S T : Finset (Fin (2 * q)), S.card = q → T.card = q → gVal Sᶜ T = gVal S T := by
      intro S T hS hT
      have hcomm : ∀ A B, gVal A B = gVal B A := fun A B => by dsimp only [gVal]; rw [Finset.inter_comm]
      rw [hcomm, hg_compl_R T S hT hS, hcomm]
    have hBal_split : ∀ f : Finset (Fin (2 * q)) → ℝ, (∀ S ∈ B0 q hq, f Sᶜ = f S) →
        ∑ S ∈ Bal q, f S = 2 * ∑ S : { S // S ∈ B0 q hq }, f S.1 := by
      intro f hf
      have hU : Bal q = B0 q hq ∪ (B0 q hq).image compl := by
        ext S
        simp only [Bal, B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hcard
          by_cases hv : (⟨0, by omega⟩ : Fin (2 * q)) ∈ S
          · left; exact ⟨hcard, hv⟩
          · right
            refine ⟨Sᶜ, ⟨?_, ?_⟩, compl_compl S⟩
            · rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
            · simp only [Finset.mem_compl]; exact hv
        · rintro (⟨hc, _⟩ | ⟨T, ⟨hc, _⟩, rfl⟩)
          · exact hc
          · rw [Finset.card_compl, Fintype.card_fin, hc]; omega
      have hdisj : Disjoint (B0 q hq) ((B0 q hq).image compl) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hS1 hS2
        rcases hS2 with ⟨T, ⟨_, hTv⟩, rfl⟩
        exact (Finset.mem_compl.mp hS1.2) hTv
      rw [hU, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => compl_injective h)]
      rw [Finset.sum_congr rfl fun S hS => hf S hS, ← two_mul, Finset.sum_coe_sort]
    have hinner : ∀ S ∈ Bal q,
        ∑ T ∈ Bal q, chat S * chat T * gVal S T =
          2 * ∑ T : { T // T ∈ B0 q hq }, chat S * (c T : ℝ) * gVal S T.1 := by
      intro S hS
      have hSc : S.card = q := (Finset.mem_filter.mp hS).2
      rw [hBal_split (fun T => chat S * chat T * gVal S T) (fun T hT => by
        have hTc : T.card = q := (Finset.mem_filter.mp hT).2.1
        rw [hchat_symm, hg_compl_R S T hSc hTc])]
      congr 1
      refine Finset.sum_congr rfl fun T _ => by simp [chat, T.2]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    rw [hBal_split (fun S => ∑ T : { T // T ∈ B0 q hq }, chat S * (c T : ℝ) * gVal S T.1) (fun S hS => by
      have hSc : S.card = q := (Finset.mem_filter.mp hS).2.1
      refine Finset.sum_congr rfl fun T _ => ?_
      have hTc : T.1.card = q := (Finset.mem_filter.mp T.2).2.1
      rw [hchat_symm, hg_compl_L S T.1 hSc hTc])]
    rw [← mul_assoc]
    have h22 : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h22]
    congr 1
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by simp [chat, S.2, gVal]
  let P : Polynomial ℝ :=
    ∑ S ∈ Bal q, ∑ T ∈ Bal q,
      (chat S * chat T) • ((Polynomial.X : Polynomial ℝ) ^ (S ∩ T).card * (1 - Polynomial.X) ^ (q - (S ∩ T).card))
  let F : ℝ → ℝ := fun x =>
    ∑ S ∈ Bal q, ∑ T ∈ Bal q, chat S * chat T * (x ^ (S ∩ T).card * (1 - x) ^ (q - (S ∩ T).card))
  have hP_eval : ∀ x : ℝ, P.eval x = F x := by
    intro x
    dsimp only [P, F]
    have hev : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial ℝ),
        (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := fun s f => map_sum (Polynomial.evalRingHom x) f s
    rw [hev]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hev]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  have hint_F : polyInt P =
      (1 / (((q + 1).factorial : Nat) : ℝ)) *
        ∑ S ∈ Bal q, ∑ T ∈ Bal q,
          chat S * chat T * (((S ∩ T).card.factorial * (q - (S ∩ T).card).factorial : Nat) : ℝ) := by
    dsimp only [P]
    rw [polyInt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [polyInt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [polyInt_smul, beta_poly]
    have hle : (S ∩ T).card ≤ q := by
      calc (S ∩ T).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        _ = q := (Finset.mem_filter.mp hS).2
    have hadd : (S ∩ T).card + (q - (S ∩ T).card) + 1 = q + 1 := by omega
    rw [hadd]; ring
  have hF_walsh : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      let a := Real.sqrt x
      let b := Real.sqrt (1 - x)
      F x = ∑ U : Finset (Fin (2 * q)),
        ((a + b) / 2) ^ (2 * q - U.card) * ((a - b) / 2) ^ U.card *
          (∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card)) ^ 2 := by
    intro x hx0 hx1 a b
    dsimp only [F]
    have ha2 : a ^ 2 = x := Real.sq_sqrt hx0
    have hb2 : b ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
    have hterm : ∀ S ∈ Bal q, ∀ T ∈ Bal q,
        x ^ (S ∩ T).card * (1 - x) ^ (q - (S ∩ T).card) =
          ∑ U : Finset (Fin (2 * q)),
            ((a + b) / 2) ^ (2 * q - U.card) * ((a - b) / 2) ^ U.card *
              ((-1 : ℝ) ^ (S ∩ U).card) * ((-1 : ℝ) ^ (T ∩ U).card) := by
      intro S hS T hT
      have hSc := (Finset.mem_filter.mp hS).2
      have hTc := (Finset.mem_filter.mp hT).2
      rw [← bit_tensor_walsh q a b S T hSc hTc, pow_mul, pow_mul, ha2, hb2]
    calc ∑ S ∈ Bal q, ∑ T ∈ Bal q, chat S * chat T * (x ^ (S ∩ T).card * (1 - x) ^ (q - (S ∩ T).card))
        = ∑ S ∈ Bal q, ∑ T ∈ Bal q, ∑ U : Finset (Fin (2 * q)),
            ((a + b) / 2) ^ (2 * q - U.card) * ((a - b) / 2) ^ U.card *
              ((chat S * (-1 : ℝ) ^ (S ∩ U).card) * (chat T * (-1 : ℝ) ^ (T ∩ U).card)) := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
          rw [hterm S hS T hT, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => by ring
      _ = ∑ U : Finset (Fin (2 * q)),
            ((a + b) / 2) ^ (2 * q - U.card) * ((a - b) / 2) ^ U.card *
              (∑ S ∈ Bal q, chat S * (-1 : ℝ) ^ (S ∩ U).card) ^ 2 := by
          rw [Finset.sum_congr rfl fun S _ => Finset.sum_comm (s := Bal q) (t := Finset.univ)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
  have hodd_zero : ∀ U : Finset (Fin (2 * q)), U.card % 2 = 1 →
      ∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card) = 0 := by
    intro U hUodd
    have hcompl_bij : ∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card) =
        ∑ S ∈ Bal q, chat Sᶜ * ((-1 : ℝ) ^ (Sᶜ ∩ U).card) := by
      refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ (fun S _ => by rw [compl_compl S])
      · intro S hS
        have hSc := (Finset.mem_filter.mp hS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega⟩
      · intro S1 _ S2 _ h; exact compl_injective h
      · intro S hS
        have hSc := (Finset.mem_filter.mp hS).2
        exact ⟨Sᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega⟩, compl_compl S⟩
    have hneg : ∑ S ∈ Bal q, chat Sᶜ * ((-1 : ℝ) ^ (Sᶜ ∩ U).card) =
        - ∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hchat_symm S]
      have hUpart : (S ∩ U).card + (Sᶜ ∩ U).card = U.card := by
        have h1 : (S ∩ U) ∪ (Sᶜ ∩ U) = U := by ext i; simp; tauto
        have hd : Disjoint (S ∩ U) (Sᶜ ∩ U) := by
          rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; tauto
        rw [← Finset.card_union_of_disjoint hd, h1]
      have hpow_neg : (-1 : ℝ) ^ (Sᶜ ∩ U).card = - ((-1 : ℝ) ^ (S ∩ U).card) := by
        have h1 : (-1 : ℝ) ^ (S ∩ U).card * (-1 : ℝ) ^ (Sᶜ ∩ U).card = -1 := by
          rw [← pow_add, hUpart]
          obtain ⟨m, hm⟩ : ∃ m, U.card = 2 * m + 1 := ⟨U.card / 2, by omega⟩
          rw [hm, pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (S ∩ U).card * (-1 : ℝ) ^ (S ∩ U).card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have h3 : (-1 : ℝ) ^ (S ∩ U).card * ((-1 : ℝ) ^ (Sᶜ ∩ U).card + (-1 : ℝ) ^ (S ∩ U).card) = 0 := by linarith
        have hne : (-1 : ℝ) ^ (S ∩ U).card ≠ 0 := pow_ne_zero _ (by norm_num)
        linarith [(mul_eq_zero.mp h3).resolve_left hne]
      rw [hpow_neg]; ring
    linarith
  have hF_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ F x := by
    rintro x ⟨hx0, hx1⟩
    rw [hF_walsh x hx0 hx1]
    refine Finset.sum_nonneg fun U _ => ?_
    by_cases hodd : U.card % 2 = 1
    · rw [hodd_zero U hodd]; simp
    · have hev : U.card = 2 * (U.card / 2) := by omega
      have h1 : 0 ≤ ((Real.sqrt x + Real.sqrt (1 - x)) / 2) ^ (2 * q - U.card) := by positivity
      have h2 : 0 ≤ ((Real.sqrt x - Real.sqrt (1 - x)) / 2) ^ U.card := by
        rw [hev, pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have h3 : 0 ≤ (∑ S ∈ Bal q, chat S * (-1 : ℝ) ^ (S ∩ U).card) ^ 2 := sq_nonneg _
      exact mul_nonneg (mul_nonneg h1 h2) h3
  have hex_U : ∃ U : Finset (Fin (2 * q)), U.card % 2 = 0 ∧
      ∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card) ≠ 0 := by
    by_contra hall; push Not at hall
    have hall' : ∀ U : Finset (Fin (2 * q)), ∑ S : Finset (Fin (2 * q)), chat S * ((-1 : ℝ) ^ (S ∩ U).card) = 0 := by
      intro U
      have hrestrict : ∑ S : Finset (Fin (2 * q)), chat S * ((-1 : ℝ) ^ (S ∩ U).card) =
          ∑ S ∈ Bal q, chat S * ((-1 : ℝ) ^ (S ∩ U).card) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hnot => ?_
        rw [hchat_Bal S hnot, zero_mul]
      rw [hrestrict]
      by_cases hodd : U.card % 2 = 1
      · exact hodd_zero U hodd
      · exact hall U (by omega)
    let cQ : Finset (Fin (2 * q)) → ℚ := fun S =>
      if h1 : S ∈ B0 q hq then c ⟨S, h1⟩
      else if h2 : Sᶜ ∈ B0 q hq then c ⟨Sᶜ, h2⟩
      else 0
    have hchat_eq : ∀ S, chat S = (cQ S : ℝ) := fun S => by
      dsimp only [chat, cQ]; split_ifs <;> simp
    have hw0 : walsh q cQ = 0 := by
      ext U
      have h1 : (walsh q cQ U : ℝ) = 0 := by
        dsimp only [walsh]
        push_cast
        have := hall' U
        rw [← this]
        refine Finset.sum_congr rfl fun S _ => by rw [hchat_eq S]; ring
      exact_mod_cast h1
    have hinv := walsh_involutive q cQ
    rw [hw0] at hinv
    have hcQ0 : cQ = 0 := by
      ext S
      have h1 := congrFun hinv S
      simp only [walsh, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : ((2 : ℚ) ^ (2 * q)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1.symm).resolve_left h2
    apply hc
    ext S
    have h1 := congrFun hcQ0 S.1
    simpa [cQ, S.2] using h1
  obtain ⟨U0, hU0_even, hU0_ne⟩ := hex_U
  have hF_pos : 0 < F (1 / 4) := by
    rw [hF_walsh (1 / 4) (by norm_num) (by norm_num)]
    refine Finset.sum_pos' (fun U _ => ?_) ⟨U0, Finset.mem_univ U0, ?_⟩
    · by_cases hodd : U.card % 2 = 1
      · rw [hodd_zero U hodd]; simp
      · have hev : U.card = 2 * (U.card / 2) := by omega
        have h1 : 0 ≤ ((Real.sqrt (1 / 4) + Real.sqrt (1 - 1 / 4)) / 2) ^ (2 * q - U.card) := by positivity
        have h2 : 0 ≤ ((Real.sqrt (1 / 4) - Real.sqrt (1 - 1 / 4)) / 2) ^ U.card := by
          rw [hev, pow_mul]; exact pow_nonneg (sq_nonneg _) _
        exact mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _)
    · have ha_pos : (0 : ℝ) < Real.sqrt (1 / 4) := Real.sqrt_pos.mpr (by norm_num)
      have hb_pos : (0 : ℝ) < Real.sqrt (1 - 1 / 4) := Real.sqrt_pos.mpr (by norm_num)
      have h1 : 0 < ((Real.sqrt (1 / 4) + Real.sqrt (1 - 1 / 4)) / 2) ^ (2 * q - U0.card) := by positivity
      have hdiff_ne : Real.sqrt (1 / 4) - Real.sqrt (1 - 1 / 4) ≠ 0 := by
        intro heq
        have hsq : (Real.sqrt (1 / 4)) ^ 2 = (Real.sqrt (1 - 1 / 4)) ^ 2 := by
          rw [sub_eq_zero.mp heq]
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
        norm_num at hsq
      have h2 : 0 < ((Real.sqrt (1 / 4) - Real.sqrt (1 - 1 / 4)) / 2) ^ U0.card := by
        have hev : U0.card = 2 * (U0.card / 2) := by omega
        rw [hev, pow_mul]
        have hsq_pos : 0 < ((Real.sqrt (1 / 4) - Real.sqrt (1 - 1 / 4)) / 2) ^ 2 :=
          sq_pos_of_ne_zero (div_ne_zero hdiff_ne (by norm_num))
        exact pow_pos hsq_pos _
      have h3 : 0 < (∑ S ∈ Bal q, chat S * (-1 : ℝ) ^ (S ∩ U0).card) ^ 2 := sq_pos_of_ne_zero hU0_ne
      exact mul_pos (mul_pos h1 h2) h3
  have hint_pos : 0 < polyInt P := by
    apply polyInt_pos_of_nonneg P
    · intro x hx; rw [hP_eval x]; exact hF_nonneg x hx
    · rw [hP_eval]; exact hF_pos
  rw [hint_F, ← hsum_quad] at hint_pos
  have hfac_pos : (0 : ℝ) < 1 / (((q + 1).factorial : Nat) : ℝ) := by
    exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hR_pos : (0 : ℝ) < ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
      (c S : ℝ) * (c T : ℝ) * (((S.1 ∩ T.1).card.factorial * (q - (S.1 ∩ T.1).card).factorial : Nat) : ℝ) := by
    nlinarith
  exact_mod_cast hR_pos

lemma finrank_colSpace_eq (q : Nat) (hq : 0 < q) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (ind q))) = (B0 q hq).card := by
  let ColSpace := Submodule.span ℚ (Set.range (ind q))
  let ev : (Match q → ℚ) →ₗ[ℚ] (Finset (Fin (2 * q)) → ℚ) :=
    { toFun := fun w X => ∑ p : Match q, w p * ind q X p
      map_add' := fun w1 w2 => by ext X; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext X; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hdim_ev : Module.finrank ℚ (LinearMap.range ev) = Module.finrank ℚ ColSpace := by
    let dot : (Match q → ℚ) → (Match q → ℚ) → ℚ := fun w v => ∑ p : Match q, w p * v p
    let res : (Match q → ℚ) →ₗ[ℚ] (ColSpace →ₗ[ℚ] ℚ) :=
      { toFun := fun w =>
          { toFun := fun v => dot w v.1
            map_add' := fun v1 v2 => by
              dsimp only [dot]; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c v => by
              dsimp only [dot]; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum, mul_left_comm] }
        map_add' := fun w1 w2 => by
          ext v; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w => by
          ext v; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hker_eq : LinearMap.ker res = LinearMap.ker ev := by
      ext w
      simp only [LinearMap.mem_ker]
      constructor
      · intro hw
        ext X
        have h0 : res w ⟨ind q X, Submodule.subset_span ⟨X, rfl⟩⟩ = 0 := by rw [hw]; rfl
        exact h0
      · intro hw
        ext ⟨v, hv⟩
        simp only [res, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨X, rfl⟩; exact congrFun hw X
        · simp [dot]
        · intro v1 v2 _ _ h1 h2; dsimp only [dot] at h1 h2 ⊢; simp [mul_add, Finset.sum_add_distrib, h1, h2]
        · intro c v1 _ h1
          dsimp only [dot] at h1 ⊢
          have hmul : ∑ p, w p * (c • v1) p = c * ∑ p, w p * v1 p := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [hmul, h1, mul_zero]
    have hres_surj : Function.Surjective res := by
      intro φ
      obtain ⟨P, hP⟩ := exists_proj_of_submodule ColSpace
      let φext : (Match q → ℚ) →ₗ[ℚ] ℚ := φ.comp P
      refine ⟨fun p => φext (Pi.single p 1), ?_⟩
      ext ⟨v, hv⟩
      have hdecomp : v = ∑ p : Match q, v p • Pi.single p (1 : ℚ) := by
        ext p; simp [Finset.sum_apply, Pi.single_apply]
      have hev' : φext v = φ ⟨v, hv⟩ := by simp [φext, hP v hv]
      rw [← hev']
      conv_rhs => rw [hdecomp]
      rw [map_sum]
      dsimp only [res, dot, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hrn1 := LinearMap.finrank_range_add_finrank_ker ev
    have hrn2 := LinearMap.finrank_range_add_finrank_ker res
    rw [hker_eq] at hrn2
    rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one] at hrn2
    omega
  rw [← hdim_ev]
  let scale : (Finset (Fin (2 * q)) → ℚ) ≃ₗ[ℚ] (Finset (Fin (2 * q)) → ℚ) :=
    { toFun := fun f X => ((-1 : ℚ) ^ (X.card / 2)) * f X
      invFun := fun f X => ((-1 : ℚ) ^ (X.card / 2)) * f X
      left_inv := fun f => by ext X; dsimp only; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      right_inv := fun f => by ext X; dsimp only; rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      map_add' := fun f1 f2 => by ext X; simp [mul_add]
      map_smul' := fun r f => by ext X; simp; ring }
  let Wlin : (Finset (Fin (2 * q)) → ℚ) ≃ₗ[ℚ] (Finset (Fin (2 * q)) → ℚ) :=
    { toFun := walsh q
      invFun := fun f => (((2 : ℚ) ^ (2 * q))⁻¹) • walsh q f
      left_inv := fun f => by
        dsimp only; rw [walsh_involutive, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      right_inv := fun f => by
        dsimp only
        have hsmul : walsh q ((((2 : ℚ) ^ (2 * q))⁻¹) • walsh q f) = (((2 : ℚ) ^ (2 * q))⁻¹) • walsh q (walsh q f) := by
          ext S; dsimp only [walsh, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X _ => by ring
        rw [hsmul, walsh_involutive, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
      map_add' := fun f1 f2 => by
        ext S; simp only [Pi.add_apply, walsh, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext S; dsimp only [walsh, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X _ => by ring }
  let eWS : (Finset (Fin (2 * q)) → ℚ) ≃ₗ[ℚ] (Finset (Fin (2 * q)) → ℚ) := scale.trans Wlin
  let Tmap : (Match q → ℚ) →ₗ[ℚ] (Finset (Fin (2 * q)) → ℚ) := eWS.toLinearMap.comp ev
  have hdim_T : Module.finrank ℚ (LinearMap.range ev) = Module.finrank ℚ (LinearMap.range Tmap) := by
    have heq : LinearMap.range Tmap = (LinearMap.range ev).map eWS.toLinearMap := by
      ext y
      simp only [Tmap, LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨ev w, ⟨w, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, rfl⟩
    rw [heq]
    exact (Submodule.equivMapOfInjective eWS.toLinearMap eWS.injective (LinearMap.range ev)).finrank_eq
  rw [hdim_T]
  have hT_formula : ∀ (w : Match q → ℚ) (S : Finset (Fin (2 * q))),
      Tmap w S = ∑ p : Match q, w p * (if transv q p S then (2 : ℚ) ^ q else 0) := by
    intro w S
    have h1 : scale (ev w) = ∑ p : Match q, w p • sgnInd q p := by
      ext X
      simp only [scale, ev, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, sgnInd]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    change Wlin (scale (ev w)) S = _
    rw [h1, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    change w p * walsh q (sgnInd q p) S = _
    rw [walsh_sgnInd]
  let restr : LinearMap.range Tmap →ₗ[ℚ] ({ S // S ∈ B0 q hq } → ℚ) :=
    { toFun := fun f S => f.1 S.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrestr_inj : Function.Injective restr := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, ⟨w, rfl⟩⟩ h0
    apply Subtype.ext
    ext S
    dsimp only
    rw [hT_formula w S]
    by_cases hS : S.card = q
    · by_cases hB : S ∈ B0 q hq
      · have := congrFun h0 ⟨S, hB⟩
        dsimp only [restr, LinearMap.coe_mk, AddHom.coe_mk] at this
        rwa [hT_formula w S] at this
      · have hBc : Sᶜ ∈ B0 q hq := by
          simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hB ⊢
          exact ⟨by rw [Finset.card_compl, Fintype.card_fin, hS]; omega, fun h => hB ⟨hS, h⟩⟩
        have := congrFun h0 ⟨Sᶜ, hBc⟩
        simp only [restr, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [hT_formula w Sᶜ] at this
        change _ = 0
        trans (∑ p : Match q, w p * (if transv q p Sᶜ then (2 : ℚ) ^ q else 0))
        · refine Finset.sum_congr rfl fun p _ => by simp only [transv_compl]
        · exact this
    · refine Finset.sum_eq_zero fun p _ => ?_
      have hnot : ¬ transv q p S := fun h => hS (transv_card_eq q p S h)
      simp [hnot]
  have hrestr_surj : Function.Surjective restr := by
    let M0 : (Match q → ℚ) →ₗ[ℚ] ({ S // S ∈ B0 q hq } → ℚ) :=
      { toFun := fun w S => Tmap w S.1
        map_add' := fun w1 w2 => by ext S; simp
        map_smul' := fun r w => by ext S; simp }
    have hM0_surj : Function.Surjective M0 := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_iff'.mpr
      intro v
      apply mem_span_of_dual_vanish (LinearMap.range M0) v
      intro φ hφ
      let c : { S // S ∈ B0 q hq } → ℚ := fun S => φ (Pi.single S 1)
      have hφ_eq : ∀ u : { S // S ∈ B0 q hq } → ℚ, φ u = ∑ S : { S // S ∈ B0 q hq }, c S * u S := by
        intro u
        have hu : u = ∑ S : { S // S ∈ B0 q hq }, u S • Pi.single S (1 : ℚ) := by
          ext S; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun S _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have horth : ∀ p : Match q, ∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0) = 0 := by
        intro p
        have h0 := hφ (M0 (Pi.single p 1)) ⟨Pi.single p 1, rfl⟩
        rw [hφ_eq] at h0
        have h1 : ∀ S : { S // S ∈ B0 q hq }, M0 (Pi.single p 1) S = (2 : ℚ) ^ q * (if transv q p S.1 then 1 else 0) := by
          intro S
          dsimp only [M0, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hT_formula]
          simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          split_ifs <;> ring
        simp_rw [h1] at h0
        have h2 : (2 : ℚ) ^ q * ∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0) = 0 := by
          calc (2 : ℚ) ^ q * ∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0)
              = ∑ S : { S // S ∈ B0 q hq }, c S * ((2 : ℚ) ^ q * (if transv q p S.1 then (1 : ℚ) else 0)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
            _ = 0 := h0
        exact (mul_eq_zero.mp h2).resolve_left (by positivity)
      have hc0 : c = 0 := by
        by_contra hne
        have hpos := gram_pos_def q hq c hne
        have hsum0 : ∑ p : Match q, (∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun p _ => by rw [horth p]; simp
        have hsum_eq : ∑ p : Match q, (∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0)) ^ 2 =
            ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
              c S * c T * (((S.1 ∩ T.1).card.factorial * (q - (S.1 ∩ T.1).card).factorial : Nat) : ℚ) := by
          calc ∑ p : Match q, (∑ S : { S // S ∈ B0 q hq }, c S * (if transv q p S.1 then (1 : ℚ) else 0)) ^ 2
              = ∑ p : Match q, ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
                  c S * c T * (if transv q p S.1 ∧ transv q p T.1 then (1 : ℚ) else 0) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [sq, Finset.sum_mul_sum]
                refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
                  by_cases h1 : transv q p S.1 <;> by_cases h2 : transv q p T.1 <;> simp [h1, h2] <;> ring
            _ = ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
                  c S * c T * ∑ p : Match q, (if transv q p S.1 ∧ transv q p T.1 then (1 : ℚ) else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun S _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun T _ => by rw [Finset.mul_sum]
            _ = ∑ S : { S // S ∈ B0 q hq }, ∑ T : { S // S ∈ B0 q hq },
                  c S * c T * (((S.1 ∩ T.1).card.factorial * (q - (S.1 ∩ T.1).card).factorial : Nat) : ℚ) := by
                refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
                congr 1
                rw [Finset.sum_boole]
                have hSc := (Finset.mem_filter.mp S.2).2.1
                have hTc := (Finset.mem_filter.mp T.2).2.1
                exact_mod_cast gram_formula q S.1 T.1 hSc hTc
        linarith
      rw [hφ_eq, hc0]; simp
    intro y
    obtain ⟨w, hw⟩ := hM0_surj y
    exact ⟨⟨Tmap w, ⟨w, rfl⟩⟩, hw⟩
  let eR : LinearMap.range Tmap ≃ₗ[ℚ] ({ S // S ∈ B0 q hq } → ℚ) :=
    LinearEquiv.ofBijective restr ⟨hrestr_inj, hrestr_surj⟩
  rw [eR.finrank_eq, Module.finrank_pi, Fintype.card_coe]

lemma main_aux (q : Nat) (hq : 0 < q) :
    let V := Fin (2 * q)
    let count := fun (w : Match q → Nat) (X : Finset V) =>
      Finset.univ.sum (fun p : Match q => if respects q p X then w p else 0)
    let determines := fun (H : Finset (Finset V)) =>
      ∀ w z : Match q → Nat, (∀ X ∈ H, count w X = count z X) →
        ∀ X : Finset V, count w X = count z X
    (∀ H : Finset (Finset V), determines H → (2 * q).choose q ≤ 2 * H.card) ∧
      ∃ H : Finset (Finset V), determines H ∧ 2 * H.card = (2 * q).choose q ∧
        ∀ X ∈ H, X.card = 2 * (q / 2) := by
  intro V count determines
  let ColSpace := Submodule.span ℚ (Set.range (ind q))
  have hdim : Module.finrank ℚ ColSpace = (B0 q hq).card := finrank_colSpace_eq q hq
  have hcount_eq : ∀ (w : Match q → Nat) (X : Finset V),
      (count w X : ℚ) = ∑ p : Match q, (w p : ℚ) * ind q X p := by
    intro w X
    dsimp only [count, ind]
    push_cast
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  constructor
  · intro H hdet
    let evAll : (Match q → ℚ) →ₗ[ℚ] (Finset V → ℚ) :=
      { toFun := fun c X => ∑ p : Match q, c p * ind q X p
        map_add' := fun c1 c2 => by ext X; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext X; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    let evH : (Match q → ℚ) →ₗ[ℚ] ({ X // X ∈ H } → ℚ) :=
      { toFun := fun c X => ∑ p : Match q, c p * ind q X.1 p
        map_add' := fun c1 c2 => by ext X; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c => by
          ext X; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hker_le : LinearMap.ker evH ≤ LinearMap.ker evAll := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      let D : Nat := ∏ p : Match q, (c p).den
      have hD_pos : 0 < D := Finset.prod_pos fun p _ => (c p).pos
      let ci : Match q → Int := fun p => (c p).num * ((D / (c p).den : Nat) : Int)
      have hci_eq : ∀ p : Match q, (ci p : ℚ) = (D : ℚ) * c p := by
        intro p
        dsimp only [ci]
        have hdvd : (c p).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
        have hmul : ((D / (c p).den : Nat) : ℚ) * ((c p).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hden_ne : ((c p).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c p).den_nz
        have hc_eq : c p = ((c p).num : ℚ) / ((c p).den : ℚ) := (Rat.num_div_den (c p)).symm
        rw [Int.cast_mul, Int.cast_natCast]
        conv_rhs => rw [hc_eq]
        field_simp
        rw [mul_assoc, hmul, mul_comm]
      let w : Match q → Nat := fun p => (ci p).toNat
      let z : Match q → Nat := fun p => (-ci p).toNat
      have hwz : ∀ p : Match q, (w p : ℚ) - (z p : ℚ) = (D : ℚ) * c p := by
        intro p
        rw [← hci_eq p]
        dsimp only [w, z]
        have hInt : ((ci p).toNat : Int) - ((-ci p).toNat : Int) = ci p := by omega
        exact_mod_cast hInt
      have hagreeH : ∀ X ∈ H, count w X = count z X := by
        intro X hX
        have hQ : (count w X : ℚ) - (count z X : ℚ) = 0 := by
          rw [hcount_eq w X, hcount_eq z X, ← Finset.sum_sub_distrib]
          have h1 : ∑ p : Match q, ((w p : ℚ) * ind q X p - (z p : ℚ) * ind q X p) =
              (D : ℚ) * ∑ p : Match q, c p * ind q X p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by rw [← sub_mul, hwz p]; ring
          rw [h1]
          have h0 := congrFun hc ⟨X, hX⟩
          dsimp only [evH, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
          rw [h0, mul_zero]
        exact_mod_cast sub_eq_zero.mp hQ
      have hagreeAll := hdet w z hagreeH
      ext X
      have h1 : (D : ℚ) * ∑ p : Match q, c p * ind q X p = 0 := by
        have h2 : (count w X : ℚ) - (count z X : ℚ) = 0 := by rw [hagreeAll X, sub_self]
        rw [hcount_eq w X, hcount_eq z X, ← Finset.sum_sub_distrib] at h2
        rw [Finset.mul_sum, ← h2]
        refine Finset.sum_congr rfl fun p _ => by rw [← sub_mul, hwz p]; ring
      exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    have hdim_evAll : Module.finrank ℚ (LinearMap.range evAll) = (B0 q hq).card := by
      have hker_dim : Module.finrank ℚ (LinearMap.range evAll) = Module.finrank ℚ ColSpace := by
        let dot : (Match q → ℚ) → (Match q → ℚ) → ℚ := fun w v => ∑ p : Match q, w p * v p
        let res : (Match q → ℚ) →ₗ[ℚ] (ColSpace →ₗ[ℚ] ℚ) :=
          { toFun := fun w =>
              { toFun := fun v => dot w v.1
                map_add' := fun v1 v2 => by
                  dsimp only [dot]; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
                map_smul' := fun c v => by
                  dsimp only [dot]; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                    Finset.mul_sum, mul_left_comm] }
            map_add' := fun w1 w2 => by
              ext v; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
                Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              ext v; dsimp only [dot]; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
        have hker_eq : LinearMap.ker res = LinearMap.ker evAll := by
          ext w; simp only [LinearMap.mem_ker]
          constructor
          · intro hw; ext X; exact show res w ⟨ind q X, Submodule.subset_span ⟨X, rfl⟩⟩ = 0 by rw [hw]; rfl
          · intro hw; ext ⟨v, hv⟩
            simp only [res, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨X, rfl⟩; exact congrFun hw X
            · simp [dot]
            · intro v1 v2 _ _ h1 h2; dsimp only [dot] at h1 h2 ⊢; simp [mul_add, Finset.sum_add_distrib, h1, h2]
            · intro c v1 _ h1
              dsimp only [dot] at h1 ⊢
              have hmul : ∑ p, w p * (c • v1) p = c * ∑ p, w p * v1 p := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
              rw [hmul, h1, mul_zero]
        have hsurj : Function.Surjective res := by
          intro φ
          obtain ⟨P, hP⟩ := exists_proj_of_submodule ColSpace
          let φext : (Match q → ℚ) →ₗ[ℚ] ℚ := φ.comp P
          refine ⟨fun p => φext (Pi.single p 1), ?_⟩
          ext ⟨v, hv⟩
          have hdecomp : v = ∑ p : Match q, v p • Pi.single p (1 : ℚ) := by
            ext p; simp [Finset.sum_apply, Pi.single_apply]
          have hev' : φext v = φ ⟨v, hv⟩ := by simp [φext, hP v hv]
          rw [← hev']; conv_rhs => rw [hdecomp]
          rw [map_sum]; dsimp only [res, dot, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
        have hrn1 := LinearMap.finrank_range_add_finrank_ker evAll
        have hrn2 := LinearMap.finrank_range_add_finrank_ker res
        rw [hker_eq] at hrn2
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_linearMap, Module.finrank_self, mul_one] at hrn2
        omega
      rw [hker_dim, hdim]
    have hrnA := LinearMap.finrank_range_add_finrank_ker evAll
    have hrnH := LinearMap.finrank_range_add_finrank_ker evH
    have hker_mono := Submodule.finrank_mono hker_le
    have hrngH_le : Module.finrank ℚ (LinearMap.range evH) ≤ H.card := by
      have h1 := Submodule.finrank_le (LinearMap.range evH)
      rw [Module.finrank_pi, Fintype.card_coe] at h1
      exact h1
    have hcard_le : (B0 q hq).card ≤ H.card := by omega
    rw [← two_mul_card_B0 q hq]
    omega
  · let Lr : Finset (Finset V) := Finset.powersetCard (2 * (q / 2)) (Finset.univ : Finset V)
    have hLr_span : Submodule.span ℚ ((Lr.image (ind q)) : Set (Match q → ℚ)) = ColSpace := by
      dsimp only [ColSpace]
      rw [span_middle_even q]
      congr 1; ext v
      simp only [Finset.mem_coe, Finset.mem_image, Lr, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨X, hXc, rfl⟩; exact ⟨X, hXc, rfl⟩
      · rintro ⟨X, hXc, rfl⟩; exact ⟨X, hXc, rfl⟩
    have hex_span : ∃ k : Nat, ∃ H : Finset (Finset V), H ⊆ Lr ∧ H.card = k ∧
        Submodule.span ℚ ((H.image (ind q)) : Set (Match q → ℚ)) = ColSpace :=
      ⟨Lr.card, Lr, Finset.Subset.refl _, rfl, hLr_span⟩
    set k0 := Nat.find hex_span
    obtain ⟨H, hHLr, hHcard, hHspan⟩ := Nat.find_spec hex_span
    have hHcard_ge : (B0 q hq).card ≤ H.card := by
      rw [← hdim, ← hHspan]
      have hle := finrank_span_le_card (R := ℚ) ((H.image (ind q)) : Set (Match q → ℚ))
      have htf : ((H.image (ind q) : Set (Match q → ℚ)).toFinset) = H.image (ind q) := by ext v; simp
      rw [htf] at hle
      have hcard_img : (H.image (ind q)).card ≤ H.card := Finset.card_image_le
      omega
    have hHcard_le : H.card ≤ (B0 q hq).card := by
      by_contra hgt
      have hgt' : Module.finrank ℚ ColSpace < H.card := by omega
      let evalH : ({ X // X ∈ H } → ℚ) →ₗ[ℚ] ColSpace :=
        { toFun := fun c => ⟨∑ X : { X // X ∈ H }, c X • ind q X.1, by
            rw [← hHspan]
            exact Submodule.sum_mem _ fun X _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ X.2)))⟩
          map_add' := fun c1 c2 => by
            apply Subtype.ext; ext p
            simp [Finset.sum_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            apply Subtype.ext; ext p
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              SetLike.val_smul, Finset.sum_apply, Finset.mul_sum, mul_assoc] }
      have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker evalH) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalH
        have hdom : Module.finrank ℚ ({ X // X ∈ H } → ℚ) = H.card := by rw [Module.finrank_pi, Fintype.card_coe]
        have hrng := Submodule.finrank_le (LinearMap.range evalH)
        omega
      have hker_ne : LinearMap.ker evalH ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
      obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hex_X0 : ∃ X0 : { X // X ∈ H }, c X0 ≠ 0 := by
        by_contra hno; push Not at hno; exact hc_ne (funext hno)
      obtain ⟨X0, hX0_ne⟩ := hex_X0
      let H' := H.erase X0.1
      have hH'_sub : H' ⊆ Lr := Finset.Subset.trans (Finset.erase_subset _ _) hHLr
      have hHcard' : H.card = k0 := hHcard
      have hH'_card : H'.card < k0 := by rw [← hHcard']; exact Finset.card_erase_lt_of_mem X0.2
      have hX0_in : ind q X0.1 ∈ Submodule.span ℚ ((H'.image (ind q)) : Set (Match q → ℚ)) := by
        have hsum0 : ∑ X : { X // X ∈ H }, c X • ind q X.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hc_ker)
        have hsplit : c X0 • ind q X0.1 + ∑ X ∈ Finset.univ.erase X0, c X • ind q X.1 = 0 := by
          rw [Finset.add_sum_erase Finset.univ (fun X : { X // X ∈ H } => c X • ind q X.1) (Finset.mem_univ X0)]
          exact hsum0
        have hsolve : ind q X0.1 = ∑ X ∈ Finset.univ.erase X0, (- (c X / c X0)) • ind q X.1 := by
          ext p
          have hp := congrFun hsplit p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hp ⊢
          have hmul : c X0 * ∑ X ∈ Finset.univ.erase X0, -(c X / c X0) * ind q X.1 p =
              - ∑ X ∈ Finset.univ.erase X0, c X * ind q X.1 p := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun X _ => by field_simp
          have hmul2 : c X0 * ind q X0.1 p = - ∑ X ∈ Finset.univ.erase X0, c X * ind q X.1 p := by linarith
          have hEq : c X0 * ind q X0.1 p = c X0 * ∑ X ∈ Finset.univ.erase X0, -(c X / c X0) * ind q X.1 p := by linarith
          exact mul_left_cancel₀ hX0_ne hEq
        rw [hsolve]
        refine Submodule.sum_mem _ fun X hX => ?_
        have hX_ne : X.1 ≠ X0.1 := fun heq => (Finset.mem_erase.mp hX).1 (Subtype.ext heq)
        have hX_H' : X.1 ∈ H' := Finset.mem_erase.mpr ⟨hX_ne, X.2⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hX_H')))
      have hH'_span : Submodule.span ℚ ((H'.image (ind q)) : Set (Match q → ℚ)) = ColSpace := by
        apply le_antisymm
        · rw [← hHspan]
          exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.image_subset_image (Finset.erase_subset _ _)))
        · rw [← hHspan, Submodule.span_le]
          rintro _ hv
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨X, hXH, rfl⟩
          by_cases hXX0 : X = X0.1
          · rw [hXX0]; exact hX0_in
          · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hXX0, hXH⟩)))
      exact Nat.find_min hex_span hH'_card ⟨H', hH'_sub, rfl, hH'_span⟩
    have hH_exact : H.card = (B0 q hq).card := by omega
    refine ⟨H, ?_, by rw [hH_exact, two_mul_card_B0 q hq], fun X hX => (Finset.mem_powersetCard.mp (hHLr hX)).2⟩
    intro w z hagree X
    let φ : (Match q → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v => ∑ p : Match q, ((w p : ℚ) - (z p : ℚ)) * v p
        map_add' := fun v1 v2 => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm] }
    have hφH : ∀ v ∈ Submodule.span ℚ ((H.image (ind q)) : Set (Match q → ℚ)), φ v = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro u hu
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨Y, hYH, rfl⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← hcount_eq w Y, ← hcount_eq z Y, hagree Y hYH, sub_self]
      · exact map_zero φ
      · intro u1 u2 _ _ h1 h2; rw [map_add, h1, h2, add_zero]
      · intro r u _ h1; rw [map_smul, h1, smul_zero]
    have hφX : φ (ind q X) = 0 := hφH (ind q X) (by rw [hHspan]; exact Submodule.subset_span ⟨X, rfl⟩)
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hφX
    simp_rw [sub_mul] at hφX
    rw [Finset.sum_sub_distrib, ← hcount_eq w X, ← hcount_eq z X] at hφX
    exact_mod_cast sub_eq_zero.mp hφX

end PEqualNP.Outside.L_pcx_588_aux

theorem PEqualNP.Outside.L_pcx_588 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 0 < q →
  let V := Fin (2*q)
  let M := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
  let count := fun (w : M → Nat) (X : Finset V) =>
    Finset.univ.sum (fun p : M =>
      if ∀ i : V, i ∈ X ↔ p.val i ∈ X then w p else 0)
  let determines := fun (H : Finset (Finset V)) =>
    ∀ w z : M → Nat, (∀ X ∈ H, count w X = count z X) →
      ∀ X : Finset V, count w X = count z X
  (∀ H : Finset (Finset V), determines H → (2*q).choose q ≤ 2*H.card) ∧
    ∃ H : Finset (Finset V), determines H ∧ 2*H.card = (2*q).choose q ∧
      ∀ X ∈ H, X.card = 2*(q/2) := by
  intro q hq V M count determines
  classical
  have hmain := PEqualNP.Outside.L_pcx_588_aux.main_aux q hq
  have hcount_eq : ∀ (w : M → Nat) (X : Finset V) (iF : Fintype M)
      (d : ∀ p : M, Decidable (PEqualNP.Outside.L_pcx_588_aux.respects q p X)),
      count w X = (@Finset.univ M iF).sum (fun p : M =>
        @ite _ (PEqualNP.Outside.L_pcx_588_aux.respects q p X) (d p) (w p) 0) := by
    intro w X iF d
    dsimp only [count]
    apply Finset.sum_congr (by ext p; simp)
    intro p _
    split_ifs <;> first | rfl | contradiction
  have hdet_iff : ∀ H : Finset (Finset V),
      determines H ↔
        (∀ w z : PEqualNP.Outside.L_pcx_588_aux.Match q → Nat,
          (∀ X ∈ H, Finset.univ.sum (fun p => if PEqualNP.Outside.L_pcx_588_aux.respects q p X then w p else 0) =
            Finset.univ.sum (fun p => if PEqualNP.Outside.L_pcx_588_aux.respects q p X then z p else 0)) →
          ∀ X : Finset V,
            Finset.univ.sum (fun p => if PEqualNP.Outside.L_pcx_588_aux.respects q p X then w p else 0) =
            Finset.univ.sum (fun p => if PEqualNP.Outside.L_pcx_588_aux.respects q p X then z p else 0)) := by
    intro H
    constructor
    · intro hd w z hag X
      rw [← hcount_eq w X _ _, ← hcount_eq z X _ _]
      exact hd w z (fun Y hY => by rw [hcount_eq w Y _ _, hcount_eq z Y _ _]; exact hag Y hY) X
    · intro hd w z hag X
      rw [hcount_eq w X _ _, hcount_eq z X _ _]
      exact hd w z (fun Y hY => by rw [← hcount_eq w Y _ _, ← hcount_eq z Y _ _]; exact hag Y hY) X
  constructor
  · intro H hH
    exact hmain.1 H ((hdet_iff H).mp hH)
  · obtain ⟨H, hHdet, hHcard, hHsz⟩ := hmain.2
    exact ⟨H, (hdet_iff H).mpr hHdet, hHcard, hHsz⟩
