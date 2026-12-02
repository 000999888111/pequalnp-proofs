import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_pcx_608
import PEqualNP.Outside.L_lib_2130

namespace PEqualNP.Outside.L_pcx_610_aux

def rimStep (u v : Fin 3) : ℤ :=
  if (u.val + 1) % 3 = v.val then 1 else -1

theorem rimStep_mod {u v : Fin 3} (h : u ≠ v) :
    (rimStep u v - (v.val : ℤ) + (u.val : ℤ)) % 3 = 0 ∧ (rimStep u v) % 2 = 1 := by
  fin_cases u <;> fin_cases v <;> first | exact False.elim (h rfl) | decide

def rimPath (a : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, rimStep (a i) (a (i + 1))

theorem rimPath_mod (a : ℕ → Fin 3) (n : ℕ) (h : ∀ i < n, a i ≠ a (i + 1)) :
    (rimPath a n - ((a n).val : ℤ) + ((a 0).val : ℤ)) % 3 = 0 ∧
    (rimPath a n - (n : ℤ)) % 2 = 0 := by
  induction n with
  | zero => simp [rimPath]
  | succ n ih =>
    obtain ⟨h3, h2⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨e3, e2⟩ := rimStep_mod (h n (by omega))
    have append : rimPath a (n + 1) = rimPath a n + rimStep (a n) (a (n + 1)) := by
      simp [rimPath, Finset.sum_range_succ]
    rw [append]
    push_cast
    constructor <;> omega

theorem rim_divisible_six (D : ℕ) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    (6 : ℤ) ∣ ∑ i ∈ Finset.range D,
      (rimStep (rim i 0) (rim (i + 1) 0) + rimStep (rim D i) (rim D (i + 1)) -
       rimStep (rim i D) (rim (i + 1) D) - rimStep (rim 0 i) (rim 0 (i + 1))) := by
  have bot := rimPath_mod (fun i => rim i 0) D (fun i hi => (hrim i hi).1)
  have right := rimPath_mod (rim D) D (fun i hi => (hrim i hi).2.2.2)
  have top := rimPath_mod (fun i => rim i D) D (fun i hi => (hrim i hi).2.1)
  have left := rimPath_mod (rim 0) D (fun i hi => (hrim i hi).2.2.1)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  change (6 : ℤ) ∣ rimPath (fun i => rim i 0) D + rimPath (rim D) D -
    rimPath (fun i => rim i D) D - rimPath (rim 0) D
  have h23 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by decide⟩
  apply h23.mul_dvd <;> apply Int.dvd_of_emod_eq_zero <;> omega

theorem rim_around_divisible_six (D : ℕ) (rim : ℕ → ℕ → Fin 3)
    (hrim : ∀ i < D, rim i 0 ≠ rim (i + 1) 0 ∧ rim i D ≠ rim (i + 1) D ∧
      rim 0 i ≠ rim 0 (i + 1) ∧ rim D i ≠ rim D (i + 1)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let step := fun (u v : Fin 3) => if (u.val + 1) % 3 = v.val then (1 : Int) else -1
    let dx := fun (f : ℕ → ℕ → Fin 3) x y => step (f x y) (f (x+1) y)
    let dy := fun (f : ℕ → ℕ → Fin 3) x y => step (f x y) (f x (y+1))
    let around := fun (f : ℕ → ℕ → Fin 3) (x y len : Nat) => ∑ i ∈ Finset.range len,
      (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
    (6 : ℤ) ∣ around rim 0 0 D := by
  simpa [rimStep] using rim_divisible_six D rim hrim

lemma splitSum {F : Type*} [Fintype F] [DecidableEq F] (key : Fin 4 ↪ F)
    (pres : F → ℤ) (z : Fin 4 → ℤ) (A : Finset F) :
    (∑ a ∈ A, Function.extend key z pres a) =
      (∑ i ∈ Finset.univ.filter (fun i => key i ∈ A), z i) +
      ((Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)).filter
        (fun a => a ∈ A)).sum pres := by
  classical
  let free := Finset.univ.filter (fun i => key i ∈ A)
  let fixed := (Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)).filter
    (fun a => a ∈ A)
  have hu : free.image key ∪ fixed = A := by
    ext a
    by_cases ha : a ∈ Finset.univ.image key
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      simp [free, fixed, Finset.mem_image, key.injective.eq_iff]
    · have hn : a ∉ free.image key := fun h => ha ((Finset.image_subset_image (Finset.subset_univ free)) h)
      simp only [Finset.mem_union, hn, false_or, fixed, Finset.mem_filter, Finset.mem_univ, true_and, not_false_eq_true, ha]
  have hd : Disjoint (free.image key) fixed := by
    apply Finset.disjoint_left.mpr
    intro a ha hf
    have hout := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
    exact hout ((Finset.image_subset_image (Finset.subset_univ free)) ha)
  calc
    _ = ∑ a ∈ free.image key ∪ fixed, Function.extend key z pres a := by rw [hu]
    _ = _ := by
      rw [Finset.sum_union hd, Finset.sum_image (fun _ _ _ _ h => key.injective h)]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        exact fun i _ => key.injective.extend_apply z pres i
      · apply Finset.sum_congr rfl
        intro a ha
        apply Function.extend_apply'
        rintro ⟨i, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma sixExact {c : ℤ} (h : 6 ∣ c) : 6 * (c / 6) = c := by
  obtain ⟨n, hn⟩ := h
  omega

lemma totalSix {a b c : ℤ} (h : 6 * (c / 6) = c) :
    6 * (a + b) = c ↔ a = c / 6 - b := by omega

lemma cutSix {a b c : ℤ} (h : 6 * (a + b) ≤ c) :
    a ≤ (c - 6 * b) / 6 := by omega

lemma liftCut {a b c m : ℤ} (h : a ≤ m / 6) (hm : m ≤ c - 6 * b) :
    6 * (a + b) ≤ c := by omega

def fourDecEq : DecidableEq (Fin 4) := inferInstance

lemma fourDecEq_eq : (fun a b : Fin 4 => Classical.propDecidable (a = b)) = fourDecEq :=
  Subsingleton.elim _ _

end PEqualNP.Outside.L_pcx_610_aux

open PEqualNP.Outside.L_pcx_610_aux

theorem PEqualNP.Outside.L_pcx_610 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ s b l : Nat, 2 ≤ s → 0 < b → 2 ≤ l →
  let p := b+l
  let D := s*p+b
  let C := Nat → Nat → Fin 3
  let F := Fin s × Fin s
  let mesh := fun (x y : Nat) => x % p ≤ b ∨ y % p ≤ b
  let legal := fun (f : C) => ∀ x ≤ D, ∀ y ≤ D, mesh x y →
    (x < D → mesh (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < D → mesh x (y+1) → f x y ≠ f x (y+1))
  let step := fun (u v : Fin 3) => if (u.val+1) % 3 = v.val then (1 : Int) else -1
  let dx := fun (f : C) x y => step (f x y) (f (x+1) y)
  let dy := fun (f : C) x y => step (f x y) (f x (y+1))
  let around := fun (f : C) (x y len : Nat) => ∑ i ∈ Finset.range len,
    (dx f (x+i) y + dy f (x+len) (y+i) - dx f (x+i) (y+len) - dy f x (y+i))
  let loc := fun a : F => (a.1.val*p+b, a.2.val*p+b)
  let cells := (Finset.range D) ×ˢ (Finset.range D)
  let region := fun (U : Finset (Nat × Nat)) => U ⊆ cells ∧ ∀ a : F,
    ∀ x < l, ∀ y < l, ((loc a).1+x,(loc a).2+y) ∈ U ↔ loc a ∈ U
  let crossed := fun (U : Finset (Nat × Nat)) (v w : Nat × Nat) =>
    if (v ∈ U ↔ w ∈ U) then (0 : Int) else 1
  let boundary := fun U : Finset (Nat × Nat) => ∑ v ∈ cells,
    ((if v.1+1 < D then crossed U v (v.1+1,v.2) else 0) +
     (if v.2+1 < D then crossed U v (v.1,v.2+1) else 0))
  ∀ rim : C, (∀ i < D, rim i 0 ≠ rim (i+1) 0 ∧ rim i D ≠ rim (i+1) D ∧
    rim 0 i ≠ rim 0 (i+1) ∧ rim D i ≠ rim D (i+1)) →
  let charge := fun U : Finset (Nat × Nat) => boundary U + ∑ i ∈ Finset.range D,
    ((if (i,0) ∈ U then dx rim i 0 else 0) + (if (D-1,i) ∈ U then dy rim D i else 0) -
     (if (i,D-1) ∈ U then dx rim i D else 0) - (if (0,i) ∈ U then dy rim 0 i else 0))
  ∀ (key : Fin 4 ↪ F) (pres : F → ℤ),
  let off := Finset.univ.filter (fun a : F => a ∉ Finset.univ.image key)
  let T := around rim 0 0 D / 6 - off.sum pres
  let mask := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun i : Fin 4 => loc (key i) ∈ U)
  let score := fun U : Finset (Nat × Nat) => charge U - 6 * (off.filter (fun a => loc a ∈ U)).sum pres
  let realizes := fun z : Fin 4 → ℤ => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    (∀ a ∈ off, around f (loc a).1 (loc a).2 l = 6 * pres a) ∧
    ∀ i, around f (loc (key i)).1 (loc (key i)).2 l = 6 * z i
  ∃ pick : Finset (Fin 4) → Finset (Nat × Nat),
    (∀ S, region (pick S) ∧ mask (pick S) = S ∧
      ∀ U, region U → mask U = S → score (pick S) ≤ score U) ∧
    let u := fun S => score (pick S) / 6
    let star := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u ({i,j} : Finset (Fin 4)))
    let triangle := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u (({i,j} : Finset (Fin 4))ᶜ))
    ∀ lo hi : Fin 4 → ℤ, ∀ y : Fin 4 → ℝ,
      ((∑ i, y i) = (T : ℝ) ∧
       (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
       (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
       (∀ i, y i ≤ (((star i - T) / 2 : ℤ) : ℝ) ∧
         (T : ℝ) - y i ≤ ((triangle i / 2 : ℤ) : ℝ))) ↔
      ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
        (∀ j, realizes (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
        ∀ i, y i = ∑ j, w j * (z j i : ℝ)) := by
  classical
  intro s b l hs hb hl p D C F mesh legal step dx dy around loc cells region crossed boundary rim hrim charge key pres off T mask score realizes
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let holes := fun U : Finset (Nat × Nat) => Finset.univ.filter (fun a : F => loc a ∈ U)
  let full := fun x : F → ℤ => ∃ f : C, legal f ∧
    (∀ i ≤ D, f i 0 = rim i 0 ∧ f i D = rim i D ∧ f 0 i = rim 0 i ∧ f D i = rim D i) ∧
    ∀ a : F, around f (loc a).1 (loc a).2 l = 6 * x a
  have base : ∃ big : Finset F → Finset (Nat × Nat),
      (∀ A, region (big A) ∧ holes (big A) = A ∧
        ∀ U, region U → holes U = A → charge (big A) ≤ charge U) ∧
      ∀ x, full x ↔ 6 * (∑ a, x a) = around rim 0 0 D ∧
        ∀ A, 6 * (∑ a ∈ A, x a) ≤ charge (big A) :=
    PEqualNP.Outside.L_lib_2130 s b l hs hb hl rim hrim
  obtain ⟨big, hbig, hcrit⟩ := base
  have hmask (U : Finset (Nat × Nat)) (i : Fin 4) : i ∈ mask U ↔ key i ∈ holes U := by
    simp [mask, holes]
  have mins (S : Finset (Fin 4)) : ∃ V, region V ∧ mask V = S ∧
      ∀ U, region U → mask U = S → score V ≤ score U := by
    let candidates := cells.powerset.filter (fun U => region U ∧ mask U = S)
    have hmember (U) (hU : region U) (hm : mask U = S) : U ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU.1, hU, hm⟩
    let A := S.image key
    have hm : mask (big A) = S := by
      ext i
      rw [hmask, (hbig A).2.1]
      simp [A, Finset.mem_image, key.injective.eq_iff]
    obtain ⟨V, hV, hmin⟩ := Finset.exists_min_image candidates score
      ⟨big A, hmember _ (hbig A).1 hm⟩
    obtain ⟨hr, hm⟩ := (Finset.mem_filter.mp hV).2
    exact ⟨V, hr, hm, fun U hU he => hmin U (hmember U hU he)⟩
  choose pick hregion hpMask hmin using mins
  refine ⟨pick, fun S => ⟨hregion S, hpMask S, hmin S⟩, ?_⟩
  let extend := fun z : Fin 4 → ℤ => Function.extend key z pres
  have atKey (z) (i) : extend z (key i) = z i := key.injective.extend_apply z pres i
  have atOff (z) (a) (ha : a ∈ off) : extend z a = pres a := by
    apply Function.extend_apply'
    rintro ⟨i, rfl⟩
    exact (Finset.mem_filter.mp ha).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have realize (z) : realizes z ↔ full (extend z) := by
    constructor
    · rintro ⟨f, hlegal, hboundary, hfixed, hfree⟩
      refine ⟨f, hlegal, hboundary, fun a => ?_⟩
      by_cases ha : a ∈ Finset.univ.image key
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        simpa only [atKey] using hfree i
      · have h : a ∈ off := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        simpa only [atOff z a h] using hfixed a h
    · rintro ⟨f, hlegal, hboundary, hall⟩
      exact ⟨f, hlegal, hboundary, fun a ha => (hall a).trans (by rw [atOff z a ha]),
        fun i => (hall (key i)).trans (by rw [atKey])⟩
  have total (z) : (∑ a, extend z a) = (∑ i, z i) + off.sum pres := by
    simpa [extend, off] using PEqualNP.Outside.L_pcx_610_aux.splitSum key pres z Finset.univ
  have onRegion (z) (U : Finset (Nat × Nat)) :
      (∑ a ∈ holes U, extend z a) = (mask U).sum z + (off.filter (fun a => loc a ∈ U)).sum pres := by
    simpa [extend, holes, mask, off] using PEqualNP.Outside.L_pcx_610_aux.splitSum key pres z (holes U)
  have regionCuts (x : F → ℤ) : full x ↔ 6 * (∑ a, x a) = around rim 0 0 D ∧
      ∀ U, region U → 6 * (∑ a ∈ holes U, x a) ≤ charge U := by
    rw [hcrit]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun U hu => le_trans (h (holes U)) ((hbig (holes U)).2.2 U hu rfl)⟩
    · rintro ⟨ht, h⟩
      exact ⟨ht, fun A => by simpa only [(hbig A).2.1] using h (big A) (hbig A).1⟩
  have hwind : 6 * (around rim 0 0 D / 6) = around rim 0 0 D := by
    exact sixExact (rim_around_divisible_six D rim hrim)
  have project (z) : realizes z ↔ (∑ i, z i) = T ∧
      ∀ S : Finset (Fin 4), S.sum z ≤ score (pick S) / 6 := by
    rw [realize, regionCuts, total]
    constructor
    · rintro ⟨ht, h⟩
      refine ⟨(totalSix hwind).mp ht, fun S => ?_⟩
      have hc := h (pick S) (hregion S)
      rw [onRegion, hpMask] at hc
      exact cutSix hc
    · rintro ⟨ht, h⟩
      refine ⟨(totalSix hwind).mpr ht, fun U hu => ?_⟩
      rw [onRegion]
      have hc := h (mask U)
      have hm := hmin (mask U) U hu rfl
      exact liftCut hc hm
  intro u star triangle lo hi y
  simp only [project, star, triangle]
  rw [fourDecEq_eq]
  exact PEqualNP.Outside.L_pcx_608 T u lo hi y
