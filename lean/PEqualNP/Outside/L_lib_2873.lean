import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2873

theorem private_half {n q : ℕ} (u v : Fin q → Fin n) (T : Finset (Fin n)) (F : Finset (Fin q))
    (hT : ∀ x ∈ T, ∃ e ∈ F, x = u e ∨ x = v e) :
    ∃ R : Finset (Fin n), R ⊆ T ∧ T.card ≤ 2 * R.card ∧
      ∀ x ∈ R, ∃ e ∈ F, (x = u e ∨ x = v e) ∧ ∀ y ∈ R, (y = u e ∨ y = v e) → y = x := by
  classical
  let cut := fun c : Fin n → Bool => F.filter (fun e => c (u e) ≠ c (v e))
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Bool))
    (fun c => (cut c).card) Finset.univ_nonempty
  have key : ∀ x ∈ T, ∃ e ∈ F, (x = u e ∨ x = v e) ∧
      ∀ y ∈ T, (y = u e ∨ y = v e) → c y = c x → y = x := by
    intro x hx
    by_contra hno
    push Not at hno
    obtain ⟨e0, he0, hx0⟩ := hT x hx
    have other : ∀ e ∈ F, (x = u e ∨ x = v e) → c (u e) = c (v e) ∧
        ∀ c' : Fin n → Bool, c' = Function.update c x (!c x) → c' (u e) ≠ c' (v e) := by
      intro e he hxe
      obtain ⟨y, -, hye, hcy, hne⟩ := hno e he hxe
      have : (u e = x ∧ v e = y) ∨ (u e = y ∧ v e = x) := by
        rcases hxe with h1 | h1 <;> rcases hye with h2 | h2
        · exact absurd (h2.trans h1.symm) hne
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact absurd (h2.trans h1.symm) hne
      rcases this with ⟨a, b⟩ | ⟨a, b⟩
      · refine ⟨by rw [a, b, hcy], fun c' hc' => ?_⟩
        rw [a, b, hc', Function.update_self, Function.update_of_ne hne, hcy]
        cases c x <;> simp
      · refine ⟨by rw [a, b, hcy], fun c' hc' => ?_⟩
        rw [a, b, hc', Function.update_self, Function.update_of_ne hne, hcy]
        cases c x <;> simp
    have hss : cut c ⊂ cut (Function.update c x (!c x)) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨e0, ?_, ?_⟩
        · exact Finset.mem_filter.2 ⟨he0, (other e0 he0 hx0).2 _ rfl⟩
        · intro h
          exact (Finset.mem_filter.1 h).2 (other e0 he0 hx0).1
      · intro e he
        obtain ⟨heF, hne⟩ := Finset.mem_filter.1 he
        have hnx : ¬ (x = u e ∨ x = v e) := fun h => hne (other e heF h).1
        push Not at hnx
        refine Finset.mem_filter.2 ⟨heF, ?_⟩
        rw [Function.update_of_ne (Ne.symm hnx.1), Function.update_of_ne (Ne.symm hnx.2)]
        exact hne
    exact absurd (hc _ (Finset.mem_univ _)) (not_le.2 (Finset.card_lt_card hss))
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun x => c x = true)
  have half : ∃ b : Bool, T.card ≤ 2 * (T.filter (fun x => c x = b)).card := by
    have e : T.filter (fun x => ¬ c x = true) = T.filter (fun x => c x = false) :=
      Finset.filter_congr (fun x _ => by simp)
    rw [e] at hsum
    by_cases h : T.card ≤ 2 * (T.filter (fun x => c x = true)).card
    · exact ⟨true, h⟩
    · exact ⟨false, by omega⟩
  obtain ⟨b, hb⟩ := half
  refine ⟨T.filter (fun x => c x = b), Finset.filter_subset _ _, hb, fun x hx => ?_⟩
  obtain ⟨hxT, hxb⟩ := Finset.mem_filter.1 hx
  obtain ⟨e, he, hxe, h⟩ := key x hxT
  refine ⟨e, he, hxe, fun y hy hye => ?_⟩
  obtain ⟨hyT, hyb⟩ := Finset.mem_filter.1 hy
  exact h y hyT hye (hyb.trans hxb.symm)

theorem arith1 {a b c d : ℕ} (h1 : a ≤ b + 1) (h2 : b ≤ c) (h3 : c = d) : a ≤ 1 + d := by
  omega

theorem arith2 {h t r : ℕ} (h1 : h ≤ t) (h2 : t ≤ 2 * r) : (h+1)/2 ≤ r := by
  omega

end PEqualNP.Outside.L_lib_2873

theorem PEqualNP.Outside.L_lib_2873 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n q : ℕ, 0 < n →
  let V := Fin n
  let E := Fin q
  ∀ u v : E → V,
  let K := V ⊕ E
  let touches := fun (i : V) (e : E) => i = u e ∨ i = v e
  let ok := fun D : Finset K => ∀ e : E, Sum.inr e ∈ D →
    Sum.inl (u e) ∉ D ∧ Sum.inl (v e) ∉ D
  let outward := fun A : Finset K => Finset.univ.filter (fun i : V =>
    Sum.inl i ∈ A ∧ ∃ e : E, touches i e ∧ Sum.inr e ∉ A)
  let count := fun A : Finset K =>
    (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => ok (X ∪ Y)))).card
  ∀ A : Finset K, count A ≤ 1+2^((outward A).card+(outward Aᶜ).card) ∧
    ∀ S : Finset V,
      let h := max ((outward A ∩ S).card) ((outward Aᶜ ∩ S).card)
      let I := Fin ((h+1)/2)
      ∃ (x : I → V) (f : I → E) (side : Bool), Function.Injective x ∧ Function.Injective f ∧
        (∀ i, x i ∈ S ∧ ((Sum.inl (x i) ∈ A) ↔ side = true) ∧
          ((Sum.inr (f i) ∈ A) ↔ side = false)) ∧
        ∀ i j, touches (x i) (f j) ↔ i = j) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n q _ V E u v K touches ok outward count A
  have mem_out : ∀ (B : Finset K) (i : V), i ∈ outward B ↔
      Sum.inl i ∈ B ∧ ∃ e : E, touches i e ∧ Sum.inr e ∉ B := by
    intro B i
    simp only [outward, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · let row := fun X : Finset K => Aᶜ.powerset.filter (fun Y => ok (X ∪ Y))
    let σ := fun X : Finset K =>
      ((outward A).filter (fun i => Sum.inl i ∈ X),
       (outward Aᶜ).filter (fun i => ∃ e : E, touches i e ∧ Sum.inr e ∈ X))
    have okiff : ∀ D : Finset K, ok D ↔
        ∀ (i : V) (e : E), touches i e → Sum.inr e ∈ D → Sum.inl i ∈ D → False := by
      intro D
      constructor
      · intro h i e t he hi
        rcases t with t | t
        · exact (h e he).1 (t ▸ hi)
        · exact (h e he).2 (t ▸ hi)
      · intro h e he
        exact ⟨fun hi => h _ e (Or.inl rfl) he hi, fun hi => h _ e (Or.inr rfl) he hi⟩
    have transfer : ∀ X1 X2 Y : Finset K, X1 ⊆ A → X2 ⊆ A → Y ⊆ Aᶜ → ok X2 → σ X1 = σ X2 →
        ok (X1 ∪ Y) → ok (X2 ∪ Y) := by
      intro X1 X2 Y _ h2 hY ok2 hs h1
      rw [okiff] at h1 ok2 ⊢
      intro i e t he hi
      rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 hi with hi | hi
      · exact ok2 i e t he hi
      · have hout : i ∈ outward Aᶜ := (mem_out _ _).2
          ⟨hY hi, e, t, fun h => Finset.mem_compl.1 h (h2 he)⟩
        have : i ∈ (σ X2).2 := Finset.mem_filter.2 ⟨hout, e, t, he⟩
        rw [← hs] at this
        obtain ⟨-, e', t', he'⟩ := Finset.mem_filter.1 this
        exact h1 i e' t' (Finset.mem_union_left _ he') (Finset.mem_union_right _ hi)
      · have hout : i ∈ outward A := (mem_out _ _).2
          ⟨h2 hi, e, t, Finset.mem_compl.1 (hY he)⟩
        have : i ∈ (σ X2).1 := Finset.mem_filter.2 ⟨hout, hi⟩
        rw [← hs] at this
        exact h1 i e t (Finset.mem_union_right _ he)
          (Finset.mem_union_left _ (Finset.mem_filter.1 this).2)
      · exact h1 i e t (Finset.mem_union_right _ he) (Finset.mem_union_right _ hi)
    let P := (outward A).powerset ×ˢ (outward Aᶜ).powerset
    let g := fun s : Finset V × Finset V =>
      if h : ∃ X : Finset K, X ⊆ A ∧ ok X ∧ σ X = s then row h.choose else ∅
    have sub : A.powerset.image row ⊆ insert ∅ (P.image g) := by
      intro r hr
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hr
      rw [Finset.mem_powerset] at hX
      by_cases hok : ok X
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_image.2 ⟨σ X, ?_, ?_⟩
        · exact Finset.mem_product.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
            Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
        · have h : ∃ X' : Finset K, X' ⊆ A ∧ ok X' ∧ σ X' = σ X := ⟨X, hX, hok, rfl⟩
          obtain ⟨h1, h2, h3⟩ := h.choose_spec
          simp only [g, dif_pos h]
          refine Finset.filter_congr (fun Y hY => ?_)
          rw [Finset.mem_powerset] at hY
          exact ⟨transfer _ _ _ h1 hX hY hok h3, transfer _ _ _ hX h1 hY h2 h3.symm⟩
      · apply Finset.mem_insert.2
        left
        refine Finset.filter_eq_empty_iff.2 (fun Y _ h => hok ?_)
        rw [okiff] at h ⊢
        exact fun i e t he hi =>
          h i e t (Finset.mem_union_left _ he) (Finset.mem_union_left _ hi)
    have hP : P.card = 2^((outward A).card+(outward Aᶜ).card) := by
      simp only [P, Finset.card_product, Finset.card_powerset, pow_add]
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have h2 : (P.image g).card ≤ P.card := Finset.card_image_le
    exact PEqualNP.Outside.L_lib_2873.arith1 this h2 hP
  · intro S h I
    have bank : ∃ (side : Bool) (T : Finset V), h ≤ T.card ∧ ∀ x ∈ T, x ∈ S ∧
        ((Sum.inl x ∈ A) ↔ side = true) ∧
        ∃ e : E, touches x e ∧ ((Sum.inr e ∈ A) ↔ side = false) := by
      rcases le_total ((outward Aᶜ ∩ S).card) ((outward A ∩ S).card) with hle | hle
      · refine ⟨true, outward A ∩ S, max_le le_rfl hle, fun x hx => ?_⟩
        obtain ⟨ho, hS⟩ := Finset.mem_inter.1 hx
        obtain ⟨hA, e, t, he⟩ := (mem_out _ _).1 ho
        exact ⟨hS, by simp [hA], e, t, by simp [he]⟩
      · refine ⟨false, outward Aᶜ ∩ S, max_le hle le_rfl, fun x hx => ?_⟩
        obtain ⟨ho, hS⟩ := Finset.mem_inter.1 hx
        obtain ⟨hA, e, t, he⟩ := (mem_out _ _).1 ho
        rw [Finset.mem_compl] at hA he
        exact ⟨hS, by simp [hA], e, t, by simp [not_not.1 he]⟩
    obtain ⟨side, T, hcard, hT⟩ := bank
    obtain ⟨R, hRT, hR, hpriv⟩ := PEqualNP.Outside.L_lib_2873.private_half u v T
      (Finset.univ.filter (fun e : E => (Sum.inr e ∈ A) ↔ side = false)) (fun x hx => by
        obtain ⟨-, -, e, t, he⟩ := hT x hx
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, t⟩)
    have hle : (h+1)/2 ≤ R.card := PEqualNP.Outside.L_lib_2873.arith2 hcard hR
    let x : I → V := fun i => (R.equivFin.symm (Fin.castLE hle i)).val
    have hxR : ∀ i, x i ∈ R := fun i => (R.equivFin.symm (Fin.castLE hle i)).property
    have xinj : Function.Injective x := by
      intro i j hij
      exact Fin.castLE_injective hle (R.equivFin.symm.injective (Subtype.ext hij))
    choose f hfF hft hfp using fun i => hpriv (x i) (hxR i)
    have iff : ∀ i j, touches (x i) (f j) ↔ i = j := by
      intro i j
      constructor
      · intro t
        exact xinj (hfp j (x i) (hxR i) t)
      · rintro rfl
        exact hft i
    refine ⟨x, f, side, xinj, ?_, fun i => ?_, iff⟩
    · intro i j hij
      exact (iff i j).1 (hij ▸ hft i)
    · obtain ⟨hS, hA, -⟩ := hT (x i) (hRT (hxR i))
      exact ⟨hS, hA, (Finset.mem_filter.1 (hfF i)).2⟩
