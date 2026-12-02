import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_572

open Relation

variable {n : ℕ}

def Ed (a : Equiv.Perm (Fin n)) (B : Finset (Fin n × Fin n)) (x y : Fin n) : Prop :=
  (x, a y) ∈ B

theorem ed_mono {a : Equiv.Perm (Fin n)} {B B' : Finset (Fin n × Fin n)} (h : B ⊆ B') :
    Ed a B ≤ Ed a B' := fun _ _ hx => h hx

theorem rtg_mono {a : Equiv.Perm (Fin n)} {B B' : Finset (Fin n × Fin n)} (h : B ⊆ B')
    {x y : Fin n} (hxy : ReflTransGen (Ed a B) x y) : ReflTransGen (Ed a B') x y :=
  ReflTransGen.mono (ed_mono h) x y hxy

theorem cyc {r : Fin n → Fin n → Prop} {t g : Fin n} (h1 : ReflTransGen r t g)
    (h2 : ReflTransGen r g t) (hg : g ≠ t) : TransGen r t t := by
  rcases reflTransGen_iff_eq_or_transGen.mp h1 with h | h
  · exact absurd h hg
  · exact h.trans_left h2

theorem ed_insert [DecidableEq (Fin n × Fin n)] {a : Equiv.Perm (Fin n)} {B : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    {x y : Fin n} (h : Ed a (insert e B) x y) : (x = e.1 ∧ y = a.symm e.2) ∨ Ed a B x y := by
  unfold Ed at h ⊢
  rcases Finset.mem_insert.mp h with h | h
  · left
    subst h
    simp
  · right
    exact h

theorem ed_self [DecidableEq (Fin n × Fin n)] {a : Equiv.Perm (Fin n)} {B : Finset (Fin n × Fin n)} {e : Fin n × Fin n} :
    Ed a (insert e B) e.1 (a.symm e.2) := by
  simp [Ed]

theorem pm_of_tg (a : Equiv.Perm (Fin n)) (t : Fin n) (B : Finset (Fin n × Fin n))
    (hM : ∀ r, r ≠ t → (r, a r) ∈ B) (h : TransGen (Ed a B) t t) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, (i, e i) ∈ B := by
  classical
  let N : Fin n → Finset (Fin n) := fun r => Finset.univ.filter (fun c => (r, c) ∈ B)
  have hall : ∀ X : Finset (Fin n), X.card ≤ (X.biUnion N).card := by
    intro X
    have sub : (X.erase t).image a ⊆ X.biUnion N := by
      intro c hc
      simp only [Finset.mem_image, Finset.mem_erase] at hc
      obtain ⟨r, ⟨hrt, hrX⟩, rfl⟩ := hc
      simp only [Finset.mem_biUnion, N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hrX, hM r hrt⟩
    have hcard : ((X.erase t).image a).card = (X.erase t).card :=
      Finset.card_image_of_injective _ a.injective
    by_cases htX : t ∈ X
    · by_contra hlt
      push_neg at hlt
      have hcX : (X.erase t).card = X.card - 1 := Finset.card_erase_of_mem htX
      have hpos : 0 < X.card := Finset.card_pos.mpr ⟨t, htX⟩
      have heq : (X.erase t).image a = X.biUnion N :=
        Finset.eq_of_subset_of_card_le sub (by omega)
      have step : ∀ w z, w ∈ X → Ed a B w z → z ∈ X.erase t := by
        intro w z hw hwz
        have hz : a z ∈ X.biUnion N := by
          simp only [Finset.mem_biUnion, N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w, hw, hwz⟩
        rw [← heq, Finset.mem_image] at hz
        obtain ⟨r, hr, hra⟩ := hz
        rwa [← a.injective hra]
      have clos : ∀ z, TransGen (Ed a B) t z → z ∈ X.erase t := by
        intro z hz
        induction hz with
        | single h => exact step _ _ htX h
        | tail _ h ih => exact step _ _ (Finset.mem_of_mem_erase ih) h
      exact (Finset.notMem_erase t X) (clos t h)
    · have he : X.erase t = X := Finset.erase_eq_of_notMem htX
      rw [he] at sub hcard
      rw [← hcard]
      exact Finset.card_le_card sub
  obtain ⟨f, hf, hfN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun i => ?_⟩
  have := hfN i
  simpa [N] using this

theorem tg_of_pm (a : Equiv.Perm (Fin n)) (t : Fin n) (B : Finset (Fin n × Fin n))
    (e : Equiv.Perm (Fin n)) (he : ∀ i, (i, e i) ∈ B) : TransGen (Ed a B) t t := by
  have hstep : ∀ x, Ed a B x ((a⁻¹ * e) x) := by
    intro x
    simpa [Ed] using he x
  have key : ∀ k : ℕ, TransGen (Ed a B) t (((a⁻¹ * e) ^ (k+1)) t) := by
    intro k
    induction k with
    | zero => simpa using TransGen.single (hstep t)
    | succ k ih =>
      have hk : ((a⁻¹ * e) ^ (k+1+1)) t = (a⁻¹ * e) (((a⁻¹ * e) ^ (k+1)) t) := by
        rw [pow_succ' (a⁻¹ * e) (k+1), Equiv.Perm.mul_apply]
      rw [hk]
      exact ih.tail (hstep _)
  have hpos : 0 < orderOf (a⁻¹ * e) := orderOf_pos _
  have := key (orderOf (a⁻¹ * e) - 1)
  rwa [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, Equiv.Perm.one_apply] at this

theorem split [DecidableEq (Fin n × Fin n)] {a : Equiv.Perm (Fin n)} {B : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    {x z : Fin n} (h : TransGen (Ed a (insert e B)) x z) :
    TransGen (Ed a B) x z ∨
      (ReflTransGen (Ed a B) x e.1 ∧ ReflTransGen (Ed a (insert e B)) (a.symm e.2) z) := by
  induction h with
  | single h =>
    rcases ed_insert h with ⟨h1, h2⟩ | h
    · right
      rw [← h1, ← h2]
      exact ⟨ReflTransGen.refl, ReflTransGen.refl⟩
    · left
      exact TransGen.single h
  | tail hxw h ih =>
    rcases ih with ih | ⟨ih1, ih2⟩
    · rcases ed_insert h with ⟨h1, h2⟩ | h
      · right
        rw [← h1, ← h2]
        exact ⟨ih.to_reflTransGen, ReflTransGen.refl⟩
      · left
        exact ih.tail h
    · right
      exact ⟨ih1, ih2.tail h⟩

theorem firstu [DecidableEq (Fin n × Fin n)] {a : Equiv.Perm (Fin n)} {B : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    {x z : Fin n} (h : ReflTransGen (Ed a (insert e B)) x z) :
    ReflTransGen (Ed a B) x z ∨ ReflTransGen (Ed a B) x e.1 := by
  induction h with
  | refl => exact Or.inl ReflTransGen.refl
  | tail _ h ih =>
    rcases ih with ih | ih
    · rcases ed_insert h with ⟨h1, _⟩ | h
      · right
        rw [← h1]
        exact ih
      · left
        exact ih.tail h
    · right
      exact ih

theorem lastu [DecidableEq (Fin n × Fin n)] {a : Equiv.Perm (Fin n)} {B : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    {x z : Fin n} (h : ReflTransGen (Ed a (insert e B)) x z) :
    ReflTransGen (Ed a B) x z ∨ ReflTransGen (Ed a B) (a.symm e.2) z := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact Or.inl ReflTransGen.refl
  | head h _ ih =>
    rcases ih with ih | ih
    · rcases ed_insert h with ⟨_, h2⟩ | h
      · right
        rw [← h2]
        exact ih
      · left
        exact ReflTransGen.head h ih
    · right
      exact ih

theorem core [DecidableEq (Fin n × Fin n)] (a : Equiv.Perm (Fin n)) (t : Fin n) (F : Finset (Fin n × Fin n))
    (Ar Lc Rc Sc : Fin n → Prop)
    (hF : ∀ r c, (r, c) ∈ F → (Ar r → Lc c) ∧ (¬ Ar r → Rc c))
    (hLR : ∀ c, Lc c → Rc c → Sc c)
    (hM : ∀ r, r ≠ t → (r, a r) ∈ F)
    (e f : Fin n × Fin n) (he : Ar e.1 ∧ Lc e.2) (hf : ¬ Ar f.1)
    (hne : ¬ TransGen (Ed a (insert e F)) t t)
    (h1 : ReflTransGen (Ed a F) t e.1)
    (h2 : ReflTransGen (Ed a (insert f F)) (a.symm e.2) t) :
    ∃ g, ¬ Ar g ∧ g ≠ t ∧ Sc (a g) ∧ ReflTransGen (Ed a (insert e F)) t g ∧
      ReflTransGen (Ed a (insert f F)) g t := by
  have sub : F ⊆ insert e F := Finset.subset_insert _ _
  have hw0 : TransGen (Ed a (insert e F)) t (a.symm e.2) :=
    TransGen.tail' (rtg_mono sub h1) ed_self
  have fin : ∀ w, ¬ Ar w → Lc (a w) → TransGen (Ed a (insert e F)) t w →
      ReflTransGen (Ed a (insert f F)) w t → ∃ g, ¬ Ar g ∧ g ≠ t ∧ Sc (a g) ∧
      ReflTransGen (Ed a (insert e F)) t g ∧ ReflTransGen (Ed a (insert f F)) g t := by
    intro w hA hL ht hw
    have hwt : w ≠ t := by
      rintro rfl
      exact hne ht
    exact ⟨w, hA, hwt, hLR _ hL ((hF _ _ (hM w hwt)).2 hA), ht.to_reflTransGen, hw⟩
  by_cases hA0 : Ar (a.symm e.2)
  · have key : ∀ w, ReflTransGen (Ed a (insert f F)) w t → Ar w →
        TransGen (Ed a (insert e F)) t w → ∃ g, ¬ Ar g ∧ g ≠ t ∧ Sc (a g) ∧
        ReflTransGen (Ed a (insert e F)) t g ∧ ReflTransGen (Ed a (insert f F)) g t := by
      intro w hw
      induction hw using ReflTransGen.head_induction_on with
      | refl =>
        intro _ ht
        exact absurd ht hne
      | @head w w' hww' hw't ih =>
        intro hA ht
        rcases ed_insert hww' with ⟨h1', _⟩ | hE
        · exact absurd (h1' ▸ hA) hf
        · have ht' := ht.tail (ed_mono sub _ _ hE)
          have hL := (hF _ _ hE).1 hA
          by_cases hA' : Ar w'
          · exact ih hA' ht'
          · exact fin _ hA' hL ht' hw't
    exact key _ h2 hA0 hw0
  · exact fin _ hA0 (by simpa using he.2) hw0 h2

theorem label [DecidableEq (Fin n × Fin n)] (a : Equiv.Perm (Fin n)) (t : Fin n) (F : Finset (Fin n × Fin n))
    (e f1 f2 : Fin n × Fin n)
    (n0 : ¬ TransGen (Ed a (insert e F)) t t) (n1 : ¬ TransGen (Ed a (insert f1 F)) t t)
    (n2 : ¬ TransGen (Ed a (insert f2 F)) t t) (g g' : Fin n) (hg : g ≠ t) (hg' : g' ≠ t)
    (a1 : ReflTransGen (Ed a (insert e F)) t g') (a2 : ReflTransGen (Ed a (insert f1 F)) g' t)
    (b1 : ReflTransGen (Ed a (insert e F)) g t) (b2 : ReflTransGen (Ed a (insert f2 F)) t g) :
    False := by
  rcases firstu a1 with c | c
  · exact n1 (cyc (rtg_mono (Finset.subset_insert _ _) c) a2 hg')
  · rcases lastu b1 with d | d
    · exact n2 (cyc b2 (rtg_mono (Finset.subset_insert _ _) d) hg)
    · apply n0
      exact TransGen.trans_right (rtg_mono (Finset.subset_insert _ _) c)
        (TransGen.head' ed_self (rtg_mono (Finset.subset_insert _ _) d))

theorem rcol [DecidableEq (Fin n × Fin n)] (a : Equiv.Perm (Fin n)) (t : Fin n) (F : Finset (Fin n × Fin n))
    (Ar Lc Rc Sc : Fin n → Prop)
    (hF : ∀ r c, (r, c) ∈ F → (Ar r → Lc c) ∧ (¬ Ar r → Rc c))
    (hLR : ∀ c, Lc c → Rc c → Sc c)
    (hM : ∀ r, r ≠ t → (r, a r) ∈ F)
    (e f : Fin n × Fin n) (hf : ¬ Ar f.1) (ht : Ar t)
    (n0 : ¬ TransGen (Ed a (insert e F)) t t) (g : Fin n) (hg : g ≠ t)
    (h1 : ReflTransGen (Ed a (insert f F)) t g) (h2 : ReflTransGen (Ed a (insert e F)) g t) :
    ∃ y, ¬ Ar y ∧ y ≠ t ∧ Sc (a y) ∧ ReflTransGen (Ed a F) t y := by
  have key : ∀ z, ReflTransGen (Ed a (insert f F)) t z →
      (Ar z ∧ ReflTransGen (Ed a F) t z) ∨
      ∃ y, ¬ Ar y ∧ y ≠ t ∧ Sc (a y) ∧ ReflTransGen (Ed a F) t y := by
    intro z hz
    induction hz with
    | refl => exact Or.inl ⟨ht, ReflTransGen.refl⟩
    | @tail w z _ hwz ih =>
      rcases ih with ⟨hA, hr⟩ | hy
      · rcases ed_insert hwz with ⟨h1', _⟩ | hE
        · exact absurd (h1' ▸ hA) hf
        · have hr' := hr.tail hE
          have hL := (hF _ _ hE).1 hA
          by_cases hz : Ar z
          · exact Or.inl ⟨hz, hr'⟩
          · have hzt : z ≠ t := by
              rintro rfl
              exact hz ht
            exact Or.inr ⟨z, hz, hzt, hLR _ hL ((hF _ _ (hM z hzt)).2 hz), hr'⟩
      · exact Or.inr hy
  rcases key g h1 with ⟨_, hr⟩ | hy
  · exact absurd (cyc (rtg_mono (Finset.subset_insert _ _) hr) h2 hg) n0
  · exact hy

theorem zcol [DecidableEq (Fin n × Fin n)] (a : Equiv.Perm (Fin n)) (t : Fin n) (F : Finset (Fin n × Fin n))
    (Ar Lc Rc Sc : Fin n → Prop)
    (hF : ∀ r c, (r, c) ∈ F → (Ar r → Lc c) ∧ (¬ Ar r → Rc c))
    (hLR : ∀ c, Lc c → Rc c → Sc c)
    (hM : ∀ r, r ≠ t → (r, a r) ∈ F)
    (e : Fin n × Fin n) (he : Ar e.1 ∧ Lc e.2) (hat : ¬ Lc (a t))
    (g : Fin n) (hg : Ar g) (hgt : g ≠ t) (h : ReflTransGen (Ed a (insert e F)) g t) :
    ∃ y, ¬ Ar y ∧ y ≠ t ∧ Sc (a y) ∧ ReflTransGen (Ed a F) y t := by
  have key : ∀ x, ReflTransGen (Ed a (insert e F)) x t → x = t ∨
      (¬ Ar x ∧ ReflTransGen (Ed a F) x t) ∨
      ∃ y, ¬ Ar y ∧ y ≠ t ∧ Sc (a y) ∧ ReflTransGen (Ed a F) y t := by
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head x w hxw _ ih =>
      have hedge : (Ar x → Lc (a w)) ∧ (¬ Ar x → Ed a F x w) := by
        rcases ed_insert hxw with ⟨h1', h2'⟩ | hE
        · refine ⟨fun _ => ?_, fun hx => absurd (h1' ▸ he.1) hx⟩
          rw [h2']
          simpa using he.2
        · exact ⟨(hF _ _ hE).1, fun _ => hE⟩
      by_cases hwt : w = t
      · subst hwt
        by_cases hx : Ar x
        · exact absurd (hedge.1 hx) hat
        · exact Or.inr (Or.inl ⟨hx, ReflTransGen.single (hedge.2 hx)⟩)
      · rcases ih with ih | ⟨hAw, hr⟩ | hy
        · exact absurd ih hwt
        · by_cases hx : Ar x
          · exact Or.inr (Or.inr ⟨w, hAw, hwt,
              hLR _ (hedge.1 hx) ((hF _ _ (hM w hwt)).2 hAw), hr⟩)
          · exact Or.inr (Or.inl ⟨hx, ReflTransGen.head (hedge.2 hx) hr⟩)
        · exact Or.inr (Or.inr hy)
  rcases key g h with h' | ⟨h', _⟩ | hy
  · exact absurd h' hgt
  · exact absurd hg h'
  · exact hy

theorem panel (a : Equiv.Perm (Fin n)) (t : Fin n) (A C I : Finset (Fin n))
    (h : ∀ r ∈ A, r ≠ t → a r ∈ C ∨ a r ∈ I) :
    A.card + (if a t ∈ C then 1 else 0) ≤ C.card + I.card + (if t ∈ A then 1 else 0) := by
  classical
  have sub : (A.erase t).image a ⊆ C.erase (a t) ∪ I := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_erase] at hc
    obtain ⟨r, ⟨hrt, hrA⟩, rfl⟩ := hc
    rcases h r hrA hrt with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun he => hrt (a.injective he), h'⟩)
    · exact Finset.mem_union_right _ h'
  have h1 := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ a.injective] at h1
  have h3 := h1.trans (Finset.card_union_le (C.erase (a t)) I)
  by_cases htA : t ∈ A <;> by_cases hC : a t ∈ C
  · rw [Finset.card_erase_of_mem htA, Finset.card_erase_of_mem hC] at h3
    have := Finset.card_pos.mpr ⟨t, htA⟩
    have := Finset.card_pos.mpr ⟨a t, hC⟩
    simp only [htA, hC, ite_true]
    omega
  · rw [Finset.card_erase_of_mem htA, Finset.erase_eq_of_notMem hC] at h3
    have := Finset.card_pos.mpr ⟨t, htA⟩
    simp only [htA, hC, ite_true, ite_false]
    omega
  · rw [Finset.erase_eq_of_notMem htA, Finset.card_erase_of_mem hC] at h3
    have := Finset.card_pos.mpr ⟨a t, hC⟩
    simp only [htA, hC, ite_true, ite_false]
    omega
  · rw [Finset.erase_eq_of_notMem htA, Finset.erase_eq_of_notMem hC] at h3
    simp only [htA, hC, ite_false]
    omega

theorem extra {α : Type*} [DecidableEq α] (X O : Finset α) (hXO : X ⊆ O) (b1 b2 : Prop)
    [Decidable b1] [Decidable b2] (R1 R2 : α → Prop)
    (hu : b1 → ∃ u ∈ O, u ∉ X ∧ R1 u) (hv : b2 → ∃ v ∈ O, v ∉ X ∧ R2 v)
    (hd : ∀ u v, R1 u → R2 v → u ≠ v) :
    X.card + (if b1 then 1 else 0) + (if b2 then 1 else 0) ≤ O.card := by
  by_cases h1 : b1 <;> by_cases h2 : b2
  · obtain ⟨u, huO, huX, hu1⟩ := hu h1
    obtain ⟨v, hvO, hvX, hv2⟩ := hv h2
    have hne := hd u v hu1 hv2
    have hs : insert u (insert v X) ⊆ O := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact huO
      · exact hvO
      · exact hXO hz
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem (by simp [hne, huX]),
      Finset.card_insert_of_notMem hvX] at this
    simp only [h1, h2, ite_true]
    omega
  · obtain ⟨u, huO, huX, _⟩ := hu h1
    have hs : insert u X ⊆ O := Finset.insert_subset huO hXO
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem huX] at this
    simp only [h1, h2, ite_true, ite_false]
    omega
  · obtain ⟨v, hvO, hvX, _⟩ := hv h2
    have hs : insert v X ⊆ O := Finset.insert_subset hvO hXO
    have := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hvX] at this
    simp only [h1, h2, ite_true, ite_false]
    omega
  · have := Finset.card_le_card hXO
    simp only [h1, h2, ite_false]
    omega

theorem exists_finset_iff {α : Type*} [Fintype α] (p : α → Prop) :
    ∃ s : Finset α, ∀ x, x ∈ s ↔ p x :=
  ⟨@Finset.filter _ p (Classical.decPred p) Finset.univ, fun x => by simp⟩

theorem exists_family_iff {α β : Type*} [Fintype α] (p : β → α → Prop) :
    ∃ U : β → Finset α, ∀ b x, x ∈ U b ↔ p b x :=
  ⟨fun b => (exists_finset_iff (p b)).choose,
    fun b => (exists_finset_iff (p b)).choose_spec⟩

end PEqualNP.Outside.L_pcx_572

open Relation
open PEqualNP.Outside.L_pcx_572

theorem PEqualNP.Outside.L_pcx_572 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n p q : Nat) (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
  (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n)
  (a : Equiv.Perm (Fin n)) (t : Fin n),
  let S := Finset.univ \ (C ∪ J)
  let k := A.card - C.card
  let left := A.product (C ∪ S)
  let right := (Finset.univ \ A).product (J ∪ S)
  let pm := fun (B : Finset (Fin n × Fin n)) =>
    ∃ e : Equiv.Perm (Fin n), ∀ i, (i,e i) ∈ B
  Disjoint C J → C.card ≤ A.card → k ≤ S.card →
  Function.Injective P → Function.Injective Q →
  Finset.univ.image P ⊆ left → Finset.univ.image Q ⊆ right →
  F ⊆ left ∪ right → Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) →
  (∀ i, i ≠ t → (i,a i) ∈ F) →
  ¬ pm F → (∀ i, ¬ pm (insert (P i) F)) → (∀ j, ¬ pm (insert (Q j) F)) →
  ∃ (H K : Finset (Fin n)) (U : Fin n → Finset (Fin p))
    (V : Fin n → Finset (Fin q)) (x : Fin p → Bool) (y : Fin q → Bool),
    (∀ h ∈ H, h ∈ S ∧ h ≠ a t ∧ a.symm h ∉ A) ∧
    (∀ h ∈ K, h ∈ S ∧ h ≠ a t ∧ a.symm h ∈ A) ∧
    H.card ≤ S.card-k+1 ∧ K.card ≤ k+1 ∧
    (H.Nonempty → K.Nonempty → H.card+1 ≤ S.card-k ∧ K.card+1 ≤ k) ∧
    (∀ i j, pm (insert (P i) (insert (Q j) F)) ↔
      ∃ h ∈ H ∪ K, i ∈ U h ∧ j ∈ V h) ∧
    (∀ h ∈ H ∪ K, (U h).Nonempty ∧ (V h).Nonempty ∧
      ∀ i ∈ U h, ∀ j ∈ V h, x i = decide (h ∈ H) ∧ y j = decide (h ∈ H))) := by
  intro n p q A C J F P Q a t S k left right pm hCJ hCA hkS _ _ hPl hQr hFlr _ hM hnF hnP hnQ
  letI : DecidableEq (Fin n × Fin n) := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)

  have memS : ∀ c, c ∈ S ↔ c ∉ C ∧ c ∉ J := by
    intro c
    simp only [S, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or]
  have hFe : ∀ r c, (r, c) ∈ F → (r ∈ A → c ∈ C ∨ c ∈ S) ∧ (¬ r ∈ A → c ∈ J ∨ c ∈ S) := by
    intro r c hrc
    have h := hFlr hrc
    simp only [left, right, Finset.product_eq_sprod, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h => absurd h1 h⟩
    · exact ⟨fun h => absurd h h1, fun _ => h2⟩
  have hPe : ∀ i, (P i).1 ∈ A ∧ ((P i).2 ∈ C ∨ (P i).2 ∈ S) := by
    intro i
    have h := hPl (Finset.mem_image_of_mem P (Finset.mem_univ i))
    simp only [left, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union] at h
    exact h
  have hQe : ∀ j, ¬ (Q j).1 ∈ A ∧ ((Q j).2 ∈ J ∨ (Q j).2 ∈ S) := by
    intro j
    have h := hQr (Finset.mem_image_of_mem Q (Finset.mem_univ j))
    simp only [right, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at h
    exact h
  have hLR : ∀ c, (c ∈ C ∨ c ∈ S) → (c ∈ J ∨ c ∈ S) → c ∈ S := by
    intro c h1 h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h2 (Finset.disjoint_left.mp hCJ h1)
      · exact h2
    · exact h1
  have hLR' : ∀ c, (c ∈ J ∨ c ∈ S) → (c ∈ C ∨ c ∈ S) → c ∈ S :=
    fun c h1 h2 => hLR c h2 h1
  have hFe' : ∀ r c, (r, c) ∈ F → (¬ r ∈ A → c ∈ J ∨ c ∈ S) ∧ (¬ ¬ r ∈ A → c ∈ C ∨ c ∈ S) :=
    fun r c h => ⟨(hFe r c h).2, fun hr => (hFe r c h).1 (not_not.mp hr)⟩
  have hMi : ∀ X, ∀ r, r ≠ t → (r, a r) ∈ insert X F :=
    fun X r hr => Finset.mem_insert_of_mem (hM r hr)
  have nF : ¬ TransGen (Ed a F) t t := fun h => hnF (pm_of_tg a t F hM h)
  have nP : ∀ i, ¬ TransGen (Ed a (insert (P i) F)) t t :=
    fun i h => hnP i (pm_of_tg a t _ (hMi _) h)
  have nQ : ∀ j, ¬ TransGen (Ed a (insert (Q j) F)) t t :=
    fun j h => hnQ j (pm_of_tg a t _ (hMi _) h)
  have symm_ne : ∀ h, h ≠ a t → a.symm h ≠ t := by
    intro h hh he
    apply hh
    rw [← he]
    simp

  obtain ⟨H, memH⟩ : ∃ H : Finset (Fin n), ∀ h, h ∈ H ↔ (h ∈ S ∧ h ≠ a t ∧ a.symm h ∉ A ∧
      (∃ i, ReflTransGen (Ed a (insert (P i) F)) t (a.symm h)) ∧
      ∃ j, ReflTransGen (Ed a (insert (Q j) F)) (a.symm h) t) :=
    exists_finset_iff _
  obtain ⟨K, memK⟩ : ∃ K : Finset (Fin n), ∀ h, h ∈ K ↔ (h ∈ S ∧ h ≠ a t ∧ a.symm h ∈ A ∧
      (∃ j, ReflTransGen (Ed a (insert (Q j) F)) t (a.symm h)) ∧
      ∃ i, ReflTransGen (Ed a (insert (P i) F)) (a.symm h) t) :=
    exists_finset_iff _
  obtain ⟨U, memU⟩ : ∃ U : Fin n → Finset (Fin p), ∀ h i, i ∈ U h ↔
      ((a.symm h ∈ A ∧ ReflTransGen (Ed a (insert (P i) F)) (a.symm h) t) ∨
       (a.symm h ∉ A ∧ ReflTransGen (Ed a (insert (P i) F)) t (a.symm h))) :=
    exists_family_iff _
  obtain ⟨V, memV⟩ : ∃ V : Fin n → Finset (Fin q), ∀ h j, j ∈ V h ↔
      ((a.symm h ∈ A ∧ ReflTransGen (Ed a (insert (Q j) F)) t (a.symm h)) ∨
       (a.symm h ∉ A ∧ ReflTransGen (Ed a (insert (Q j) F)) (a.symm h) t)) :=
    exists_family_iff _
  obtain ⟨x, hx⟩ : ∃ x : Fin p → Bool, ∀ i, x i = true ↔ ∃ h ∈ H, i ∈ U h :=
    ⟨fun i => decide (∃ h ∈ H, i ∈ U h), fun i => by simp⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin q → Bool, ∀ j, y j = true ↔ ∃ h ∈ H, j ∈ V h :=
    ⟨fun j => decide (∃ h ∈ H, j ∈ V h), fun j => by simp⟩

  obtain ⟨O, memO⟩ : ∃ O : Finset (Fin n), ∀ h, h ∈ O ↔ (h ∈ S ∧ h ≠ a t ∧ a.symm h ∉ A) :=
    exists_finset_iff _
  obtain ⟨I, memI⟩ : ∃ I : Finset (Fin n), ∀ h, h ∈ I ↔ (h ∈ S ∧ h ≠ a t ∧ a.symm h ∈ A) :=
    exists_finset_iff _
  have HO : H ⊆ O := fun h hh => (memO h).mpr (let w := (memH h).mp hh; ⟨w.1, w.2.1, w.2.2.1⟩)
  have KI : K ⊆ I := fun h hh => (memI h).mpr (let w := (memK h).mp hh; ⟨w.1, w.2.1, w.2.2.1⟩)
  have F1 : O.card + I.card + (if a t ∈ S then 1 else 0) ≤ S.card := by
    have hdis : Disjoint O I := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      exact ((memO h).mp h1).2.2 ((memI h).mp h2).2.2
    have hcu := Finset.card_union_of_disjoint hdis
    by_cases hs : a t ∈ S
    · have hsub : insert (a t) (O ∪ I) ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hs
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact ((memO z).mp hz).1
          · exact ((memI z).mp hz).1
      have hnot : a t ∉ O ∪ I := by
        intro hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact ((memO _).mp hz).2.1 rfl
        · exact ((memI _).mp hz).2.1 rfl
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hcu] at this
      simp only [hs, ite_true]
      omega
    · have hsub : O ∪ I ⊆ S := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · exact ((memO z).mp hz).1
        · exact ((memI z).mp hz).1
      have := Finset.card_le_card hsub
      rw [hcu] at this
      simp only [hs, ite_false]
      omega
  have F2 := panel a t A C I (by
    intro r hr hrt
    rcases (hFe r (a r) (hM r hrt)).1 hr with h | h
    · exact Or.inl h
    · exact Or.inr ((memI _).mpr ⟨h, fun he => hrt (a.injective he), by simpa using hr⟩))
  have F3 := panel a t (Finset.univ \ A) J O (by
    intro r hr hrt
    have hr' : r ∉ A := by simpa using hr
    rcases (hFe r (a r) (hM r hrt)).2 hr' with h | h
    · exact Or.inl h
    · exact Or.inr ((memO _).mpr ⟨h, fun he => hrt (a.injective he), by simpa using hr'⟩))
  have F4 : C.card + J.card + S.card = n := by
    have h1 : (C ∪ J).card = C.card + J.card := Finset.card_union_of_disjoint hCJ
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C ∪ J))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    show C.card + J.card + (Finset.univ \ (C ∪ J)).card = n
    omega
  have F5 : (Finset.univ \ A).card + A.card = n := by
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have tmA : (t ∈ Finset.univ \ A) ↔ t ∉ A := by simp
  have hk : k = A.card - C.card := rfl

  have hat : (a t ∈ C ∧ a t ∉ J ∧ a t ∉ S) ∨ (a t ∉ C ∧ a t ∈ J ∧ a t ∉ S) ∨
      (a t ∉ C ∧ a t ∉ J ∧ a t ∈ S) := by
    by_cases hC : a t ∈ C
    · have hJ : a t ∉ J := Finset.disjoint_left.mp hCJ hC
      exact Or.inl ⟨hC, hJ, fun h => ((memS _).mp h).1 hC⟩
    · by_cases hJ : a t ∈ J
      · exact Or.inr (Or.inl ⟨hC, hJ, fun h => ((memS _).mp h).2 hJ⟩)
      · exact Or.inr (Or.inr ⟨hC, hJ, (memS _).mpr ⟨hC, hJ⟩⟩)
  refine ⟨H, K, U, V, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨h1, h2, h3, _⟩ := (memH h).mp hh
    exact ⟨h1, h2, h3⟩
  · intro h hh
    obtain ⟨h1, h2, h3, _⟩ := (memK h).mp hh
    exact ⟨h1, h2, h3⟩
  · have := Finset.card_le_card HO
    rcases hat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    by_cases htA : t ∈ A <;>
    simp only [h1, h2, h3, htA, tmA, ite_true, ite_false, not_true, not_false_eq_true]
      at F1 F2 F3 <;> omega
  · have := Finset.card_le_card KI
    rcases hat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    by_cases htA : t ∈ A <;>
    simp only [h1, h2, h3, htA, tmA, ite_true, ite_false, not_true, not_false_eq_true]
      at F1 F2 F3 <;> omega
  · rintro ⟨hH, hHm⟩ ⟨hK, hKm⟩
    obtain ⟨hHS, hHt, hHA, ⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := (memH hH).mp hHm
    obtain ⟨hKS, hKt, hKA, ⟨j1, hj1⟩, ⟨i1, hi1⟩⟩ := (memK hK).mp hKm
    have gHt := symm_ne hH hHt
    have gKt := symm_ne hK hKt

    have XH := extra H O HO (t ∈ A) (a t ∈ J)
      (fun u => a.symm u ≠ t ∧ ReflTransGen (Ed a F) t (a.symm u))
      (fun v => ReflTransGen (Ed a F) (a.symm v) t)
      (by
        intro htA
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := rcol a t F (· ∈ A) (fun c => c ∈ C ∨ c ∈ S)
          (fun c => c ∈ J ∨ c ∈ S) (· ∈ S) hFe hLR hM (P i1) (Q j1) (hQe j1).1 htA (nP i1)
          _ gKt hj1 hi1
        refine ⟨a w, (memO _).mpr ⟨hw3, fun he => hw2 (a.injective he), by simpa using hw1⟩,
          ?_, by simpa using hw2, by simpa using hw4⟩
        intro hm
        obtain ⟨_, _, _, _, ⟨j, hj⟩⟩ := (memH _).mp hm
        simp only [Equiv.symm_apply_apply] at hj
        exact nQ j (cyc (rtg_mono (Finset.subset_insert _ _) hw4) hj hw2))
      (by
        intro hJ
        have hnL : ¬ (a t ∈ C ∨ a t ∈ S) := by
          rintro (h | h)
          · exact Finset.disjoint_left.mp hCJ h hJ
          · exact ((memS _).mp h).2 hJ
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := zcol a t F (· ∈ A) (fun c => c ∈ C ∨ c ∈ S)
          (fun c => c ∈ J ∨ c ∈ S) (· ∈ S) hFe hLR hM (P i1) (hPe i1) hnL _ hKA gKt hi1
        refine ⟨a w, (memO _).mpr ⟨hw3, fun he => hw2 (a.injective he), by simpa using hw1⟩,
          ?_, by simpa using hw4⟩
        intro hm
        obtain ⟨_, _, _, ⟨i, hi⟩, _⟩ := (memH _).mp hm
        simp only [Equiv.symm_apply_apply] at hi
        exact nP i (cyc hi (rtg_mono (Finset.subset_insert _ _) hw4) hw2))
      (by
        rintro u v ⟨hu1, hu2⟩ hv rfl
        exact nF (cyc hu2 hv hu1))
    have XK := extra K I KI (t ∉ A) (a t ∈ C)
      (fun u => a.symm u ≠ t ∧ ReflTransGen (Ed a F) t (a.symm u))
      (fun v => ReflTransGen (Ed a F) (a.symm v) t)
      (by
        intro htA
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := rcol a t F (· ∉ A) (fun c => c ∈ J ∨ c ∈ S)
          (fun c => c ∈ C ∨ c ∈ S) (· ∈ S) hFe' hLR' hM (Q j0) (P i0)
          (by simpa using (hPe i0).1) htA (nQ j0) _ gHt hi0 hj0
        have hw1' : w ∈ A := not_not.mp hw1
        refine ⟨a w, (memI _).mpr ⟨hw3, fun he => hw2 (a.injective he), by simpa using hw1'⟩,
          ?_, by simpa using hw2, by simpa using hw4⟩
        intro hm
        obtain ⟨_, _, _, _, ⟨i, hi⟩⟩ := (memK _).mp hm
        simp only [Equiv.symm_apply_apply] at hi
        exact nP i (cyc (rtg_mono (Finset.subset_insert _ _) hw4) hi hw2))
      (by
        intro hC
        have hnL : ¬ (a t ∈ J ∨ a t ∈ S) := by
          rintro (h | h)
          · exact Finset.disjoint_left.mp hCJ hC h
          · exact ((memS _).mp h).1 hC
        obtain ⟨w, hw1, hw2, hw3, hw4⟩ := zcol a t F (· ∉ A) (fun c => c ∈ J ∨ c ∈ S)
          (fun c => c ∈ C ∨ c ∈ S) (· ∈ S) hFe' hLR' hM (Q j0) (hQe j0) hnL _ hHA gHt hj0
        have hw1' : w ∈ A := not_not.mp hw1
        refine ⟨a w, (memI _).mpr ⟨hw3, fun he => hw2 (a.injective he), by simpa using hw1'⟩,
          ?_, by simpa using hw4⟩
        intro hm
        obtain ⟨_, _, _, ⟨j, hj⟩, _⟩ := (memK _).mp hm
        simp only [Equiv.symm_apply_apply] at hj
        exact nQ j (cyc hj (rtg_mono (Finset.subset_insert _ _) hw4) hw2))
      (by
        rintro u v ⟨hu1, hu2⟩ hv rfl
        exact nF (cyc hu2 hv hu1))
    rcases hat with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    by_cases htA : t ∈ A <;>
    simp only [h1, h2, h3, htA, tmA, ite_true, ite_false, not_true, not_false_eq_true]
      at F1 F2 F3 XH XK <;> omega
  · intro i j
    constructor
    · rintro ⟨e, he⟩
      have T : TransGen (Ed a (insert (P i) (insert (Q j) F))) t t := tg_of_pm a t _ e he
      have T' : TransGen (Ed a (insert (Q j) (insert (P i) F))) t t := by
        rw [Finset.insert_comm]
        exact T
      rcases split T with X | ⟨X1, X2⟩
      · exact absurd X (nQ j)
      rcases split T' with Y | ⟨_, Y2⟩
      · exact absurd Y (nP i)
      have X2' : ReflTransGen (Ed a (insert (Q j) F)) (a.symm (P i).2) t := (lastu X2).elim id id
      have Y2' : ReflTransGen (Ed a (insert (P i) F)) (a.symm (Q j).2) t := (lastu Y2).elim id id
      rcases firstu X1 with Z | Z
      · obtain ⟨g, hgA, hgt, hgS, hg1, hg2⟩ := core a t F (· ∈ A) (fun c => c ∈ C ∨ c ∈ S)
          (fun c => c ∈ J ∨ c ∈ S) (· ∈ S) hFe hLR hM (P i) (Q j) (hPe i) (hQe j).1 (nP i) Z X2'
        refine ⟨a g, Finset.mem_union_left _ ((memH _).mpr ⟨hgS, fun he => hgt (a.injective he),
          by simpa using hgA, ⟨i, by simpa using hg1⟩, ⟨j, by simpa using hg2⟩⟩), ?_, ?_⟩
        · exact (memU _ _).mpr (Or.inr ⟨by simpa using hgA, by simpa using hg1⟩)
        · exact (memV _ _).mpr (Or.inr ⟨by simpa using hgA, by simpa using hg2⟩)
      · obtain ⟨g, hgA, hgt, hgS, hg1, hg2⟩ := core a t F (· ∉ A) (fun c => c ∈ J ∨ c ∈ S)
          (fun c => c ∈ C ∨ c ∈ S) (· ∈ S) hFe' hLR' hM (Q j) (P i) (hQe j)
          (by simpa using (hPe i).1) (nQ j) Z Y2'
        have hgA' : g ∈ A := not_not.mp hgA
        refine ⟨a g, Finset.mem_union_right _ ((memK _).mpr ⟨hgS, fun he => hgt (a.injective he),
          by simpa using hgA', ⟨j, by simpa using hg1⟩, ⟨i, by simpa using hg2⟩⟩), ?_, ?_⟩
        · exact (memU _ _).mpr (Or.inl ⟨by simpa using hgA', by simpa using hg2⟩)
        · exact (memV _ _).mpr (Or.inl ⟨by simpa using hgA', by simpa using hg1⟩)
    · rintro ⟨h, hHK, hiU, hjV⟩
      have subP : insert (P i) F ⊆ insert (P i) (insert (Q j) F) :=
        Finset.insert_subset_insert _ (Finset.subset_insert _ _)
      have subQ : insert (Q j) F ⊆ insert (P i) (insert (Q j) F) := Finset.subset_insert _ _
      apply pm_of_tg a t _ (by
        intro r hr
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hM r hr)))
      rcases Finset.mem_union.mp hHK with hh | hh
      · obtain ⟨_, ht, hA, _⟩ := (memH h).mp hh
        have hU := (memU h i).mp hiU
        have hV := (memV h j).mp hjV
        rcases hU with ⟨h', _⟩ | ⟨_, hU⟩
        · exact absurd h' hA
        rcases hV with ⟨h', _⟩ | ⟨_, hV⟩
        · exact absurd h' hA
        exact cyc (rtg_mono subP hU) (rtg_mono subQ hV) (symm_ne h ht)
      · obtain ⟨_, ht, hA, _⟩ := (memK h).mp hh
        have hU := (memU h i).mp hiU
        have hV := (memV h j).mp hjV
        rcases hU with ⟨_, hU⟩ | ⟨h', _⟩
        swap
        · exact absurd hA h'
        rcases hV with ⟨_, hV⟩ | ⟨h', _⟩
        swap
        · exact absurd hA h'
        exact cyc (rtg_mono subQ hV) (rtg_mono subP hU) (symm_ne h ht)
  · intro h hHK
    rcases Finset.mem_union.mp hHK with hh | hh
    · obtain ⟨_, _, hA, ⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := (memH h).mp hh
      refine ⟨⟨i0, (memU _ _).mpr (Or.inr ⟨hA, hi0⟩)⟩, ⟨j0, (memV _ _).mpr (Or.inr ⟨hA, hj0⟩)⟩,
        fun i hi j hj => ?_⟩
      rw [@decide_eq_true _ (Classical.propDecidable _) hh]
      exact ⟨(hx i).mpr ⟨h, hh, hi⟩, (hy j).mpr ⟨h, hh, hj⟩⟩
    · obtain ⟨_, ht, hA, ⟨j0, hj0⟩, ⟨i0, hi0⟩⟩ := (memK h).mp hh
      have gt := symm_ne h ht
      have hnH : h ∉ H := fun hm => ((memH h).mp hm).2.2.1 hA
      refine ⟨⟨i0, (memU _ _).mpr (Or.inl ⟨hA, hi0⟩)⟩, ⟨j0, (memV _ _).mpr (Or.inl ⟨hA, hj0⟩)⟩,
        fun i hi j hj => ?_⟩
      rw [@decide_eq_false _ (Classical.propDecidable _) hnH]
      have hi' : ReflTransGen (Ed a (insert (P i) F)) (a.symm h) t := by
        rcases (memU h i).mp hi with ⟨_, w⟩ | ⟨w, _⟩
        · exact w
        · exact absurd hA w
      have hj' : ReflTransGen (Ed a (insert (Q j) F)) t (a.symm h) := by
        rcases (memV h j).mp hj with ⟨_, w⟩ | ⟨w, _⟩
        · exact w
        · exact absurd hA w
      constructor
      · rw [Bool.eq_false_iff]
        intro hxi
        obtain ⟨h', hh', hi''⟩ := (hx i).mp hxi
        obtain ⟨_, ht', hA', _, ⟨j', hj''⟩⟩ := (memH h').mp hh'
        have a1 : ReflTransGen (Ed a (insert (P i) F)) t (a.symm h') := by
          rcases (memU h' i).mp hi'' with ⟨w, _⟩ | ⟨_, w⟩
          · exact absurd w hA'
          · exact w
        exact label a t F (P i) (Q j') (Q j0) (nP i) (nQ j') (nQ j0) _ _ gt (symm_ne h' ht')
          a1 hj'' hi' hj0
      · rw [Bool.eq_false_iff]
        intro hyj
        obtain ⟨h', hh', hj''⟩ := (hy j).mp hyj
        obtain ⟨_, ht', hA', ⟨i', hi''⟩, _⟩ := (memH h').mp hh'
        have b1 : ReflTransGen (Ed a (insert (Q j) F)) (a.symm h') t := by
          rcases (memV h' j).mp hj'' with ⟨w, _⟩ | ⟨_, w⟩
          · exact absurd w hA'
          · exact w
        exact label a t F (Q j) (P i0) (P i') (nQ j) (nP i0) (nP i') _ _ (symm_ne h' ht') gt
          hj' hi0 b1 hi''
