import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61249

def supportStep {Y : Type} (A : Set (Set Y)) (g : Set Y × Set Y × Bool) : Set (Set Y) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1}

def supportOrder {Y : Type} (D : Finset (Set Y)) (p q : Y) : Prop :=
  ∀ s ∈ D, p ∈ s → q ∈ s

lemma supportPull {Y : Type} (A : Set (Set Y)) (g : Set Y × Set Y × Bool)
    (D : Finset (Set Y)) (hD : ∀ s ∈ D, s ∈ supportStep A g) :
    ∃ S : Finset (Set Y), S.card ≤ D.card + 1 ∧
      (∀ s ∈ S, s ∈ A) ∧ ∀ p q : Y, supportOrder S p q → supportOrder D p q := by
  classical
  let z : Set Y := if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1
  by_cases hall : ∀ s ∈ D, s ∈ A
  · exact ⟨D, by omega, hall, fun _ _ h => h⟩
  have hz : z ∈ D ∧ g.1 ∈ A ∧ g.2.1 ∈ A := by
    obtain ⟨s, hs, h⟩ : ∃ s ∈ D, s ∉ A := by simpa only [not_forall, exists_prop] using hall
    obtain hc | hc := hD s hs
    · exact False.elim (h hc)
    · obtain ⟨ha, hb, he⟩ := hc
      have hez : s = z := he
      exact ⟨hez ▸ hs, ha, hb⟩
  let S := insert g.1 (insert g.2.1 (D.erase z))
  refine ⟨S, ?_, ?_, ?_⟩
  · have h₁ := Finset.card_insert_le g.1 (insert g.2.1 (D.erase z))
    have h₂ := Finset.card_insert_le g.2.1 (D.erase z)
    have h₃ := Finset.card_erase_add_one hz.1
    dsimp [S]
    omega
  · intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with rfl | rfl | ⟨hn, hd⟩
    · exact hz.2.1
    · exact hz.2.2
    · obtain h | ⟨_, _, he⟩ := hD s hd
      · exact h
      · exact False.elim (hn he)
  · intro p q h s hs hp
    by_cases he : s = z
    · subst s
      have h₁ := h g.1 (by simp [S])
      have h₂ := h g.2.1 (by simp [S])
      cases hb : g.2.2 with
      | false =>
        change p ∈ (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) at hp
        change q ∈ (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)
        simp only [hb, Bool.false_eq_true, ite_false] at hp ⊢
        exact hp.elim (fun h' => Or.inl (h₁ h')) (fun h' => Or.inr (h₂ h'))
      | true =>
        change p ∈ (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1) at hp
        change q ∈ (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)
        simp only [hb, ite_true] at hp ⊢
        exact ⟨h₁ hp.1, h₂ hp.2⟩
    · exact h s (by simp [S, he, hs]) hp

lemma supportDemand {Y : Type} (gs : List (Set Y × Set Y × Bool))
    (A : Set (Set Y)) (D : Finset (Set Y))
    (hD : ∀ s ∈ D, s ∈ gs.foldl supportStep A) :
    ∃ S : Finset (Set Y), S.card ≤ gs.length + D.card ∧
      (∀ s ∈ S, s ∈ A) ∧ ∀ p q : Y, supportOrder S p q → supportOrder D p q := by
  induction gs generalizing A D with
  | nil => exact ⟨D, by simp, hD, fun _ _ h => h⟩
  | cons g gs ih =>
    obtain ⟨M, hm, ha, hp⟩ := ih (supportStep A g) D hD
    obtain ⟨S, hs, hy, hq⟩ := supportPull A g M ha
    exact ⟨S, by simp only [List.length_cons]; omega, hy, fun p q h => hp p q (hq p q h)⟩

theorem support {Y : Type} (gs : List (Set Y × Set Y × Bool)) (A : Set (Set Y))
    (T : Set Y) (hT : T ∈ gs.foldl supportStep A) :
    ∃ S : Finset (Set Y), S.card ≤ gs.length + 1 ∧ (∀ s ∈ S, s ∈ A) ∧
      (∀ p q : Y, (∀ s ∈ S, p ∈ s → q ∈ s) → p ∈ T → q ∈ T) := by
  classical
  obtain ⟨S, hs, ha, hm⟩ := supportDemand gs A {T} (by simpa using hT)
  exact ⟨S, by simpa using hs, ha, fun p q h => hm p q h T (by simp)⟩

theorem gridListThree {α : Type} (u : Finset α) (d : α) (hc : u.card ≤ 3) :
    ∃ x y z : α, ∀ t ∈ u, t = x ∨ t = y ∨ t = z := by
  classical
  have hc' : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
  rcases hc' with h | h | h | h
  · have e := Finset.card_eq_zero.mp h
    exact ⟨d,d,d,by simp [e]⟩
  · obtain ⟨x, e⟩ := Finset.card_eq_one.mp h
    exact ⟨x,x,x,by simp [e]⟩
  · obtain ⟨x,y,_,e⟩ := Finset.card_eq_two.mp h
    exact ⟨x,y,y,by simp [e]⟩
  · obtain ⟨x,y,z,_,_,_,e⟩ := Finset.card_eq_three.mp h
    exact ⟨x,y,z,by simp [e]⟩

theorem gridGlue (T : Set (Fin 5 × Fin 5)) (S : Finset (Set (Fin 5 × Fin 5)))
    (hs : S.card ≤ 7)
    (hfree : ∀ s ∈ S, (∃ a : Set (Fin 5), s = {p | p.1 ∈ a}) ∨
                         (∃ a : Set (Fin 5), s = {p | p.2 ∈ a}))
    (hm : ∀ p q : Fin 5 × Fin 5, (∀ s ∈ S, p ∈ s → q ∈ s) → p ∈ T → q ∈ T) :
    (∃ a b c : Set (Fin 5), ∀ i j k : Fin 5, (i ∈ a → j ∈ a) →
       (i ∈ b → j ∈ b) → (i ∈ c → j ∈ c) → (i,k) ∈ T → (j,k) ∈ T) ∨
    (∃ a b c : Set (Fin 5), ∀ i j k : Fin 5, (i ∈ a → j ∈ a) →
       (i ∈ b → j ∈ b) → (i ∈ c → j ∈ c) → (k,i) ∈ T → (k,j) ∈ T) := by
  classical
  let R := fun s : Set (Fin 5 × Fin 5) => ∃ a : Set (Fin 5), s = {p | p.1 ∈ a}
  let X := S.filter R
  let Y := S.filter (fun s => ¬ R s)
  have hp : X.card + Y.card = S.card := Finset.card_filter_add_card_filter_not R
  by_cases hX : X.card ≤ 3
  · left
    obtain ⟨x,y,z,hcover⟩ := gridListThree X ∅ hX
    let sl := fun s : Set (Fin 5 × Fin 5) => {i : Fin 5 | (i,0) ∈ s}
    refine ⟨sl x,sl y,sl z,?_⟩
    intro i j k ha hb hc
    apply hm (i,k) (j,k)
    intro s hs'
    by_cases hr : R s
    · have hIn : s ∈ X := Finset.mem_filter.mpr ⟨hs',hr⟩
      have ht : i ∈ sl s → j ∈ sl s := by
        rcases hcover s hIn with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      obtain ⟨u,rfl⟩ := hr
      exact ht
    · obtain ⟨u,rfl⟩ := (hfree s hs').resolve_left hr
      exact id
  · right
    have hY : Y.card ≤ 3 := by omega
    obtain ⟨x,y,z,hcover⟩ := gridListThree Y ∅ hY
    let sl := fun s : Set (Fin 5 × Fin 5) => {i : Fin 5 | (0,i) ∈ s}
    refine ⟨sl x,sl y,sl z,?_⟩
    intro i j k ha hb hc
    apply hm (k,i) (k,j)
    intro s hs'
    by_cases hr : R s
    · obtain ⟨u,rfl⟩ := hr
      exact id
    · have hIn : s ∈ Y := Finset.mem_filter.mpr ⟨hs',hr⟩
      have ht : i ∈ sl s → j ∈ sl s := by
        rcases hcover s hIn with rfl | rfl | rfl
        · exact ha
        · exact hb
        · exact hc
      obtain ⟨u,rfl⟩ := (hfree s hs').resolve_left hr
      exact ht

abbrev GridRowsDistinct (R : Fin 5 → Fin 5 → Prop) : Prop :=
  ∀ i j : Fin 5, (∀ k : Fin 5, R i k ↔ R j k) → i = j

abbrev GridIsolatedRow (R : Fin 5 → Fin 5 → Prop) : Prop :=
  ∃ u : Fin 5, ∀ j : Fin 5, j ≠ u →
    (∃ k : Fin 5, R u k ∧ ¬ R j k) ∧ (∃ k : Fin 5, R j k ∧ ¬ R u k)

theorem gridCubeWidth (s : Finset (Fin 3)) :
    (Finset.univ.filter (fun t : Finset (Fin 3) => ¬ s ⊆ t ∧ ¬ t ⊆ s)).card ≤ 3 := by
  exact (by decide +kernel : ∀ w : Finset (Fin 3),
    (Finset.univ.filter (fun t : Finset (Fin 3) => ¬ w ⊆ t ∧ ¬ t ⊆ w)).card ≤ 3) s

theorem gridRejectThree (R : Fin 5 → Fin 5 → Prop) (distinctRows : GridRowsDistinct R)
    (isolatedRow : GridIsolatedRow R)
    (h : ∃ a b c : Set (Fin 5), ∀ i j k : Fin 5,
      (i ∈ a → j ∈ a) → (i ∈ b → j ∈ b) → (i ∈ c → j ∈ c) → R i k → R j k) :
    False := by
  classical
  obtain ⟨a, b, c, preserves⟩ := h
  let bit (i : Fin 5) : Fin 3 → Prop := ![i ∈ a, i ∈ b, i ∈ c]
  let code (i : Fin 5) : Finset (Fin 3) := Finset.univ.filter (bit i)
  have carries {i j : Fin 5} (hij : code i ⊆ code j) (k : Fin 5) : R i k → R j k := by
    have sub (v : Fin 3) : bit i v → bit j v := by
      intro hv
      exact (Finset.mem_filter.mp (hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))).2
    exact preserves i j k (sub 0) (sub 1) (sub 2)
  have inj : Function.Injective code := by
    intro i j eq
    exact distinctRows i j fun k =>
      ⟨carries (by rw [eq]) k,
       carries (by rw [eq]) k⟩
  obtain ⟨u, hu⟩ := isolatedRow
  let others : Finset (Fin 5) := Finset.univ.erase u
  have sub : others.image code ⊆
      Finset.univ.filter (fun t : Finset (Fin 3) => ¬ code u ⊆ t ∧ ¬ t ⊆ code u) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨k, uk, jk⟩, ⟨l, jl, ul⟩⟩ := hu j (Finset.mem_erase.mp hj).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => jk (carries h k uk),
      fun h => ul (carries h l jl)⟩
  have card := (Finset.card_le_card sub).trans (gridCubeWidth (code u))
  rw [Finset.card_image_of_injective _ inj] at card
  have four : others.card = 4 := by simp [others]
  omega

end PEqualNP.Outside.L_meta_61249

open PEqualNP.Outside.L_meta_61249

theorem PEqualNP.Outside.L_meta_61249 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 25662529 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, htarget⟩
  let T : Set (Fin 5 × Fin 5) := {p | Nat.testBit 25662529 (5 * p.1.val + p.2.val) = true}
  let A : Set (Set (Fin 5 × Fin 5)) := {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})}
  obtain ⟨S, hcard, hfree, hmono⟩ := support gs A T htarget
  rcases gridGlue T S (by omega) hfree hmono with hr | hc
  · exact gridRejectThree (fun i k => (i,k) ∈ T)
      (by unfold GridRowsDistinct T; decide +kernel)
      (by unfold GridIsolatedRow T; decide +kernel) hr
  · exact gridRejectThree (fun i k => (k,i) ∈ T)
      (by unfold GridRowsDistinct T; decide +kernel)
      (by unfold GridIsolatedRow T; decide +kernel) hc
