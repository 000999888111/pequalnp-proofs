import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3306

open Finset

def Cover {P X : Type} [DecidableEq P] (ports : X → Finset P)
    (A : Finset P) (H : Finset X) (k : Nat) : Prop :=
  ∀ i ∈ A, ∀ S ⊆ A.erase i, S.card ≤ k →
    ∃ x ∈ H, i ∈ ports x ∧ Disjoint (ports x) S

lemma many_neighbors {P X : Type} [DecidableEq P] (ports : X → Finset P)
    {A : Finset P} {H : Finset X} {k : Nat} (cov : Cover ports A H k)
    {i : P} (hi : i ∈ A)
    (noPrivate : ∀ x ∈ H, ports x ∩ A ≠ {i}) :
    k < (H.filter fun x => i ∈ ports x).card := by
  classical
  let N := H.filter fun x => i ∈ ports x
  change k < N.card
  have alt : ∀ x : X, ∃ j : P, x ∈ N → j ∈ A.erase i ∧ j ∈ ports x := by
    intro x
    by_cases hx : x ∈ N
    · simp only [N, mem_filter] at hx
      suffices ∃ j ∈ A.erase i, j ∈ ports x by
        obtain ⟨j, hj, hp⟩ := this
        exact ⟨j, fun _ => ⟨hj, hp⟩⟩
      by_contra hn
      apply noPrivate x hx.1
      ext j
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hp, hj⟩
        by_contra hji
        exact hn ⟨j, mem_erase.mpr ⟨hji, hj⟩, hp⟩
      · rintro rfl
        exact ⟨hx.2, hi⟩
    · exact ⟨i, fun h => (hx h).elim⟩
  choose f hf using alt
  -- Choosing one other port from each neighbor gives a set that meets every witness.
  by_contra! hN
  have sub : N.image f ⊆ A.erase i := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    exact (hf x hx).1
  obtain ⟨x, hx, hix, dis⟩ := cov i hi (N.image f) sub (card_image_le.trans hN)
  have hxn : x ∈ N := mem_filter.mpr ⟨hx, hix⟩
  exact (disjoint_left.mp dis (hf x hxn).2) (mem_image_of_mem f hxn)

lemma cover_bound {P X : Type} [DecidableEq P] (ports : X → Finset P)
    (A : Finset P) (H : Finset X) (k : Nat) (cov : Cover ports A H k) :
    A.card ≤ H.card ∨ (k+1)*(k+2) ≤ 2*H.card := by
  classical
  have aux : ∀ n : Nat, ∀ (A : Finset P) (H : Finset X) (k : Nat), H.card = n →
      Cover ports A H k → A.card ≤ H.card ∨ (k+1)*(k+2) ≤ 2*H.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A H k hn cov
      by_cases nonempty : A.Nonempty
      · obtain ⟨i₀, hi₀⟩ := nonempty
        cases k with
        | zero =>
          obtain ⟨x, hx, _, _⟩ := cov i₀ hi₀ ∅ (empty_subset _) (by simp)
          have := card_pos.mpr (show H.Nonempty from ⟨x, hx⟩)
          right
          omega
        | succ k =>
          -- A private neighbor can be discarded without lowering the threshold.
          by_cases priv : ∃ i ∈ A, ∃ x ∈ H, ports x ∩ A = {i}
          · obtain ⟨i, hi, x, hx, hprivate⟩ := priv
            have hAc := card_erase_add_one hi
            have hHc := card_erase_add_one hx
            have cov' : Cover ports (A.erase i) (H.erase x) (k+1) := by
              intro j hj S hS hk
              have hj' := mem_erase.mp hj
              have sub : S ⊆ A.erase j := by
                intro t ht
                obtain ⟨htj, hta⟩ := mem_erase.mp (hS ht)
                exact mem_erase.mpr ⟨htj, (mem_erase.mp hta).2⟩
              obtain ⟨y, hy, hyj, hdis⟩ := cov j hj'.2 S sub hk
              refine ⟨y, mem_erase.mpr ⟨?_, hy⟩, hyj, hdis⟩
              rintro rfl
              have : j ∈ ports y ∩ A := mem_inter.mpr ⟨hyj, hj'.2⟩
              rw [hprivate, mem_singleton] at this
              exact hj'.1 this
            rcases ih (H.erase x).card (by omega) (A.erase i) (H.erase x)
                (k+1) rfl cov' with h | h
            · left
              omega
            · right
              exact h.trans (Nat.mul_le_mul_left 2 (by omega))
          · let N := H.filter fun x => i₀ ∈ ports x
            have hN : k+1 < N.card := many_neighbors ports cov hi₀
              (fun x hx he => priv ⟨i₀, hi₀, x, hx, he⟩)
            have hAc := card_erase_add_one hi₀
            have hsub : N ⊆ H := filter_subset _ _
            have hNc := card_le_card hsub
            have hHc : (H \ N).card = H.card - N.card := card_sdiff_of_subset hsub
            have cov' : Cover ports (A.erase i₀) (H \ N) k := by
              intro j hj S hS hk
              have hj' := mem_erase.mp hj
              have sub : insert i₀ S ⊆ A.erase j := by
                intro t ht
                rcases mem_insert.mp ht with rfl | ht
                · exact mem_erase.mpr ⟨Ne.symm hj'.1, hi₀⟩
                · obtain ⟨htj, hta⟩ := mem_erase.mp (hS ht)
                  exact mem_erase.mpr ⟨htj, (mem_erase.mp hta).2⟩
              obtain ⟨x, hx, hij, hdis⟩ := cov j hj'.2 (insert i₀ S) sub
                ((card_insert_le _ _).trans (Nat.add_le_add_right hk 1))
              have hnot : x ∉ N := by
                intro h
                exact disjoint_left.mp hdis (mem_filter.mp h).2 (mem_insert_self _ _)
              refine ⟨x, mem_sdiff.mpr ⟨hx, hnot⟩, hij, ?_⟩
              exact hdis.mono_right (subset_insert _ _)
            rcases ih (H \ N).card (by omega) (A.erase i₀) (H \ N)
                k rfl cov' with h | h
            · left
              omega
            · right
              have step : (k+1+1)*(k+1+2) = (k+1)*(k+2)+2*(k+2) := by ring
              change (k+1+1)*(k+1+2) ≤ _
              rw [step]
              omega
      · left
        simp [not_nonempty_iff_eq_empty.mp nonempty]
  exact aux H.card A H k rfl cov

abbrev Port (m : Nat) := Fin (3*m)

abbrev Vertex (m h : Nat) := Port m ⊕ Fin h

def Proper {V : Type} (G : SimpleGraph V) (col : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → col u ≠ col v

def Threshold {m h : Nat} (G : SimpleGraph (Vertex m h)) : Prop :=
  ∀ S : Finset (Port m), S.card ≤ 2*m ↔ ∃ (col : Vertex m h → Fin 3) (a : Fin 3),
    Proper G col ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a

noncomputable def ports {m h : Nat} (G : SimpleGraph (Vertex m h))
    (x : Fin h) : Finset (Port m) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun i => G.Adj (Sum.inr x) (Sum.inl i))

lemma mem_ports {m h : Nat} (G : SimpleGraph (Vertex m h)) (x : Fin h) (i : Port m) :
    i ∈ ports G x ↔ G.Adj (Sum.inr x) (Sum.inl i) := by
  simp [ports]

def colorClass {m h : Nat} (col : Vertex m h → Fin 3) (a : Fin 3) :
    Finset (Port m) :=
  univ.filter fun i => col (Sum.inl i) = a

lemma balanced {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    {col : Vertex m h → Fin 3} (hc : Proper G col) (a : Fin 3) :
    (colorClass col a).card = m := by
  have lower (b : Fin 3) : m ≤ (colorClass col b).card := by
    let S := univ \ colorClass col b
    have le := (th S).mpr ⟨col, b, hc, by
      intro i hi
      simpa [S, colorClass] using hi⟩
    have eq : S.card = 3*m - (colorClass col b).card := by
      simpa [S] using card_sdiff_of_subset (subset_univ (colorClass col b))
    omega
  have sum : 3*m = (colorClass col 0).card + (colorClass col 1).card +
      (colorClass col 2).card := by
    simpa [colorClass, Fin.sum_univ_three] using
      (card_eq_sum_card_fiberwise (f := fun i : Port m => col (Sum.inl i))
        (s := univ) (t := univ) (by simp [Set.MapsTo]))
  have casesColor : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  have h0 := lower 0
  have h1 := lower 1
  have h2 := lower 2
  rcases casesColor a with rfl | rfl | rfl <;> omega

lemma class_realized {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (A : Finset (Port m)) (hA : A.card = m) :
    ∃ (col : Vertex m h → Fin 3) (a : Fin 3), Proper G col ∧ colorClass col a = A := by
  have hc : (univ \ A).card ≤ 2*m := by
    rw [card_sdiff_of_subset (subset_univ A)]
    simp [hA]
    omega
  obtain ⟨col, a, hp, ha⟩ := (th (univ \ A)).mp hc
  refine ⟨col, a, hp, eq_of_subset_of_card_le ?_ (by rw [hA, balanced th hp a])⟩
  intro i hi
  by_contra hn
  exact ha i (mem_sdiff.mpr ⟨mem_univ _, hn⟩) (mem_filter.mp hi).2

lemma port_change_impossible {m h : Nat} {G : SimpleGraph (Vertex m h)}
    (th : Threshold G) {f g : Vertex m h → Fin 3} (hf : Proper G f) (hg : Proper G g)
    (i : Port m) (hd : g (Sum.inl i) ≠ f (Sum.inl i))
    (hs : ∀ j : Port m, j ≠ i → g (Sum.inl j) = f (Sum.inl j)) : False := by
  let a := f (Sum.inl i)
  have he : colorClass g a = (colorClass f a).erase i := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [colorClass, a, hd]
    · simp [colorClass, hj, hs j hj]
  have hi : i ∈ colorClass f a := by simp [colorClass, a]
  have hc := card_erase_add_one hi
  rw [← he, balanced th hg a, balanced th hf a] at hc
  omega

lemma ports_independent {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (hm : 2 ≤ m) (i j : Port m) : ¬ G.Adj (Sum.inl i) (Sum.inl j) := by
  have small : ({i, j} : Finset (Port m)).card ≤ m := by
    exact (card_insert_le _ _).trans (by simpa using hm)
  obtain ⟨A, hsub, _, hA⟩ := exists_subsuperset_card_eq
    (subset_univ ({i, j} : Finset (Port m))) small (by simp; omega)
  obtain ⟨col, a, hp, he⟩ := class_realized th A hA
  have hi : col (Sum.inl i) = a := by
    have : i ∈ colorClass col a := he ▸ hsub (by simp : i ∈ ({i, j} : Finset (Port m)))
    exact (mem_filter.mp this).2
  have hj : col (Sum.inl j) = a := by
    have : j ∈ colorClass col a := he ▸ hsub (by simp : j ∈ ({i, j} : Finset (Port m)))
    exact (mem_filter.mp this).2
  intro hadj
  exact hp _ _ hadj (hi.trans hj.symm)

lemma proper_update {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {col : V → Fin 3} (hc : Proper G col) (i : V) (a : Fin 3)
    (ha : ∀ v, G.Adj i v → col v ≠ a) : Proper G (Function.update col i a) := by
  intro u v huv
  by_cases hu : u = i
  · subst u
    have hv : v ≠ i := by
      rintro rfl
      exact huv.ne rfl
    simpa [Function.update_of_ne hv] using (ha v huv).symm
  · by_cases hv : v = i
    · subst v
      simpa [Function.update_of_ne hu] using ha u huv.symm
    · simpa [Function.update_of_ne hu, Function.update_of_ne hv] using hc u v huv

lemma neighbor_of_color {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (hm : 2 ≤ m) {col : Vertex m h → Fin 3} (hc : Proper G col) (i : Port m)
    (a : Fin 3) (ha : a ≠ col (Sum.inl i)) :
    ∃ x : Fin h, i ∈ ports G x ∧ col (Sum.inr x) = a := by
  by_contra hn
  have avoid : ∀ v, G.Adj (Sum.inl i) v → col v ≠ a := by
    intro v hv
    cases v with
    | inl j => exact (ports_independent th hm i j hv).elim
    | inr x =>
      intro he
      exact hn ⟨x, (mem_ports G x i).mpr hv.symm, he⟩
  exact port_change_impossible th hc (proper_update hc (Sum.inl i) a avoid) i
    (by simpa using ha) (by
      intro j hj
      exact Function.update_of_ne (fun he => hj (Sum.inl_injective he)) a col)

lemma enough_other_ports {m : Nat} (hm : 2 ≤ m) (i : Port m) :
    m ≤ ((univ : Finset (Port m)).erase i).card := by
  have er : ((univ : Finset (Port m)).erase i).card + 1 = 3*m := by
    simpa only [card_univ, Fintype.card_fin] using card_erase_add_one (mem_univ i)
  omega

lemma full_cover {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (hm : 2 ≤ m) : Cover (ports G) univ univ m := by
  intro i _ S hS hc
  obtain ⟨A, hSA, hAi, hA⟩ := exists_subsuperset_card_eq hS hc (enough_other_ports hm i)
  obtain ⟨col, a, hproper, he⟩ := class_realized th A hA
  have ha : a ≠ col (Sum.inl i) := by
    intro hia
    have hi : i ∈ A := by
      rw [← he]
      simp [colorClass, hia]
    exact notMem_erase i univ (hAi hi)
  obtain ⟨x, hix, hxa⟩ := neighbor_of_color th hm hproper i a ha
  refine ⟨x, mem_univ _, hix, disjoint_left.mpr ?_⟩
  intro j hj hjs
  have hjc : col (Sum.inl j) = a := by
    have : j ∈ colorClass col a := he ▸ hSA hjs
    exact (mem_filter.mp this).2
  exact hproper _ _ ((mem_ports G x j).mp hj) (hxa.trans hjc.symm)

noncomputable def neighbors {m h : Nat} (G : SimpleGraph (Vertex m h))
    (v : Vertex m h) : Finset (Vertex m h) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun u => G.Adj v u)

lemma mem_neighbors {m h : Nat} (G : SimpleGraph (Vertex m h)) (v u : Vertex m h) :
    u ∈ neighbors G v ↔ G.Adj v u := by
  simp [neighbors]

noncomputable def support {m h : Nat} (G : SimpleGraph (Vertex m h)) (i : Port m) : Finset (Fin h) :=
  univ.filter fun x => i ∈ ports G x

lemma mem_support {m h : Nat} (G : SimpleGraph (Vertex m h)) (i : Port m) (x : Fin h) :
    x ∈ support G i ↔ i ∈ ports G x := by
  simp [support]

lemma card_support_le {m h : Nat} (G : SimpleGraph (Vertex m h)) (i : Port m) :
    (support G i).card ≤ (neighbors G (Sum.inl i)).card := by
  refine card_le_card_of_injOn Sum.inr ?_ (fun _ _ _ _ he => Sum.inr_injective he)
  intro x hx
  exact (mem_neighbors G _ _).mpr ((mem_ports G x i).mp ((mem_support G i x).mp hx)).symm

lemma port_image_subset {m h : Nat} (G : SimpleGraph (Vertex m h)) (x : Fin h) :
    (ports G x).image Sum.inl ⊆ neighbors G (Sum.inr x) := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  exact (mem_neighbors G _ _).mpr ((mem_ports G x i).mp hi)

lemma card_ports_le {m h : Nat} (G : SimpleGraph (Vertex m h)) (x : Fin h) :
    (ports G x).card ≤ (neighbors G (Sum.inr x)).card := by
  simpa [card_image_of_injective _ Sum.inl_injective] using card_le_card (port_image_subset G x)

lemma saturated_no_hidden {m h : Nat} (G : SimpleGraph (Vertex m h)) (x : Fin h)
    (hs : (neighbors G (Sum.inr x)).card ≤ (ports G x).card) (y : Fin h) :
    ¬ G.Adj (Sum.inr x) (Sum.inr y) := by
  have he : (ports G x).image Sum.inl = neighbors G (Sum.inr x) :=
    eq_of_subset_of_card_le (port_image_subset G x)
      (by rw [card_image_of_injective _ Sum.inl_injective]; exact hs)
  intro ha
  have hy : Sum.inr y ∈ (ports G x).image Sum.inl := he ▸ (mem_neighbors G _ _).mpr ha
  simpa using hy

lemma private_neighbor {m h : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (hm : 2 ≤ m) (i : Port m) (hd : (support G i).card ≤ m) :
    ∃ x : Fin h, ports G x = {i} := by
  by_contra hn
  have lt : m < (support G i).card := by
    exact many_neighbors (ports G) (full_cover th hm) (mem_univ i)
      (fun x _ he => hn ⟨x, by simpa using he⟩)
  omega

lemma second_neighbor {m h D : Nat} {G : SimpleGraph (Vertex m h)} (th : Threshold G)
    (hm : 2 ≤ m) (hD : 3 ≤ D) (hpin : (D-1)*(D-2) ≤ m)
    (i : Port m) (x : Fin h) (hp : ports G x = {i})
    (hiD : (support G i).card ≤ D-1)
    (hhD : ∀ y : Fin h, (neighbors G (Sum.inr y)).card ≤ D) :
    ∃ y : Fin h, x ≠ y ∧ i ∈ ports G y ∧ (ports G y).card < D := by
  by_contra hn
  let Y := (support G i).erase x
  have belongs (y : Fin h) (hy : y ∈ Y) : i ∈ ports G y :=
    (mem_support G i y).mp (mem_erase.mp hy).2
  have full (y : Fin h) (hy : y ∈ Y) : (ports G y).card = D := by
    have hle := (card_ports_le G y).trans (hhD y)
    have hnot : ¬ (ports G y).card < D :=
      fun hlt => hn ⟨y, Ne.symm (mem_erase.mp hy).1, belongs y hy, hlt⟩
    omega
  have hxc : x ∈ support G i := (mem_support G i x).mpr (by simp [hp])
  have hY : Y.card ≤ D-2 := by
    have h := card_erase_add_one hxc
    change Y.card + 1 = _ at h
    omega
  have erase_card (y : Fin h) (hy : y ∈ Y) : ((ports G y).erase i).card = D-1 := by
    have he := card_erase_add_one (belongs y hy)
    rw [full y hy] at he
    omega
  let B := Y.biUnion fun y => (ports G y).erase i
  have hB : B.card ≤ m := calc
    B.card ≤ Y.card * (D-1) :=
      card_biUnion_le_card_mul _ _ _ (fun y hy => (erase_card y hy).le)
    _ ≤ (D-2)*(D-1) := Nat.mul_le_mul_right _ hY
    _ = (D-1)*(D-2) := Nat.mul_comm _ _
    _ ≤ m := hpin
  have sub : B ⊆ (univ : Finset (Port m)).erase i := by
    intro j hj
    obtain ⟨y, _, hjy⟩ := mem_biUnion.mp hj
    exact mem_erase.mpr ⟨(mem_erase.mp hjy).1, mem_univ _⟩
  obtain ⟨A, hBA, hAi, hA⟩ := exists_subsuperset_card_eq sub hB (enough_other_ports hm i)
  obtain ⟨col, a, hc, he⟩ := class_realized th A hA
  have hia : a ≠ col (Sum.inl i) := by
    intro h
    have hi : i ∈ A := by rw [← he]; simp [colorClass, h]
    exact notMem_erase i univ (hAi hi)
  have pinned (y : Fin h) (hy : y ∈ Y) (j : Port m) (hj : j ∈ ports G y) (hji : j ≠ i) :
      col (Sum.inl j) = a := by
    have hjB : j ∈ B := mem_biUnion.mpr ⟨y, hy, mem_erase.mpr ⟨hji, hj⟩⟩
    have hjC : j ∈ colorClass col a := he ▸ hBA hjB
    exact (mem_filter.mp hjC).2
  have avoid (y : Fin h) (hy : y ∈ Y) : col (Sum.inr y) ≠ a := by
    have hne : ((ports G y).erase i).Nonempty := card_pos.mp (by rw [erase_card y hy]; omega)
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hji, hpj⟩ := mem_erase.mp hj
    intro h
    exact hc _ _ ((mem_ports G y j).mp hpj) (h.trans (pinned y hy j hpj hji).symm)
  obtain ⟨z, hz, hza⟩ := neighbor_of_color th hm hc i a hia
  have hxColor : col (Sum.inr x) = a := by
    have hzx : z = x := by
      by_contra hne
      exact avoid z (mem_erase.mpr ⟨hne, (mem_support G i z).mpr hz⟩) hza
    simpa [hzx] using hza
  have third : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨c, hca, hcb⟩ := third a (col (Sum.inl i))
  -- The full neighbors can take the old color of i while i takes c.
  let g : Vertex m h → Fin 3
    | Sum.inl j => if j = i then c else col (Sum.inl j)
    | Sum.inr y => if y ∈ Y then col (Sum.inl i) else col (Sum.inr y)
  have mixed (y : Fin h) (j : Port m) (hyj : G.Adj (Sum.inr y) (Sum.inl j)) :
      g (Sum.inr y) ≠ g (Sum.inl j) := by
    have hjm := (mem_ports G y j).mpr hyj
    by_cases hy : y ∈ Y
    · by_cases hj : j = i
      · subst j
        simpa [g, hy] using hcb.symm
      · simpa [g, hy, hj, pinned y hy j hjm hj] using hia.symm
    · by_cases hj : j = i
      · subst j
        have hye : y = x := by
          by_contra hne
          exact hy (mem_erase.mpr ⟨hne, (mem_support G i y).mpr hjm⟩)
        subst y
        simpa [g, hy, hxColor] using hca.symm
      · simpa [g, hy, hj] using hc _ _ hyj
  have noHidden (y : Fin h) (hy : y ∈ Y) (z : Fin h) :
      ¬ G.Adj (Sum.inr y) (Sum.inr z) :=
    saturated_no_hidden G y (by rw [full y hy]; exact hhD y) z
  have hg : Proper G g := by
    intro u v huv
    cases u with
    | inl j =>
      cases v with
      | inl k => exact (ports_independent th hm j k huv).elim
      | inr y => exact (mixed y j huv.symm).symm
    | inr y =>
      cases v with
      | inl j => exact mixed y j huv
      | inr z =>
        by_cases hy : y ∈ Y
        · exact (noHidden y hy z huv).elim
        by_cases hz : z ∈ Y
        · exact (noHidden z hz y huv.symm).elim
        simpa [g, hy, hz] using hc _ _ huv
  exact port_change_impossible th hc hg i (by simpa [g] using hcb)
    (fun j hj => by simp [g, hj])

lemma incidence_bound {m h D : Nat} (G : SimpleGraph (Vertex m h))
    (base : 3*m ≤ h) (hD : 3 ≤ D)
    (localWitness : ∀ i : Port m, ∃ x y : Fin h, x ≠ y ∧ ports G x = {i} ∧
      i ∈ ports G y ∧ (ports G y).card < D) :
    D*(3*m) ≤ (D-1)*h := by
  choose x y hxy hxp hyi hys using localWitness
  have inj : Function.Injective x := by
    intro i j he
    have hi : i ∈ ports G (x j) := by rw [← he, hxp]; simp
    simpa [hxp j] using hi
  let X : Finset (Fin h) := univ.image x
  have hX : X.card = 3*m := by simp [X, card_image_of_injective _ inj]
  let H : Finset (Fin h) := (univ \ X).filter fun z => (ports G z).card < D
  have inH (i : Port m) : y i ∈ H := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hys i⟩
    intro hyX
    obtain ⟨j, _, he⟩ := mem_image.mp hyX
    have hi := hyi i
    rw [← he, hxp j, mem_singleton] at hi
    exact hxy i (hi ▸ he)
  have hc : 3*m ≤ H.card*(D-1) := by
    have sub : (univ : Finset (Port m)) ⊆ H.biUnion (ports G) := fun i _ =>
      mem_biUnion.mpr ⟨y i, inH i, hyi i⟩
    have bound := card_biUnion_le_card_mul H (ports G) (D-1)
      (fun z hz => by have := (mem_filter.mp hz).2; omega)
    simpa using (card_le_card sub).trans bound
  have hH : H.card ≤ h - 3*m := by
    calc
      H.card ≤ (univ \ X).card := card_le_card (filter_subset _ _)
      _ = h - 3*m := by rw [card_sdiff_of_subset (subset_univ X), hX]; simp
  have hc' : 3*m ≤ (D-1)*(h-3*m) := by
    rw [Nat.mul_comm (D-1) (h-3*m)]
    exact hc.trans (Nat.mul_le_mul_right _ hH)
  have hsum : 3*m+(h-3*m) = h := by omega
  have hD' : D-1+1 = D := by omega
  calc
    D*(3*m) = (D-1)*(3*m)+3*m := by
      simpa [Nat.add_mul] using congrArg (fun t : Nat => t*(3*m)) hD'.symm
    _ ≤ (D-1)*(3*m)+(D-1)*(h-3*m) := Nat.add_le_add_left hc' _
    _ = (D-1)*h := by rw [← Nat.mul_add, hsum]

end PEqualNP.Outside.L_lib_3306

open PEqualNP.Outside.L_lib_3306 Finset in
theorem PEqualNP.Outside.L_lib_3306 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (m h : Nat), 2 ≤ m →
  let P := Fin (3*m)
  let V := P ⊕ Fin h
  ∀ G : SimpleGraph V,
    (∀ S : Finset P, S.card ≤ 2*m ↔ ∃ (col : V → Fin 3) (a : Fin 3),
      (∀ u v, G.Adj u v → col u ≠ col v) ∧ ∀ i ∈ S, col (Sum.inl i) ≠ a) →
    let ports := fun (x : Fin h) => Finset.univ.filter (fun i : P => G.Adj (Sum.inr x) (Sum.inl i))
    3*m ≤ h ∧ ∀ D : Nat, 3 ≤ D → D-1 ≤ m → (D-1)*(D-2) ≤ m →
      (∀ v : V, (Finset.univ.filter (fun u => G.Adj v u)).card +
        (if ∃ i : P, v = Sum.inl i then 1 else 0) ≤ D) →
      (∀ i : P, ∃ x y : Fin h, x ≠ y ∧ ports x = {i} ∧ i ∈ ports y ∧ (ports y).card < D) ∧
      D*(3*m) ≤ (D-1)*h := by
  dsimp only
  intro m h hm G ht
  have th : Threshold G := ht
  have base : 3*m ≤ h := by
    have bound := cover_bound (ports G) univ univ m (full_cover th hm)
    simp only [card_univ, Fintype.card_fin] at bound
    rcases bound with hb | hb
    · exact hb
    · have poly : 6*m ≤ (m+1)*(m+2) := by
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
        nlinarith [Nat.zero_le (t*t)]
      have hn := poly.trans hb
      omega
  refine ⟨base, ?_⟩
  intro D hD hDm hpin hdeg
  have hhD (y : Fin h) : (neighbors G (Sum.inr y)).card ≤ D := by
    have pn : ¬ ∃ i : Port m, (Sum.inr y : Vertex m h) = Sum.inl i := by simp
    simpa only [neighbors, if_neg pn, Nat.add_zero] using hdeg (Sum.inr y)
  have hiD (i : Port m) : (support G i).card ≤ D-1 := by
    have py : ∃ j : Port m, (Sum.inl i : Vertex m h) = Sum.inl j := ⟨i, rfl⟩
    have hb : (neighbors G (Sum.inl i)).card + 1 ≤ D := by
      simpa only [neighbors, if_pos py] using hdeg (Sum.inl i)
    have hs := card_support_le G i
    omega
  have localWitness (i : Port m) : ∃ x y : Fin h,
      x ≠ y ∧ ports G x = {i} ∧ i ∈ ports G y ∧ (ports G y).card < D := by
    obtain ⟨x, hx⟩ := private_neighbor th hm i ((hiD i).trans hDm)
    obtain ⟨y, hxy, hyi, hys⟩ := second_neighbor th hm hD hpin i x hx (hiD i) hhD
    exact ⟨x, y, hxy, hx, hyi, hys⟩
  exact ⟨localWitness, incidence_bound G base hD localWitness⟩
