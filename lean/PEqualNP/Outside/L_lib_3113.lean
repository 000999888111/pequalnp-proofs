import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3113

lemma surj_coloring {n q : Nat} (hqn : q < n) (G : SimpleGraph (Fin n)) (x y : Fin n)
    (f : Fin n → Fin q) (hf : ∀ u v, G.Adj u v → f u ≠ f v) (hxy : f x = f y) :
    ∃ g : Fin n → Fin q, (∀ u v, G.Adj u v → g u ≠ g v) ∧ g x = g y ∧ Function.Surjective g := by
  classical
  let S : Finset (Fin n → Fin q) :=
    Finset.univ.filter (fun g => (∀ u v, G.Adj u v → g u ≠ g v) ∧ g x = g y)
  have hS : S.Nonempty := ⟨f, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hf, hxy⟩⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image S (fun g => (Finset.univ.image g).card) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  obtain ⟨hgp, hgxy⟩ := hg
  refine ⟨g, hgp, hgxy, ?_⟩
  by_contra hns
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨c, hc⟩ := hns
  have hlt : (Finset.univ.image g).card < q := by
    have : Finset.univ.image g ⊆ Finset.univ.erase c := by
      intro d hd
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hd
      exact Finset.mem_erase.2 ⟨hc a, Finset.mem_univ _⟩
    have h1 := Finset.card_le_card this
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    have := c.isLt
    omega
  have hpig : (Finset.univ.image g).card < (Finset.univ.erase y).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab, hgab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hpig
      (fun a _ => Finset.mem_image_of_mem g (Finset.mem_univ a))
  have key : ∃ w w' : Fin n, w ≠ w' ∧ g w = g w' ∧ w ≠ x ∧ w ≠ y := by
    by_cases hax : a = x
    · refine ⟨b, a, hab.symm, hgab.symm, ?_, (Finset.mem_erase.1 hb).1⟩
      intro hbx
      exact hab (hax.trans hbx.symm)
    · exact ⟨a, b, hab, hgab, hax, (Finset.mem_erase.1 ha).1⟩
  obtain ⟨w, w', hww, hgw, hwx, hwy⟩ := key
  let g2 := Function.update g w c
  have hg2 : g2 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro u v huv
      by_cases hu : u = w
      · have hv : v ≠ w := fun h => huv.ne (hu.trans h.symm)
        simp only [g2, hu, Function.update_self, Function.update_of_ne hv]
        exact (hc v).symm
      · by_cases hv : v = w
        · simp only [g2, hv, Function.update_self, Function.update_of_ne hu]
          exact hc u
        · simp only [g2, Function.update_of_ne hu, Function.update_of_ne hv]
          exact hgp u v huv
    · simp only [g2, Function.update_of_ne hwx.symm, Function.update_of_ne hwy.symm]
      exact hgxy
  have hsub : insert c (Finset.univ.image g) ⊆ Finset.univ.image g2 := by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, by simp [g2]⟩
    · obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hd
      by_cases hz : z = w
      · refine Finset.mem_image.2 ⟨w', Finset.mem_univ _, ?_⟩
        simp only [g2, Function.update_of_ne hww.symm]
        rw [hz, hgw]
      · exact Finset.mem_image.2 ⟨z, Finset.mem_univ _, by
          simp only [g2, Function.update_of_ne hz]⟩
  have hnot : c ∉ Finset.univ.image g := by
    intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_image.1 h
    exact hc z hz
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at h1
  have h2 := hmax g2 hg2
  omega

lemma transfer {n q : Nat} (hqn : q < n) (G H : SimpleGraph (Fin n))
    (h : ∀ J : SimpleGraph (Fin n),
      (∃ f : Fin n → Fin q, ∀ u v, (G ⊔ J).Adj u v → f u ≠ f v) →
      (∃ f : Fin n → Fin q, ∀ u v, (H ⊔ J).Adj u v → f u ≠ f v))
    (x y : Fin n)
    (hd : ∀ f : Fin n → Fin q, (∀ u v, H.Adj u v → f u ≠ f v) → f x ≠ f y)
    (f : Fin n → Fin q) (hf : ∀ u v, G.Adj u v → f u ≠ f v) : f x ≠ f y := by
  intro hxy
  obtain ⟨g, hg, hgxy, hs⟩ := surj_coloring hqn G x y f hf hxy
  let J : SimpleGraph (Fin n) := SimpleGraph.comap g ⊤
  obtain ⟨k, hk⟩ := h J ⟨g, fun u v huv => by
    rcases huv with huv | huv
    · exact hg u v huv
    · exact huv⟩
  choose s hsg using hs
  have hinj : Function.Injective (fun c => k (s c)) := by
    intro c d hcd
    by_contra hne
    exact hk (s c) (s d) (Or.inr (show g (s c) ≠ g (s d) by rw [hsg, hsg]; exact hne)) hcd
  have hsur := Finite.surjective_of_injective hinj
  have hcl : ∀ u, k u = k (s (g u)) := by
    intro u
    obtain ⟨c, hc⟩ := hsur (k u)
    have hc' : k (s c) = k u := hc
    by_cases hcu : c = g u
    · rw [← hcu, hc']
    · exact absurd hc'.symm
        (hk u (s c) (Or.inr (show g u ≠ g (s c) by rw [hsg]; exact Ne.symm hcu)))
  apply hd k (fun u v huv => hk u v (Or.inl huv))
  rw [hcl x, hcl y, hgxy]

end PEqualNP.Outside.L_lib_3113

theorem PEqualNP.Outside.L_lib_3113 : (∀ n q : Nat, 2 ≤ q → q < n →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (f : V → Fin q) =>
    ∀ u v, G.Adj u v → f u ≠ f v
  let ok := fun (G : SimpleGraph V) => ∃ f, proper G f
  let diff := fun (G : SimpleGraph V) (x y : V) =>
    ∀ f, proper G f → f x ≠ f y
  (∀ G H : SimpleGraph V, ok G → ok H →
    ((∀ J : SimpleGraph V, ok (G ⊔ J) ↔ ok (H ⊔ J)) ↔
      (∀ x y, diff G x y ↔ diff H x y))) ∧
  (∀ (G : SimpleGraph V) (a : Fin (q-1) → V) (u v : V), ok G →
    (∀ i j, i ≠ j → diff G (a i) (a j)) →
    (∀ i, diff G u (a i) ∧ diff G v (a i)) →
    ∀ w, diff G u w ↔ diff G v w)) := by
  intro n q hq hqn V proper ok diff
  constructor
  · intro G H _ _
    constructor
    · intro h x y
      constructor
      · intro hd f hf
        exact PEqualNP.Outside.L_lib_3113.transfer hqn H G (fun J => (h J).2) x y hd f hf
      · intro hd f hf
        exact PEqualNP.Outside.L_lib_3113.transfer hqn G H (fun J => (h J).1) x y hd f hf
    · intro h J
      have aux : ∀ A B : SimpleGraph V, (∀ x y, diff B x y → diff A x y) →
          ok (A ⊔ J) → ok (B ⊔ J) := by
        rintro A B hAB ⟨f, hf⟩
        refine ⟨f, fun u v huv => ?_⟩
        rcases huv with huv | huv
        · have hB : diff B u v := fun g hg => hg u v huv
          exact hAB u v hB f (fun a b hab => hf a b (Or.inl hab))
        · exact hf u v (Or.inr huv)
      exact ⟨aux G H (fun x y => (h x y).2), aux H G (fun x y => (h x y).1)⟩
  · intro G a u v _ ha huv w
    have key : ∀ f, proper G f → f u = f v := by
      intro f hf
      have hinj : Function.Injective (fun i => f (a i)) := by
        intro i j hij
        by_contra hne
        exact ha i j hne f hf hij
      have hcard : (Finset.univ \ Finset.univ.image (fun i => f (a i))).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        omega
      have mem : ∀ z, (∀ i, diff G z (a i)) →
          f z ∈ Finset.univ \ Finset.univ.image (fun i => f (a i)) := by
        intro z hz
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 h
        exact hz i f hf hi.symm
      exact Finset.card_le_one.1 hcard _ (mem u (fun i => (huv i).1)) _
        (mem v (fun i => (huv i).2))
    constructor
    · intro h f hf
      rw [← key f hf]
      exact h f hf
    · intro h f hf
      rw [key f hf]
      exact h f hf
