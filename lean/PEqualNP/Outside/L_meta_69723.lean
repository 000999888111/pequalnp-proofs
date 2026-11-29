import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic

namespace PEqualNP.Outside.L_meta_69723_aux

open Classical in
private lemma fiber_equiv_card {α : Type*} [Fintype α] {q : Nat}
    (f f0 : α → Fin q) (b : Fin q → Nat)
    (hf : ∀ c : Fin q, (Finset.univ.filter (fun j : α => f j = c)).card = b c)
    (hf0 : ∀ c : Fin q, (Finset.univ.filter (fun j : α => f0 j = c)).card = b c) :
    (Finset.univ.filter (fun σ : Equiv.Perm α => f0 ∘ σ = f)).card =
      ∏ c : Fin q, (b c).factorial := by
  let Fam := ∀ c : Fin q, {j : α // f j = c} ≃ {j : α // f0 j = c}
  have hcard_Fam : Fintype.card Fam = ∏ c : Fin q, (b c).factorial := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro c _
    have hc1 : Fintype.card {j : α // f j = c} = b c := by
      rw [Fintype.card_subtype]; exact hf c
    have hc2 : Fintype.card {j : α // f0 j = c} = b c := by
      rw [Fintype.card_subtype]; exact hf0 c
    obtain ⟨ec⟩ := Fintype.card_eq.mp (hc1.trans hc2.symm)
    have heq : Fintype.card ({j : α // f j = c} ≃ {j : α // f0 j = c}) =
        Fintype.card (Equiv.Perm {j : α // f j = c}) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) ec.symm)
    rw [heq, Fintype.card_perm, hc1]
  rw [← hcard_Fam, ← Finset.card_univ]
  have hcast_symm : ∀ (π : Fam) (c1 c2 : Fin q) (hc : c1 = c2)
      (u : {j : α // f0 j = c1}) (v : {j : α // f0 j = c2}),
      u.1 = v.1 → ((π c1).symm u).1 = ((π c2).symm v).1 := by
    intro π c1 c2 hc u v huv; subst hc; exact congrArg (fun x => ((π c1).symm x).1) (Subtype.ext huv)
  have hcast_fwd : ∀ (π : Fam) (c1 c2 : Fin q) (hc : c1 = c2)
      (u : {j : α // f j = c1}) (v : {j : α // f j = c2}),
      u.1 = v.1 → (π c1 u).1 = (π c2 v).1 := by
    intro π c1 c2 hc u v huv; subst hc; exact congrArg (fun x => (π c1 x).1) (Subtype.ext huv)
  refine Finset.card_bij (fun σ hσ => fun c =>
    { toFun := fun j => ⟨σ j.1, by
        have h := (Finset.mem_filter.mp hσ).2
        have hj := congrFun h j.1
        dsimp [Function.comp] at hj
        rw [hj, j.2]⟩
      invFun := fun j => ⟨σ.symm j.1, by
        have h := (Finset.mem_filter.mp hσ).2
        have hj := congrFun h (σ.symm j.1)
        dsimp [Function.comp] at hj
        rw [Equiv.apply_symm_apply] at hj
        rw [← hj, j.2]⟩
      left_inv := fun j => Subtype.ext (Equiv.symm_apply_apply σ j.1)
      right_inv := fun j => Subtype.ext (Equiv.apply_symm_apply σ j.1) }) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ1 _ σ2 _ heq
    apply Equiv.ext; intro j
    have h := congrArg (fun (π : Fam) => (π (f j) ⟨j, rfl⟩).1) heq
    exact h
  · intro π _
    let σ : Equiv.Perm α :=
      { toFun := fun j => (π (f j) ⟨j, rfl⟩).1
        invFun := fun j => ((π (f0 j)).symm ⟨j, rfl⟩).1
        left_inv := fun j => by
          dsimp only
          have hc : f0 (π (f j) ⟨j, rfl⟩).1 = f j := (π (f j) ⟨j, rfl⟩).2
          rw [hcast_symm π _ _ hc ⟨(π (f j) ⟨j, rfl⟩).1, rfl⟩ (π (f j) ⟨j, rfl⟩) rfl,
            Equiv.symm_apply_apply]
        right_inv := fun j => by
          dsimp only
          have hc : f ((π (f0 j)).symm ⟨j, rfl⟩).1 = f0 j := ((π (f0 j)).symm ⟨j, rfl⟩).2
          rw [hcast_fwd π _ _ hc ⟨((π (f0 j)).symm ⟨j, rfl⟩).1, rfl⟩ ((π (f0 j)).symm ⟨j, rfl⟩) rfl,
            Equiv.apply_symm_apply] }
    have hσ : f0 ∘ σ = f := by
      funext j; exact (π (f j) ⟨j, rfl⟩).2
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, ?_⟩
    funext c
    apply Equiv.ext; intro j
    apply Subtype.ext
    dsimp [σ]
    exact hcast_fwd π (f j.1) c j.2 ⟨j.1, rfl⟩ j rfl

open Classical in
private lemma multinomial_card {α : Type*} [Fintype α] {q : Nat} (b : Fin q → Nat)
    (hb : ∑ c : Fin q, b c = Fintype.card α) :
    (Finset.univ.filter (fun f : α → Fin q =>
      ∀ c : Fin q, (Finset.univ.filter (fun j : α => f j = c)).card = b c)).card =
    (Fintype.card α).factorial / ∏ c : Fin q, (b c).factorial := by
  let F := (Finset.univ : Finset (α → Fin q)).filter (fun f =>
    ∀ c : Fin q, (Finset.univ.filter (fun j : α => f j = c)).card = b c)
  have hcard_sig : Fintype.card α = Fintype.card (Σ c : Fin q, Fin (b c)) := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hb.symm
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard_sig
  let f0 : α → Fin q := fun j => (e j).1
  have hf0 : ∀ c : Fin q, (Finset.univ.filter (fun j : α => f0 j = c)).card = b c := by
    intro c
    rw [← Fintype.card_fin (b c), ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun (i : Fin (b c)) _ => e.symm ⟨c, i⟩) ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0, Equiv.apply_symm_apply]
    · intro i1 _ i2 _ heq
      have h := e.symm.injective heq
      exact eq_of_heq (Sigma.mk.inj h).2
    · intro j hj
      have hc : (e j).1 = c := (Finset.mem_filter.mp hj).2
      rcases h : e j with ⟨c', i⟩
      have hcc : c' = c := by rw [h] at hc; exact hc
      subst hcc
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [← h, Equiv.symm_apply_apply]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm α)), f0 ∘ σ ∈ F := by
    intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
    rw [← hf0 c]
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
      exact hj
    · intro j1 _ j2 _ heq; exact σ.injective heq
    · intro j hj
      refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp, Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp hj).2
  have htot : (Fintype.card α).factorial = F.card * ∏ c : Fin q, (b c).factorial := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => f0 ∘ σ)
      (s := (Finset.univ : Finset (Equiv.Perm α))) (t := F) hmaps
    rw [Finset.card_univ, Fintype.card_perm] at hpart
    rw [hpart]
    have heach : ∀ f ∈ F, (Finset.univ.filter (fun σ : Equiv.Perm α => f0 ∘ σ = f)).card =
        ∏ c : Fin q, (b c).factorial :=
      fun f hf => fiber_equiv_card f f0 b (Finset.mem_filter.mp hf).2 hf0
    rw [Finset.sum_congr rfl heach, Finset.sum_const]
    simp
  have hpos : 0 < ∏ c : Fin q, (b c).factorial :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun c _ => Nat.factorial_ne_zero (b c))
  rw [htot, Nat.mul_div_cancel _ hpos]

open Classical in
private lemma main_thm (n q d : Nat) (hq : 2 ≤ q) (hleq : q ≤ n)
    (x : Fin d → Fin n → Fin q) (a : Fin q → Nat)
    (hsa : (Finset.univ : Finset (Fin q)).sum a = n) (ha_pos : ∀ c : Fin q, 0 < a c)
    (B : ℚ) (E : (Fin d → ℚ) → Prop) :
    let C := Fin q
    let V := Fin n
    let W := V → C
    let P := Fin d → C
    let colors := (Finset.univ : Finset C)
    let sites := (Finset.univ : Finset V)
    let pats := (Finset.univ : Finset P)
    let T := P → C → Fin (n+1)
    let tabs := fun (h : P → Nat) (a : C → Nat) =>
      (Finset.univ : Finset T).filter (fun M =>
        (∀ u, colors.sum (fun c => (M u c).val) = h u) ∧
        ∀ c, pats.sum (fun u => (M u c).val) = a c)
    let mult := fun (h : P → Nat) (M : T) => pats.prod (fun u =>
      (h u).factorial / colors.prod (fun c => (M u c).val.factorial))
    let sumScore := fun (B : ℚ) (M : T) (i : Fin d) =>
      (Finset.univ : Finset (Equiv.Perm C)).sum (fun g =>
        B^(pats.sum (fun u => (M u (g (u i))).val)))
    let words := fun (G : SimpleGraph V) =>
      (Finset.univ : Finset W).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)
    let score := fun (B : ℚ) (G : SimpleGraph V) (x : W) =>
      (words G).sum (fun z => B^((sites.filter (fun j => x j = z j)).card))
    let h := fun u : P => (sites.filter (fun j => (fun i => x i j) = u)).card
    let Z := (Finset.univ : Finset W).filter (fun z =>
      ∀ c, (sites.filter (fun j => z j = c)).card = a c)
    let hosts := Z.image (fun z => SimpleGraph.comap z (⊤ : SimpleGraph C))
    let k := (Finset.range (n+1)).prod (fun s => (colors.filter (fun c => a c = s)).card.factorial)
    k * (hosts.filter (fun G => E (fun i => score B G (x i)))).card =
      ((tabs h a).filter (fun M => E (sumScore B M))).sum (mult h) := by
  intro C V W P colors sites pats T tabs mult sumScore words score h Z hosts k
  let host : W → SimpleGraph V := fun z => SimpleGraph.comap z (⊤ : SimpleGraph C)
  let Z_E : Finset W := Z.filter (fun z => E (fun i => score B (host z) (x i)))
  have hz_surj : ∀ z ∈ Z, Function.Surjective z := by
    intro z hz c
    have hcard : (sites.filter (fun j => z j = c)).card = a c := (Finset.mem_filter.mp hz).2 c
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard ▸ ha_pos c)
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have hperm_k : (Finset.univ.filter (fun g : Equiv.Perm C => ∀ c : C, a (g c) = a c)).card = k := by
    have ha_le : ∀ c : C, a c < n + 1 := by
      intro c
      have hle : a c ≤ (Finset.univ : Finset (Fin q)).sum a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      omega
    let aF : C → Fin (n + 1) := fun c => ⟨a c, ha_le c⟩
    have hfilt_eq : (Finset.univ.filter (fun g : Equiv.Perm C => ∀ c : C, a (g c) = a c)).card =
        (Finset.univ.filter (fun g : Equiv.Perm C => aF ∘ g = aF)).card := by
      congr 1; ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
      constructor
      · intro hg; funext c; exact Fin.ext (hg c)
      · intro hg c; exact congrArg Fin.val (congrFun hg c)
    have hcard := fiber_equiv_card aF aF (fun s : Fin (n + 1) => (colors.filter (fun c => aF c = s)).card)
      (fun _ => rfl) (fun _ => rfl)
    have hcard' : (Finset.univ.filter (fun g : Equiv.Perm C => aF ∘ g = aF)).card =
        ∏ s : Fin (n + 1), (colors.filter (fun c => aF c = s)).card.factorial := by
      rw [← hcard]; congr 1; ext g; simp
    rw [hfilt_eq, hcard']
    dsimp [k]
    rw [← Fin.prod_univ_eq_prod_range (fun s => (colors.filter (fun c => a c = s)).card.factorial) (n + 1)]
    apply Finset.prod_congr rfl
    intro s _
    apply congrArg Nat.factorial
    apply congrArg Finset.card
    ext c
    simp only [colors, Finset.mem_filter, Finset.mem_univ, true_and, aF, Fin.ext_iff]
  have hhost_fiber : ∀ z0 ∈ Z, (Z.filter (fun z => host z = host z0)).card = k := by
    intro z0 hz0
    rw [← hperm_k]
    symm
    refine Finset.card_bij (fun (g : Equiv.Perm C) _ => fun j => g (z0 j)) ?_ ?_ ?_
    · intro g hg
      have hag : ∀ c, a (g c) = a c := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩, ?_⟩
      · have heq : sites.filter (fun j => g (z0 j) = c) = sites.filter (fun j => z0 j = g.symm c) := by
          ext j; simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h1; rw [← h1, Equiv.symm_apply_apply]
          · intro h1; rw [h1, Equiv.apply_symm_apply]
        rw [heq, (Finset.mem_filter.mp hz0).2 (g.symm c)]
        have h1 := hag (g.symm c)
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      · ext u v
        simp only [host, SimpleGraph.comap_adj, SimpleGraph.top_adj, g.injective.ne_iff]
    · intro g1 _ g2 _ heq
      apply Equiv.ext; intro c
      obtain ⟨j, rfl⟩ := hz_surj z0 hz0 c
      exact congrFun heq j
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzZ, hhost⟩
      have hiff : ∀ u v, z u = z v ↔ z0 u = z0 v := by
        intro u v
        have hadj : (host z).Adj u v ↔ (host z0).Adj u v := by rw [hhost]
        simp only [host, SimpleGraph.comap_adj, SimpleGraph.top_adj] at hadj
        tauto
      let rep : C → V := fun c => Classical.choose (hz_surj z0 hz0 c)
      have hrep : ∀ c, z0 (rep c) = c := fun c => Classical.choose_spec (hz_surj z0 hz0 c)
      let f : C → C := fun c => z (rep c)
      have hfz : ∀ j, f (z0 j) = z j := fun j => ((hiff (rep (z0 j)) j).mpr (hrep (z0 j)))
      have hinj : Function.Injective f := by
        intro c1 c2 heq
        have h1 := (hiff (rep c1) (rep c2)).mp heq
        rwa [hrep c1, hrep c2] at h1
      let g : Equiv.Perm C := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      have hgz : (fun j => g (z0 j)) = z := funext hfz
      have hag : ∀ c, a (g c) = a c := by
        intro c
        rw [← (Finset.mem_filter.mp hzZ).2 (g c), ← (Finset.mem_filter.mp hz0).2 c]
        congr 1; ext j
        simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
        have hgzj : g (z0 j) = z j := hfz j
        rw [← hgzj]
        exact g.injective.eq_iff
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hag⟩, hgz⟩
  have hlhs : k * (hosts.filter (fun G => E (fun i => score B G (x i)))).card = Z_E.card := by
    have hmaps : ∀ z ∈ Z_E, host z ∈ hosts.filter (fun G => E (fun i => score B G (x i))) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzZ, hE⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hzZ, rfl⟩, hE⟩
    have hpart := Finset.card_eq_sum_card_fiberwise (f := host)
      (s := Z_E) (t := hosts.filter (fun G => E (fun i => score B G (x i)))) hmaps
    rw [hpart]
    have heach : ∀ G ∈ hosts.filter (fun G => E (fun i => score B G (x i))),
        (Z_E.filter (fun z => host z = G)).card = k := by
      intro G hG
      rcases Finset.mem_filter.mp hG with ⟨hGh, hEG⟩
      rcases Finset.mem_image.mp hGh with ⟨z0, hz0, rfl⟩
      have hfeq : Z_E.filter (fun z => host z = host z0) = Z.filter (fun z => host z = host z0) := by
        ext z
        simp only [Z_E, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hzZ, _⟩, hh⟩; exact ⟨hzZ, hh⟩
        · rintro ⟨hzZ, hh⟩; exact ⟨⟨hzZ, by rw [hh]; exact hEG⟩, hh⟩
      rw [hfeq]
      exact hhost_fiber z0 hz0
    rw [Finset.sum_congr rfl heach, Finset.sum_const]
    simp [Nat.mul_comm]
  have hwords : ∀ z ∈ Z, words (host z) = Finset.univ.image (fun g : Equiv.Perm C => fun j => g (z j)) := by
    intro z hz
    ext w
    simp only [words, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hprop
      let rep : C → V := fun c => Classical.choose (hz_surj z hz c)
      have hrep : ∀ c, z (rep c) = c := fun c => Classical.choose_spec (hz_surj z hz c)
      let f : C → C := fun c => w (rep c)
      have hinj : Function.Injective f := by
        intro c1 c2 heq
        by_contra hne
        have hadj : (host z).Adj (rep c1) (rep c2) := by
          simp only [host, SimpleGraph.comap_adj, SimpleGraph.top_adj, hrep c1, hrep c2]
          exact hne
        exact hprop (rep c1) (rep c2) hadj heq
      let g : Equiv.Perm C := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      refine ⟨g, ?_⟩
      funext j
      let c0 := g.symm (w j)
      have hc0 : g c0 = w j := Equiv.apply_symm_apply g (w j)
      have heq_c : c0 = z j := by
        by_contra hne
        have hadj : (host z).Adj (rep c0) j := by
          simp only [host, SimpleGraph.comap_adj, SimpleGraph.top_adj, hrep c0]
          exact hne
        exact hprop (rep c0) j hadj hc0
      rw [← heq_c, hc0]
    · rintro ⟨g, rfl⟩ u v huv
      simp only [host, SimpleGraph.comap_adj, SimpleGraph.top_adj] at huv
      exact g.injective.ne huv
  let pat : V → P := fun j i => x i j
  let Ψ : W → T := fun z u c =>
    ⟨(sites.filter (fun j => pat j = u ∧ z j = c)).card,
      Nat.lt_succ_of_le ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_univ, Fintype.card_fin]))⟩
  have hΨ_row : ∀ (z : W) (u : P), colors.sum (fun c => (Ψ z u c).val) = h u := by
    intro z u
    have hpart := Finset.card_eq_sum_card_fiberwise (f := z)
      (s := sites.filter (fun j => pat j = u)) (t := colors) (fun _ _ => Finset.mem_univ _)
    dsimp [h]
    rw [hpart]
    apply Finset.sum_congr rfl; intro c _
    dsimp [Ψ]; congr 1; ext j; simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
  have hΨ_col : ∀ (z : W) (c : C), pats.sum (fun u => (Ψ z u c).val) = (sites.filter (fun j => z j = c)).card := by
    intro z c
    have hpart := Finset.card_eq_sum_card_fiberwise (f := pat)
      (s := sites.filter (fun j => z j = c)) (t := pats) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    apply Finset.sum_congr rfl; intro u _
    dsimp [Ψ]; congr 1; ext j; simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hscore_eq : ∀ z ∈ Z, ∀ i : Fin d, score B (host z) (x i) = sumScore B (Ψ z) i := by
    intro z hz i
    dsimp [score, sumScore]
    rw [hwords z hz, Finset.sum_image]
    · rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm C))]
      apply Finset.sum_congr rfl; intro g _
      congr 1
      have hfeq : sites.filter (fun j => x i j = ((Equiv.inv (Equiv.Perm C)) g) (z j)) =
          sites.filter (fun j => z j = g (pat j i)) := by
        ext j; simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and, pat, Equiv.inv_apply]
        constructor
        · intro h1; rw [h1]; simp
        · intro h1; rw [h1]; simp
      rw [hfeq]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := pat)
        (s := sites.filter (fun j => z j = g (pat j i))) (t := pats) (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      apply Finset.sum_congr rfl; intro u _
      dsimp [Ψ]; congr 1; ext j
      simp only [sites, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
      · rintro ⟨rfl, h1⟩; exact ⟨h1, rfl⟩
    · intro g1 _ g2 _ heq
      apply Equiv.ext; intro c
      obtain ⟨j, rfl⟩ := hz_surj z hz c
      exact congrFun heq j
  have hΨ_fiber : ∀ M ∈ tabs h a, ((Finset.univ : Finset W).filter (fun z => Ψ z = M)).card = mult h M := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨_, hrow, _⟩
    let S : P → Finset V := fun u => sites.filter (fun j => pat j = u)
    let F_u : P → Type := fun u => {f : ↥(S u) → C // ∀ c : C,
      (Finset.univ.filter (fun j : ↥(S u) => f j = c)).card = (M u c).val}
    have hcard_Fu : ∀ u : P, Fintype.card (F_u u) =
        (h u).factorial / colors.prod (fun c => (M u c).val.factorial) := by
      intro u
      rw [Fintype.card_subtype]
      have hb : ∑ c : C, (M u c).val = Fintype.card ↥(S u) := by
        rw [Fintype.card_coe]; exact hrow u
      have hmc := multinomial_card (α := ↥(S u)) (fun c => (M u c).val) hb
      rw [Fintype.card_coe] at hmc
      have hSu : (S u).card = h u := rfl
      rw [hSu] at hmc
      convert hmc
    have hcard_pi : Fintype.card (∀ u : P, F_u u) = mult h M := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl; intro u _
      exact hcard_Fu u
    rw [← hcard_pi, ← Finset.card_univ]
    refine Finset.card_bij (fun z hz => fun u =>
      ⟨fun j => z j.1, fun c => by
        have hΨeq := (Finset.mem_filter.mp hz).2
        have hc : (Ψ z u c).val = (M u c).val := congrArg Fin.val (congrFun (congrFun hΨeq u) c)
        rw [← hc]
        dsimp [Ψ]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp j.2).2, (Finset.mem_filter.mp hj).2⟩
        · intro j1 _ j2 _ heq; exact Subtype.ext heq
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hpj, hzj⟩
          exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzj⟩, rfl⟩⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z1 _ z2 _ heq
      funext j
      exact congrFun (congrArg Subtype.val (congrFun heq (pat j)))
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro φ _
      let z : W := fun j => (φ (pat j)).1 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hΨz : Ψ z = M := by
        funext u c
        apply Fin.ext
        rw [← (φ u).2 c]
        dsimp [Ψ]
        symm
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          have hpj : pat j.1 = u := (Finset.mem_filter.mp j.2).2
          have hfj : (φ u).1 j = c := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj, ?_⟩
          dsimp [z]
          have hcast : ∀ (u1 u2 : P) (hu : u1 = u2) (j1 : ↥(S u1)),
              (φ u1).1 j1 = (φ u2).1 ⟨j1.1, hu ▸ j1.2⟩ := by
            rintro u1 _ rfl j1; rfl
          rw [hcast (pat j.1) u hpj ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩]
          exact hfj
        · intro j1 _ j2 _ heq; exact Subtype.ext heq
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨_, hpj, hzj⟩
          refine ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpj⟩⟩, ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hcast : ∀ (u1 u2 : P) (hu : u1 = u2) (j1 : ↥(S u1)),
              (φ u1).1 j1 = (φ u2).1 ⟨j1.1, hu ▸ j1.2⟩ := by
            rintro u1 _ rfl j1; rfl
          rw [← hcast (pat j) u hpj ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩]
          exact hzj
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨz⟩, ?_⟩
      funext u; apply Subtype.ext; funext j
      have hpj : pat j.1 = u := (Finset.mem_filter.mp j.2).2
      dsimp [z]
      have hcast : ∀ (u1 u2 : P) (hu : u1 = u2) (j1 : ↥(S u1)),
          (φ u1).1 j1 = (φ u2).1 ⟨j1.1, hu ▸ j1.2⟩ := by
        rintro u1 _ rfl j1; rfl
      rw [hcast (pat j.1) u hpj ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩]
  have hrhs : Z_E.card = ((tabs h a).filter (fun M => E (sumScore B M))).sum (mult h) := by
    have hmaps : ∀ z ∈ Z_E, Ψ z ∈ (tabs h a).filter (fun M => E (sumScore B M)) := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzZ, hEz⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΨ_row z, fun c => ?_⟩, ?_⟩
      · rw [hΨ_col z c]; exact (Finset.mem_filter.mp hzZ).2 c
      · have hsc : (fun i => score B (host z) (x i)) = sumScore B (Ψ z) :=
          funext fun i => hscore_eq z hzZ i
        rwa [← hsc]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Ψ)
      (s := Z_E) (t := (tabs h a).filter (fun M => E (sumScore B M))) hmaps
    rw [hpart]
    apply Finset.sum_congr rfl
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMtab, hEM⟩
    have hfeq : Z_E.filter (fun z => Ψ z = M) = (Finset.univ : Finset W).filter (fun z => Ψ z = M) := by
      ext z
      simp only [Z_E, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hΨ⟩; exact hΨ
      · intro hΨ
        have hzZ : z ∈ Z := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c => ?_⟩
          rw [← hΨ_col z c, hΨ]
          exact (Finset.mem_filter.mp hMtab).2.2 c
        have hsc : (fun i => score B (host z) (x i)) = sumScore B M := by
          funext i; rw [hscore_eq z hzZ i, hΨ]
        exact ⟨⟨hzZ, hsc ▸ hEM⟩, hΨ⟩
    rw [hfeq]
    exact hΨ_fiber M hMtab
  rw [hlhs, hrhs]

open Classical in
private lemma main_thm_wrap (n q d : Nat) (hq : 2 ≤ q) (hleq : q ≤ n)
    (x : Fin d → Fin n → Fin q) (a : Fin q → Nat)
    (hsa : (Finset.univ : Finset (Fin q)).sum a = n) (ha_pos : ∀ c : Fin q, 0 < a c)
    (B : ℚ) (E : (Fin d → ℚ) → Prop)
    (k0 : Nat)
    (hk0 : k0 = (Finset.range (n+1)).prod (fun s => ((Finset.univ : Finset (Fin q)).filter (fun c => a c = s)).card.factorial))
    (hosts0 : Finset (SimpleGraph (Fin n)))
    (hhosts0 : hosts0 = ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z =>
      ∀ c, ((Finset.univ : Finset (Fin n)).filter (fun j => z j = c)).card = a c)).image
      (fun z => SimpleGraph.comap z (⊤ : SimpleGraph (Fin q))))
    (score0 : SimpleGraph (Fin n) → (Fin n → Fin q) → ℚ)
    (hscore0 : ∀ G y, score0 G y =
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)).sum
        (fun z => B ^ (((Finset.univ : Finset (Fin n)).filter (fun j => y j = z j)).card)))
    (tabs0 : Finset ((Fin d → Fin q) → Fin q → Fin (n+1)))
    (htabs0 : tabs0 = (Finset.univ : Finset ((Fin d → Fin q) → Fin q → Fin (n+1))).filter (fun M =>
      (∀ u, (Finset.univ : Finset (Fin q)).sum (fun c => (M u c).val) =
        ((Finset.univ : Finset (Fin n)).filter (fun j => (fun i => x i j) = u)).card) ∧
      ∀ c, (Finset.univ : Finset (Fin d → Fin q)).sum (fun u => (M u c).val) = a c))
    (sumScore0 : ((Fin d → Fin q) → Fin q → Fin (n+1)) → Fin d → ℚ)
    (hsumScore0 : ∀ M i, sumScore0 M i =
      (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g =>
        B ^ ((Finset.univ : Finset (Fin d → Fin q)).sum (fun u => (M u (g (u i))).val))))
    (mult0 : ((Fin d → Fin q) → Fin q → Fin (n+1)) → Nat)
    (hmult0 : ∀ M, mult0 M =
      (Finset.univ : Finset (Fin d → Fin q)).prod (fun u =>
        (((Finset.univ : Finset (Fin n)).filter (fun j => (fun i => x i j) = u)).card).factorial /
          (Finset.univ : Finset (Fin q)).prod (fun c => (M u c).val.factorial)))
    (d1 : DecidablePred (fun G => E (fun i => score0 G (x i))))
    (d2 : DecidablePred (fun M => E (sumScore0 M))) :
    k0 * (@Finset.filter _ (fun G => E (fun i => score0 G (x i))) d1 hosts0).card =
      (@Finset.filter _ (fun M => E (sumScore0 M)) d2 tabs0).sum mult0 := by
  subst hk0; subst hhosts0; subst htabs0
  have hsc : score0 = fun G y =>
      ((Finset.univ : Finset (Fin n → Fin q)).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)).sum
        (fun z => B ^ (((Finset.univ : Finset (Fin n)).filter (fun j => y j = z j)).card)) :=
    funext fun G => funext fun y => hscore0 G y
  have hss : sumScore0 = fun M i =>
      (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g =>
        B ^ ((Finset.univ : Finset (Fin d → Fin q)).sum (fun u => (M u (g (u i))).val))) :=
    funext fun M => funext fun i => hsumScore0 M i
  have hmu : mult0 = fun M =>
      (Finset.univ : Finset (Fin d → Fin q)).prod (fun u =>
        (((Finset.univ : Finset (Fin n)).filter (fun j => (fun i => x i j) = u)).card).factorial /
          (Finset.univ : Finset (Fin q)).prod (fun c => (M u c).val.factorial)) :=
    funext hmult0
  subst hsc; subst hss; subst hmu
  rw [Subsingleton.elim d1 (Classical.decPred _), Subsingleton.elim d2 (Classical.decPred _)]
  exact main_thm n q d hq hleq x a hsa ha_pos B E

end PEqualNP.Outside.L_meta_69723_aux

theorem PEqualNP.Outside.L_meta_69723 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q d : Nat), 2 ≤ q → q ≤ n →
  let C := Fin q
  let V := Fin n
  let W := V → C
  let P := Fin d → C
  let colors := (Finset.univ : Finset C)
  let sites := (Finset.univ : Finset V)
  let pats := (Finset.univ : Finset P)
  let T := P → C → Fin (n+1)
  let tabs := fun (h : P → Nat) (a : C → Nat) =>
    (Finset.univ : Finset T).filter (fun M =>
      (∀ u, colors.sum (fun c => (M u c).val) = h u) ∧
      ∀ c, pats.sum (fun u => (M u c).val) = a c)
  let mult := fun (h : P → Nat) (M : T) => pats.prod (fun u =>
    (h u).factorial / colors.prod (fun c => (M u c).val.factorial))
  let sumScore := fun (B : ℚ) (M : T) (i : Fin d) =>
    (Finset.univ : Finset (Equiv.Perm C)).sum (fun g =>
      B^(pats.sum (fun u => (M u (g (u i))).val)))
  let words := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset W).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)
  let score := fun (B : ℚ) (G : SimpleGraph V) (x : W) =>
    (words G).sum (fun z => B^((sites.filter (fun j => x j = z j)).card))
  ∀ (x : Fin d → W) (a : C → Nat), colors.sum a = n → (∀ c, 0 < a c) →
    let h := fun u : P => (sites.filter (fun j => (fun i => x i j) = u)).card
    let Z := (Finset.univ : Finset W).filter (fun z =>
      ∀ c, (sites.filter (fun j => z j = c)).card = a c)
    let hosts := Z.image (fun z => SimpleGraph.comap z (⊤ : SimpleGraph C))
    let k := (Finset.range (n+1)).prod (fun s => (colors.filter (fun c => a c = s)).card.factorial)
    ∀ (B : ℚ) (E : (Fin d → ℚ) → Prop),
      k * (hosts.filter (fun G => E (fun i => score B G (x i)))).card =
        ((tabs h a).filter (fun M => E (sumScore B M))).sum (mult h)) := by
  intro n q d hq hleq C V W P colors sites pats T tabs mult sumScore words score x a hsa ha_pos h Z hosts k B E
  have hsa' : (Finset.univ : Finset (Fin q)).sum a = n := hsa
  exact PEqualNP.Outside.L_meta_69723_aux.main_thm_wrap n q d hq hleq x a hsa' ha_pos B E k
    (Finset.prod_congr rfl fun s _ => congrArg Nat.factorial (congrArg Finset.card (by ext c; simp [colors])))
    hosts
    (by
      ext G
      simp only [hosts, Z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, fun c => by rw [← hz c]; exact congrArg Finset.card (by ext j; simp [sites]), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, fun c => by rw [← hz c]; exact congrArg Finset.card (by ext j; simp [sites]), rfl⟩)
    (score B)
    (fun G y => Finset.sum_congr (by ext z; simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) fun z _ =>
      congrArg (B ^ ·) (congrArg Finset.card (by ext j; simp [sites])))
    (tabs h a)
    (by
      ext M
      simp only [tabs, h, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun u => ?_, fun c => ?_⟩
        · exact (Finset.sum_congr (by ext c; simp [colors]) (fun _ _ => rfl)).trans
            ((h1 u).trans (congrArg Finset.card (by ext j; simp [sites])))
        · exact (Finset.sum_congr (by ext u; simp [pats]) (fun _ _ => rfl)).trans (h2 c)
      · rintro ⟨h1, h2⟩
        refine ⟨fun u => ?_, fun c => ?_⟩
        · exact (Finset.sum_congr (by ext c; simp [colors]) (fun _ _ => rfl)).trans
            ((h1 u).trans (congrArg Finset.card (by ext j; simp [sites])))
        · exact (Finset.sum_congr (by ext u; simp [pats]) (fun _ _ => rfl)).trans (h2 c))
    (sumScore B)
    (fun M i => Finset.sum_congr (by ext g; simp) fun g _ =>
      congrArg (B ^ ·) (Finset.sum_congr (by ext u; simp [pats]) (fun _ _ => rfl)))
    (mult h)
    (fun M => Finset.prod_congr (by ext u; simp [pats]) fun u _ =>
      congrArg₂ (· / ·)
        (congrArg Nat.factorial (congrArg Finset.card (by ext j; simp [sites])))
        (Finset.prod_congr (by ext c; simp [colors]) (fun _ _ => rfl)))
    _ _
