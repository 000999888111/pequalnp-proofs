import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70826

theorem mem_filter_univ_g {α : Type} {F : Fintype α} {p : α → Prop} {d : DecidablePred p} {x : α} :
    x ∈ @Finset.filter α p d (@Finset.univ α F) ↔ p x := by
  simp

def R (n h : Nat) (G : SimpleGraph (Fin n)) (u v : Fin (n+2*h)) : Prop :=
  (∃ i j : Fin n, i.val = u.val ∧ j.val = v.val ∧ G.Adj i j) ∨
  (u.val < h ∧ (v.val = n + u.val ∨ v.val = n + h + u.val)) ∨
  (n ≤ u.val ∧ u.val < n + h ∧ v.val = u.val + h) ∨
  (n + h ≤ u.val ∧ v.val = h)

def HH (n h : Nat) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n+2*h)) :=
  SimpleGraph.fromRel (R n h G)

theorem HH_adj (n h : Nat) (G : SimpleGraph (Fin n)) (u v : Fin (n+2*h)) :
    (HH n h G).Adj u v ↔ u ≠ v ∧ (R n h G u v ∨ R n h G v u) := by
  simp [HH, SimpleGraph.fromRel_adj]

theorem old_iff (n h : Nat) (G : SimpleGraph (Fin n)) (hn : h + 3 ≤ n) :
    ∀ i j : Fin n, ∀ u v : Fin (n+2*h), u.val = i.val → v.val = j.val →
      (G.Adj i j ↔ (HH n h G).Adj u v) := by
  intro i j u v hu hv
  rw [HH_adj]
  constructor
  · intro hG
    refine ⟨fun e => G.ne_of_adj hG (Fin.ext (by rw [← hu, ← hv, e])), Or.inl (Or.inl ⟨i, j, hu.symm, hv.symm, hG⟩)⟩
  · rintro ⟨-, h1 | h1⟩
    · rcases h1 with ⟨i', j', hi', hj', hG⟩ | ⟨h2, h3 | h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
      · have e1 : i' = i := Fin.ext (by omega)
        have e2 : j' = j := Fin.ext (by omega)
        subst e1; subst e2; exact hG
      all_goals omega
    · rcases h1 with ⟨i', j', hi', hj', hG⟩ | ⟨h2, h3 | h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
      · have e1 : i' = j := Fin.ext (by omega)
        have e2 : j' = i := Fin.ext (by omega)
        subst e1; subst e2; exact hG.symm
      all_goals omega

theorem mark_deg (n h : Nat) (G : SimpleGraph (Fin n)) (hn : h + 3 ≤ n)
    (u : Fin (n+2*h)) (h1 : n ≤ u.val) (h2 : u.val < n + h) {d : DecidablePred (fun v => (HH n h G).Adj u v)} :
    (@Finset.filter _ (fun v => (HH n h G).Adj u v) d Finset.univ).card = 2 := by
  have key : @Finset.filter _ (fun v => (HH n h G).Adj u v) d Finset.univ =
      {(⟨u.val - n, by omega⟩ : Fin (n+2*h)), (⟨u.val + h, by omega⟩ : Fin (n+2*h))} := by
    ext v
    rw [mem_filter_univ_g, HH_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    constructor
    · rintro ⟨-, h3 | h3⟩
      · rcases h3 with ⟨i', j', hi', hj', hG⟩ | ⟨h4, h5 | h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
        all_goals omega
      · rcases h3 with ⟨i', j', hi', hj', hG⟩ | ⟨h4, h5 | h5⟩ | ⟨h4, h5, h6⟩ | ⟨h4, h5⟩
        all_goals omega
    · intro h3
      refine ⟨fun e => by rw [Fin.ext_iff] at e; omega, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
  rw [key]
  apply Finset.card_pair
  intro e; rw [Fin.ext_iff] at e; simp at e; omega

theorem aux_pal (n h : Nat) (G : SimpleGraph (Fin n)) (hn : h + 3 ≤ n) :
    ∀ u : Fin (n+2*h), n+h ≤ u.val → ∃ v : Fin (n+2*h),
        h ≤ v.val ∧ v.val < h+3 ∧ (HH n h G).Adj u v := by
  intro u hu
  refine ⟨⟨h, by omega⟩, le_refl _, by simp, ?_⟩
  rw [HH_adj]
  refine ⟨fun e => by rw [Fin.ext_iff] at e; simp at e; omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨hu, rfl⟩)))⟩

def phi (n h : Nat) (hn : h + 3 ≤ n) (f : Fin n → Fin 3) (S : Finset (Fin h)) (w : Fin h → Fin 3)
    (t : Fin h → Fin 3) (v : Fin (n+2*h)) : Fin 3 :=
  if hv : v.val < n then f ⟨v.val, hv⟩
  else if hv2 : v.val < n + h then
    (if (⟨v.val - n, by omega⟩ : Fin h) ∈ S then w ⟨v.val - n, by omega⟩ else 0)
  else t ⟨v.val - n - h, by omega⟩

theorem phi_old (n h : Nat) (hn : h + 3 ≤ n) (f : Fin n → Fin 3) (S : Finset (Fin h)) (w : Fin h → Fin 3)
    (t : Fin h → Fin 3) (v : Fin (n+2*h)) (u : Fin n) (e : v.val = u.val) :
    phi n h hn f S w t v = f u := by
  unfold phi
  rw [dif_pos (by omega)]
  exact congrArg f (Fin.ext e)

theorem phi_mark (n h : Nat) (hn : h + 3 ≤ n) (f : Fin n → Fin 3) (S : Finset (Fin h)) (w : Fin h → Fin 3)
    (t : Fin h → Fin 3) (v : Fin (n+2*h)) (i : Fin h) (e : v.val = n + i.val) :
    phi n h hn f S w t v = if i ∈ S then w i else 0 := by
  unfold phi
  rw [dif_neg (by omega), dif_pos (by omega)]
  have e2 : (⟨v.val - n, by omega⟩ : Fin h) = i := Fin.ext (by simp; omega)
  rw [e2]

theorem phi_aux (n h : Nat) (hn : h + 3 ≤ n) (f : Fin n → Fin 3) (S : Finset (Fin h)) (w : Fin h → Fin 3)
    (t : Fin h → Fin 3) (v : Fin (n+2*h)) (i : Fin h) (e : v.val = n + h + i.val) :
    phi n h hn f S w t v = t i := by
  unfold phi
  rw [dif_neg (by omega), dif_neg (by omega)]
  exact congrArg t (Fin.ext (by simp; omega))

theorem cases3 (n h : Nat) (v : Fin (n+2*h)) :
    (∃ u : Fin n, v.val = u.val) ∨ (∃ i : Fin h, v.val = n + i.val) ∨
      (∃ i : Fin h, v.val = n + h + i.val) := by
  by_cases h1 : v.val < n
  · exact Or.inl ⟨⟨v.val, h1⟩, rfl⟩
  by_cases h2 : v.val < n + h
  · exact Or.inr (Or.inl ⟨⟨v.val - n, by omega⟩, by simp; omega⟩)
  · exact Or.inr (Or.inr ⟨⟨v.val - n - h, by omega⟩, by simp; omega⟩)

def Aset (h : Nat) (S : Finset (Fin h)) (w p : Fin h → Fin 3) (i : Fin h) : Finset (Fin 3) :=
  if i ∈ S then Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ p i ∧ w i ≠ p i ∧ w i ≠ x)
  else Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ p i)

theorem memA (h : Nat) (S : Finset (Fin h)) (w p : Fin h → Fin 3) (i : Fin h) (x : Fin 3) :
    x ∈ Aset h S w p i ↔ x ≠ 0 ∧ x ≠ p i ∧ (i ∈ S → w i ≠ p i ∧ w i ≠ x) := by
  unfold Aset
  by_cases hS : i ∈ S
  · simp only [hS, if_true, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  · simp only [hS, if_false, Finset.mem_filter, Finset.mem_univ, true_and, false_imp_iff, and_true]

theorem cIn : ∀ a b : Fin 3, a ≠ 2 →
    (Finset.univ.filter (fun x : Fin 3 => x ≠ 0 ∧ x ≠ a ∧ b ≠ a ∧ b ≠ x)).card =
      if (b = 0 ↔ a = 1) then 1 else 0 := by
  decide

theorem cOut : ∀ a : Fin 3, a ≠ 2 →
    (Finset.univ.filter (fun x : Fin 3 => x ≠ 0 ∧ x ≠ a)).card = if a = 0 then 2 else 1 := by
  decide

theorem cardA (h : Nat) (S : Finset (Fin h)) (w p : Fin h → Fin 3) (i : Fin h) (hp : p i ≠ 2) :
    (Aset h S w p i).card = if i ∈ S then (if (w i = 0 ↔ p i = 1) then 1 else 0)
      else (if p i = 0 then 2 else 1) := by
  unfold Aset
  by_cases hS : i ∈ S
  · simp only [hS, if_true]; exact cIn _ _ hp
  · simp only [hS, if_false]; exact cOut _ hp

theorem count (n h : Nat) (G : SimpleGraph (Fin n)) (hn : h + 3 ≤ n)
    (hport : ∀ u v : Fin n, u.val < h → v.val = h+2 → G.Adj u v)
    (f : Fin n → Fin 3) (hf : ∀ u v, G.Adj u v → f u ≠ f v)
    (hfp : ∀ j : Fin 3, ∀ u : Fin n, u.val = h+j.val → f u = j)
    (S : Finset (Fin h)) (w : Fin h → Fin 3)
    (X : Finset (Fin (n+2*h) → Fin 3))
    (hX : ∀ g, g ∈ X ↔ ((∀ u : Fin n, ∀ v : Fin (n+2*h), v.val = u.val → g v = f u) ∧
      (∀ v, ¬(v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ S, v.val = n+i.val) → g v = 0) ∧
      (∀ i ∈ S, ∀ v : Fin (n+2*h), v.val = n+i.val → g v = w i) ∧
      ∀ u v, (u.val < n ∨ n+h ≤ u.val ∨ ∃ i ∈ S, u.val = n+i.val) →
        (v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ S, v.val = n+i.val) →
        (HH n h G).Adj u v → g u ≠ g v))
    (F : Finset (Fin h)) (hF : ∀ i, i ∈ F ↔ i ∉ S ∧ ∀ u : Fin n, u.val = i.val → f u = 0)
    {dI : Decidable (∀ i ∈ S, (w i = 0 ↔ ∀ u : Fin n, u.val = i.val → f u = 1))} :
    X.card = @ite _ (∀ i ∈ S, (w i = 0 ↔ ∀ u : Fin n, u.val = i.val → f u = 1)) dI (2^F.card) 0 := by
  obtain ⟨p, hp⟩ : ∃ p : Fin h → Fin 3, ∀ i, p i = f ⟨i.val, by omega⟩ := ⟨_, fun i => rfl⟩
  have has_iff : ∀ (i : Fin h) (a : Fin 3), (∀ u : Fin n, u.val = i.val → f u = a) ↔ p i = a := by
    intro i a
    rw [hp]
    constructor
    · intro H; exact H _ rfl
    · intro H u hu
      rw [← H]; exact congrArg f (Fin.ext hu)
  have hp2 : ∀ i, p i ≠ 2 := by
    intro i
    rw [hp, ← hfp 2 ⟨h+2, by omega⟩ rfl]
    exact hf _ _ (hport _ _ (by simp) rfl)
  have hpal : f ⟨h, by omega⟩ = 0 := hfp 0 _ rfl

  have adj_ap : ∀ i : Fin h, (HH n h G).Adj ⟨n+h+i.val, by omega⟩ ⟨h, by omega⟩ := by
    intro i; rw [HH_adj]
    refine ⟨fun e => by rw [Fin.ext_iff] at e; simp at e; omega, Or.inl (Or.inr (Or.inr (Or.inr ⟨by simp, rfl⟩)))⟩
  have adj_pa : ∀ i : Fin h, (HH n h G).Adj ⟨i.val, by omega⟩ ⟨n+h+i.val, by omega⟩ := by
    intro i; rw [HH_adj]
    refine ⟨fun e => by rw [Fin.ext_iff] at e; simp at e; omega, Or.inl (Or.inr (Or.inl ⟨by simp, Or.inr rfl⟩))⟩
  have adj_pm : ∀ i : Fin h, (HH n h G).Adj ⟨i.val, by omega⟩ ⟨n+i.val, by omega⟩ := by
    intro i; rw [HH_adj]
    refine ⟨fun e => by rw [Fin.ext_iff] at e; simp at e; omega, Or.inl (Or.inr (Or.inl ⟨by simp, Or.inl rfl⟩))⟩
  have adj_ma : ∀ i : Fin h, (HH n h G).Adj ⟨n+i.val, by omega⟩ ⟨n+h+i.val, by omega⟩ := by
    intro i; rw [HH_adj]
    refine ⟨fun e => by have := i.isLt; rw [Fin.ext_iff] at e; simp at e; omega,
      Or.inl (Or.inr (Or.inr (Or.inl ⟨by simp, by simp, by simp; omega⟩)))⟩
  have card_eq : X.card = (Fintype.piFinset (Aset h S w p)).card := by
    apply Finset.card_nbij' (fun g k => g ⟨n+h+k.val, by omega⟩) (phi n h hn f S w)
    · intro g hg
      rw [Finset.mem_coe, hX] at hg
      obtain ⟨h1, h2, h3, h4⟩ := hg
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro k
      rw [memA]
      have kA : n + h ≤ (⟨n+h+k.val, by omega⟩ : Fin (n+2*h)).val := by simp
      have gpal : g ⟨h, by omega⟩ = 0 := (h1 ⟨h, by omega⟩ _ rfl).trans hpal
      have gport : g ⟨k.val, by omega⟩ = p k := (h1 ⟨k.val, by omega⟩ _ rfl).trans (hp k).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [← gpal]
        exact h4 _ _ (Or.inr (Or.inl kA)) (Or.inl (by simp; omega)) (adj_ap k)
      · rw [← gport]
        exact (h4 _ _ (Or.inl (by simp; omega)) (Or.inr (Or.inl kA)) (adj_pa k)).symm
      · intro hk
        have gm : g ⟨n+k.val, by omega⟩ = w k := h3 k hk _ rfl
        have km : ((⟨n+k.val, by omega⟩ : Fin (n+2*h)).val < n ∨ n+h ≤ (⟨n+k.val, by omega⟩ : Fin (n+2*h)).val ∨
            ∃ i ∈ S, (⟨n+k.val, by omega⟩ : Fin (n+2*h)).val = n+i.val) := Or.inr (Or.inr ⟨k, hk, rfl⟩)
        refine ⟨?_, ?_⟩
        · rw [← gm, ← gport]
          exact (h4 _ _ (Or.inl (by simp; omega)) km (adj_pm k)).symm
        · rw [← gm]
          exact h4 _ _ km (Or.inr (Or.inl kA)) (adj_ma k)
    · intro t ht
      rw [Finset.mem_coe, Fintype.mem_piFinset] at ht
      have hA : ∀ k, t k ≠ 0 ∧ t k ≠ p k ∧ (k ∈ S → w k ≠ p k ∧ w k ≠ t k) := fun k => (memA _ _ _ _ _ _).1 (ht k)
      rw [Finset.mem_coe, hX]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro u v e; exact phi_old _ _ _ _ _ _ _ _ _ e
      · intro v hv
        rcases cases3 n h v with ⟨u, e⟩ | ⟨i, e⟩ | ⟨i, e⟩
        · exact absurd (Or.inl (by omega)) hv
        · rw [phi_mark _ _ _ _ _ _ _ _ i e]
          have : i ∉ S := fun hi => hv (Or.inr (Or.inr ⟨i, hi, e⟩))
          simp only [this, if_false]
        · exact absurd (Or.inr (Or.inl (by omega))) hv
      · intro i hi v e
        rw [phi_mark _ _ _ _ _ _ _ _ i e]
        simp only [hi, if_true]
      · have key : ∀ u v : Fin (n+2*h), (u.val < n ∨ n+h ≤ u.val ∨ ∃ i ∈ S, u.val = n+i.val) →
            (v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ S, v.val = n+i.val) → R n h G u v →
            phi n h hn f S w t u ≠ phi n h hn f S w t v := by
          intro u v ku kv r
          rcases r with ⟨i, j, hi, hj, hG⟩ | ⟨h2, h3 | h3⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3⟩
          · rw [phi_old _ _ _ _ _ _ _ _ i hi.symm, phi_old _ _ _ _ _ _ _ _ j hj.symm]
            exact hf _ _ hG
          · have e1 : u.val = (⟨u.val, by omega⟩ : Fin n).val := rfl
            rw [phi_old _ _ _ _ _ _ _ _ _ e1]
            obtain ⟨i, hi, e⟩ : ∃ i ∈ S, v.val = n + i.val := by
              rcases kv with kv | kv | kv
              · omega
              · omega
              · exact kv
            rw [phi_mark _ _ _ _ _ _ _ _ i e]
            simp only [hi, if_true]
            have ei : (⟨u.val, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := Fin.ext (by simp; omega)
            rw [ei, ← hp]
            exact ((hA i).2.2 hi).1.symm
          · have e1 : u.val = (⟨u.val, by omega⟩ : Fin n).val := rfl
            rw [phi_old _ _ _ _ _ _ _ _ _ e1]
            rw [phi_aux _ _ _ _ _ _ _ _ ⟨u.val, h2⟩ (by simp; omega)]
            have := (hA ⟨u.val, h2⟩).2.1
            rw [hp] at this
            exact Ne.symm this
          · obtain ⟨i, hi, e⟩ : ∃ i ∈ S, u.val = n + i.val := by
              rcases ku with ku | ku | ku
              · omega
              · omega
              · exact ku
            rw [phi_mark _ _ _ _ _ _ _ _ i e, phi_aux _ _ _ _ _ _ _ _ i (by omega)]
            simp only [hi, if_true]
            exact ((hA i).2.2 hi).2
          · rw [phi_aux _ _ _ _ _ _ _ _ ⟨u.val - n - h, by omega⟩ (by simp; omega)]
            rw [phi_old _ _ _ _ _ _ _ _ ⟨h, by omega⟩ (by simp; omega), hpal]
            exact (hA _).1
        intro u v ku kv hadj
        rw [HH_adj] at hadj
        rcases hadj.2 with r | r
        · exact key u v ku kv r
        · exact Ne.symm (key v u kv ku r)
    · intro g hg
      rw [Finset.mem_coe, hX] at hg
      obtain ⟨h1, h2, h3, h4⟩ := hg
      funext v
      rcases cases3 n h v with ⟨u, e⟩ | ⟨i, e⟩ | ⟨i, e⟩
      · rw [phi_old _ _ _ _ _ _ _ _ u e, h1 u v e]
      · rw [phi_mark _ _ _ _ _ _ _ _ i e]
        by_cases hi : i ∈ S
        · simp only [hi, if_true]; exact (h3 i hi v e).symm
        · simp only [hi, if_false]
          refine (h2 v ?_).symm
          rintro (k | k | ⟨j, hj, e2⟩)
          · omega
          · omega
          · have : j = i := Fin.ext (by omega)
            exact hi (this ▸ hj)
      · rw [phi_aux _ _ _ _ _ _ _ _ i e]
        exact congrArg g (Fin.ext (by simp; omega))
    · intro t ht
      funext k
      exact phi_aux _ _ _ _ _ _ _ _ k (by simp)
  rw [card_eq, Fintype.card_piFinset]
  simp only [has_iff] at hF ⊢
  split_ifs with hC
  · have fac : ∀ i, (Aset h S w p i).card = if i ∈ F then 2 else 1 := by
      intro i
      rw [cardA _ _ _ _ _ (hp2 i)]
      by_cases hS : i ∈ S
      · have hF' : i ∉ F := fun hi => ((hF i).1 hi).1 hS
        simp only [hS, if_true, hC i hS, iff_self, hF', if_false]
      · by_cases h0 : p i = 0
        · have hF' : i ∈ F := (hF i).2 ⟨hS, h0⟩
          simp only [hS, if_false, h0, if_true, hF']
        · have hF' : i ∉ F := fun hi => h0 ((hF i).1 hi).2
          simp only [hS, if_false, h0, hF']
    rw [Finset.prod_congr rfl (fun i _ => fac i), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const]
  · obtain ⟨i, hS, hi⟩ : ∃ i ∈ S, ¬(w i = 0 ↔ p i = 1) := by
      by_contra hc
      exact hC (fun i hi => by by_contra h'; exact hc ⟨i, hi, h'⟩)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [cardA _ _ _ _ _ (hp2 i)]
    simp only [hS, if_true]
    rw [if_neg hi]

theorem fin3_det : ∀ a a' c : Fin 3, a ≠ c → a' ≠ c → decide (a = c + 1) = decide (a' = c + 1) → a = a' := by
  decide

theorem lower (n h m : Nat) (H : SimpleGraph (Fin m)) (hn : h + 3 ≤ n) (f0 : Fin n → Fin 3)
    (w : Fin h → Fin 3)
    (h3 : ∀ u : Fin m, n+h ≤ u.val → ∃ v : Fin m, h ≤ v.val ∧ v.val < h+3 ∧ H.Adj u v)
    (X : Finset (Fin m → Fin 3))
    (hX : ∀ g, g ∈ X ↔ ((∀ u : Fin n, ∀ v : Fin m, v.val = u.val → g v = f0 u) ∧
      (∀ v, ¬(v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ (∅ : Finset (Fin h)), v.val = n+i.val) → g v = 0) ∧
      (∀ i ∈ (∅ : Finset (Fin h)), ∀ v : Fin m, v.val = n+i.val → g v = w i) ∧
      ∀ u v, (u.val < n ∨ n+h ≤ u.val ∨ ∃ i ∈ (∅ : Finset (Fin h)), u.val = n+i.val) →
        (v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ (∅ : Finset (Fin h)), v.val = n+i.val) →
        H.Adj u v → g u ≠ g v))
    (N : Nat) (hE : X.card = N) : N ≤ 2^(m-n-h) := by
  choose pv hpv using h3
  obtain ⟨col, hcol⟩ : ∃ col : Fin m → Fin 3, ∀ g ∈ X, ∀ v : Fin m, n + h ≤ v.val → g v ≠ col v := by
    refine ⟨fun v => if hv : n + h ≤ v.val then f0 ⟨(pv v hv).val, by have := (hpv v hv).2.1; omega⟩ else 0, ?_⟩
    intro g hg v hv
    rw [hX] at hg
    obtain ⟨h1, -, -, h4⟩ := hg
    simp only [hv, dif_pos]
    rw [← h1 _ (pv v hv) rfl]
    exact h4 _ _ (Or.inr (Or.inl hv)) (Or.inl (by have := (hpv v hv).2.1; omega)) (hpv v hv).2.2
  rw [← hE]
  have hle := Finset.card_le_card_of_injOn
    (fun g (k : Fin (m-n-h)) => decide (g ⟨n+h+k.val, by omega⟩ = col ⟨n+h+k.val, by omega⟩ + 1))
    (t := (Finset.univ : Finset (Fin (m-n-h) → Bool))) (s := X)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using hle
  · intro g hg g' hg' heq
    rw [Finset.mem_coe] at hg hg'
    have hg2 := (hX g).1 hg
    have hg'2 := (hX g').1 hg'
    funext v
    by_cases hv1 : v.val < n
    · rw [hg2.1 ⟨v.val, hv1⟩ v rfl, hg'2.1 ⟨v.val, hv1⟩ v rfl]
    by_cases hv2 : v.val < n + h
    · have nk : ¬(v.val < n ∨ n+h ≤ v.val ∨ ∃ i ∈ (∅ : Finset (Fin h)), v.val = n+i.val) := by
        rintro (k | k | ⟨i, hi, -⟩)
        · omega
        · omega
        · exact Finset.notMem_empty i hi
      rw [hg2.2.1 v nk, hg'2.2.1 v nk]
    · have e := congrFun heq ⟨v.val - n - h, by omega⟩
      have ev : (⟨n+h+(v.val - n - h), by omega⟩ : Fin m) = v := Fin.ext (by simp; omega)
      simp only [ev] at e
      exact fin3_det _ _ _ (hcol g hg v (by omega)) (hcol g' hg' v (by omega)) e

theorem card_all (h : Nat) (Q : Fin h → Prop) {d : DecidablePred Q} (hQ : ∀ i, Q i) :
    (@Finset.filter _ Q d Finset.univ).card = h := by
  have : @Finset.filter _ Q d Finset.univ = Finset.univ := by
    ext i; rw [mem_filter_univ_g]; simp [hQ i]
  rw [this, Finset.card_univ, Fintype.card_fin]

def G0 (h : Nat) : SimpleGraph (Fin (h+3)) :=
  SimpleGraph.fromRel (fun u v => (h ≤ u.val ∧ h ≤ v.val) ∨ (u.val < h ∧ v.val = h+2))

def f0 (h : Nat) (u : Fin (h+3)) : Fin 3 := ⟨u.val - h, by omega⟩

theorem pal0 (h : Nat) : ∀ i j : Fin 3, i ≠ j → ∀ u v : Fin (h+3),
    u.val = h+i.val → v.val = h+j.val → (G0 h).Adj u v := by
  intro i j hij u v hu hv
  simp only [G0, SimpleGraph.fromRel_adj]
  refine ⟨fun e => hij (Fin.ext (by rw [Fin.ext_iff] at e; omega)), Or.inl (Or.inl ⟨by omega, by omega⟩)⟩

theorem port0 (h : Nat) : ∀ u v : Fin (h+3), u.val < h → v.val = h+2 → (G0 h).Adj u v := by
  intro u v hu hv
  simp only [G0, SimpleGraph.fromRel_adj]
  exact ⟨fun e => by rw [Fin.ext_iff] at e; omega, Or.inl (Or.inr ⟨hu, hv⟩)⟩

theorem f0_proper (h : Nat) : ∀ u v, (G0 h).Adj u v → f0 h u ≠ f0 h v := by
  intro u v huv e
  simp only [G0, SimpleGraph.fromRel_adj] at huv
  simp only [f0, Fin.ext_iff] at e
  obtain ⟨hne, r | r⟩ := huv
  · rw [Ne, Fin.ext_iff] at hne
    rcases r with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · rw [Ne, Fin.ext_iff] at hne
    rcases r with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

theorem f0_pal (h : Nat) : ∀ j : Fin 3, ∀ u : Fin (h+3), u.val = h+j.val → f0 h u = j := by
  intro j u hu
  simp only [f0, Fin.ext_iff]
  omega

end PEqualNP.Outside.L_meta_70826

theorem PEqualNP.Outside.L_meta_70826 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ h c : Nat,
  (∀ (n : Nat) (G : SimpleGraph (Fin n)), h+3 ≤ n →
    (∀ i j : Fin 3, i ≠ j → ∀ u v : Fin n,
      u.val = h+i.val → v.val = h+j.val → G.Adj u v) →
    (∀ u v : Fin n, u.val < h → v.val = h+2 → G.Adj u v) →
    ∃ (m : Nat) (H : SimpleGraph (Fin m)), n+h ≤ m ∧ m ≤ n+c ∧
      (∀ i j : Fin n, ∀ u v : Fin m, u.val = i.val → v.val = j.val →
        (G.Adj i j ↔ H.Adj u v)) ∧
      (∀ u : Fin m, n ≤ u.val → u.val < n+h →
        ((Finset.univ : Finset (Fin m)).filter (fun v => H.Adj u v)).card = 2) ∧
      (∀ u : Fin m, n+h ≤ u.val → ∃ v : Fin m,
        h ≤ v.val ∧ v.val < h+3 ∧ H.Adj u v) ∧
      ∀ f : Fin n → Fin 3, (∀ u v, G.Adj u v → f u ≠ f v) →
        (∀ j : Fin 3, ∀ u : Fin n, u.val = h+j.val → f u = j) →
        ∀ (S : Finset (Fin h)) (w : Fin h → Fin 3),
          let has := fun (i : Fin h) (a : Fin 3) => ∀ u : Fin n, u.val = i.val → f u = a
          let kept := fun v : Fin m => v.val < n ∨ n+h ≤ v.val ∨
            ∃ i ∈ S, v.val = n+i.val
          ((Finset.univ : Finset (Fin m → Fin 3)).filter (fun g =>
            (∀ u : Fin n, ∀ v : Fin m, v.val = u.val → g v = f u) ∧
            (∀ v, ¬kept v → g v = 0) ∧
            (∀ i ∈ S, ∀ v : Fin m, v.val = n+i.val → g v = w i) ∧
            ∀ u v, kept u → kept v → H.Adj u v → g u ≠ g v)).card =
          if ∀ i ∈ S, (w i = 0 ↔ has i 1) then
            2^((Finset.univ : Finset (Fin h)).filter (fun i => i ∉ S ∧ has i 0)).card
          else 0) ↔ 2*h ≤ c) := by
  intro h c
  constructor
  · intro hP
    obtain ⟨m, H, hm1, hm2, -, -, h3, hcnt⟩ := hP (h+3) (PEqualNP.Outside.L_meta_70826.G0 h) (le_refl _)
      (PEqualNP.Outside.L_meta_70826.pal0 h) (PEqualNP.Outside.L_meta_70826.port0 h)
    have E := hcnt (PEqualNP.Outside.L_meta_70826.f0 h) (PEqualNP.Outside.L_meta_70826.f0_proper h)
      (PEqualNP.Outside.L_meta_70826.f0_pal h) ∅ (fun _ => 0)
    dsimp only at E
    have L := PEqualNP.Outside.L_meta_70826.lower (h+3) h m H (le_refl _)
      (PEqualNP.Outside.L_meta_70826.f0 h) (fun _ => 0) h3 _
      (fun g => PEqualNP.Outside.L_meta_70826.mem_filter_univ_g) _ E
    split_ifs at L with hC
    · rw [PEqualNP.Outside.L_meta_70826.card_all h _ (fun i => ⟨Finset.notMem_empty i,
        fun u hu => by simp only [PEqualNP.Outside.L_meta_70826.f0, Fin.ext_iff]; have := i.isLt; simp; omega⟩)] at L
      have L2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 L
      omega
    · exact absurd (fun i hi => absurd hi (Finset.notMem_empty i)) hC
  · intro hc n G hn hpal hport
    refine ⟨n+2*h, PEqualNP.Outside.L_meta_70826.HH n h G, by omega, by omega,
      PEqualNP.Outside.L_meta_70826.old_iff n h G hn,
      fun u h1 h2 => PEqualNP.Outside.L_meta_70826.mark_deg n h G hn u h1 h2,
      PEqualNP.Outside.L_meta_70826.aux_pal n h G hn, ?_⟩
    intro f hf hfp S w
    dsimp only
    exact PEqualNP.Outside.L_meta_70826.count n h G hn hport f hf hfp S w _
      (fun g => PEqualNP.Outside.L_meta_70826.mem_filter_univ_g) _
      (fun i => PEqualNP.Outside.L_meta_70826.mem_filter_univ_g)
