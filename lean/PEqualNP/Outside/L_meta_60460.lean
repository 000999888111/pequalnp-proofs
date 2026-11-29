import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60460_aux

open scoped BigOperators

section Score

variable {n : ℕ}

abbrev W (n : ℕ) := Finset (Fin n)

def bitV (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
def negV (i : Fin n) (x : W n) : Bool := !(bitV i x)

def rawV (n : ℕ) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitV (n := n))

def needV (n : ℕ) : Finset (W n → Bool) :=
  Finset.univ.image (negV (n := n))

def keepsV (n : ℕ) (A : Finset (W n)) : Prop :=
  ∀ (S : W n) (p : ℕ),
    let L := (rawV n ∪ S.image (negV (n := n))).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length + C.size ∧ C.size ≤ p ∧
      ∀ f ∈ needV n, ∃ j < L.length + C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p

def validV (n : ℕ) (D : ℕ) (w : W n → ℕ) : Prop :=
  ∀ lost : W n → ℕ, (∑ x : W n, lost x) < D →
    keepsV n (Finset.univ.filter (fun x => lost x < w x))

def ovCoord (w : W n → ℕ) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun u : W n => j ∉ u)).sum (fun u => min (w u) (w (insert j u)))

def gapFun (w : W n → ℕ) (f g : W n → Bool) : ℕ :=
  (Finset.univ.filter (fun u : W n => f u ≠ g u)).sum w

lemma validV_iff_criterion (w : W n → ℕ) (D : ℕ) (hD : 0 < D) :
    validV n D w ↔
      (∀ j : Fin n, D ≤ ovCoord w j) ∧
      (∀ f ∈ needV n, ∀ g ∈ needV n, f ≠ g → D ≤ gapFun w f g) ∧
      (∀ f ∈ needV n, ∀ g ∈ rawV n, D ≤ gapFun w f g) := by
  classical
  let A : Finset (W n) := Finset.univ.filter (fun u => 0 < w u)
  have hpos : ∀ u ∈ A, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
  have hcrit := PEqualNP.GraphSampleDistance.criterion n n ∅ id
    Function.surjective_id (by simp) (by intro V; simp) A w (D - 1) hpos
  dsimp only at hcrit

  have hraw_eq : ({fun _ : W n => false, fun _ : W n => true} ∪
      Finset.univ.image (fun i (u : W n) => decide (i ∈ u)) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => !(decide (e.1 ∈ u ↔ e.2 ∈ u)))) = rawV n := by
    ext f; simp [rawV]; rfl
  have hneg_eq : ∀ (S : W n), S.image (fun i (u : W n) => decide (i ∉ u)) = S.image (negV (n := n)) := by
    intro S; ext f; simp only [Finset.mem_image]
    constructor <;> (rintro ⟨i, hi, rfl⟩; refine ⟨i, hi, ?_⟩; funext u; simp [negV, bitV])
  have htarget_eq : (Finset.univ.image (fun i (x : Fin n → Bool) => !(x i)) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && !(x e.2)) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 && !(x e.2)) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && x e.2)).image
      (fun f (u : W n) => f (fun i => decide (i ∈ u))) = needV n := by
    ext f; simp only [needV, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨fun x => !(x i), ⟨i, rfl⟩, rfl⟩
  have hval_inj : ∀ f₁ f₂ : (Fin n → Bool) → Bool,
      (fun u : W n => f₁ (fun i => decide (i ∈ u))) = (fun u : W n => f₂ (fun i => decide (i ∈ u))) →
      f₁ = f₂ := by
    intro f₁ f₂ h
    funext x
    have hx := congrFun h (Finset.univ.filter (fun i => x i = true))
    have hdec : (fun i : Fin n => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
      funext i; cases hxi : x i <;> simp [hxi]
    rwa [hdec] at hx
  have hval_raw : ({fun _ : Fin n → Bool => false, fun _ : Fin n → Bool => true} ∪
      Finset.univ.image (fun i (x : Fin n → Bool) => x i) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 == x e.2) ∪
      (∅ : Finset (Fin n × Fin n)).image (fun e x => xor (x e.1) (x e.2))).image
      (fun f (u : W n) => f (fun i => decide (i ∈ u))) = rawV n := by
    ext f; simp only [rawV, Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, (rfl | rfl) | ⟨i, rfl⟩, rfl⟩
      · left; left; rfl
      · left; right; rfl
      · right; exact ⟨i, rfl⟩
    · rintro ((rfl | rfl) | ⟨i, rfl⟩)
      · exact ⟨fun _ => false, Or.inl (Or.inl rfl), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inr rfl), rfl⟩
      · exact ⟨fun x => x i, Or.inr ⟨i, rfl⟩, rfl⟩
  have hblock : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n => id i = j) = {j} := by
    intro j; ext i; simp

  have hlhs : validV n D w ↔
      (∀ lost : W n → ℕ, A.sum lost ≤ D - 1 → ∀ (S : W n) (p : ℕ),
        let bank := ({fun _ : W n => false, fun _ : W n => true} ∪
          Finset.univ.image (fun i (u : W n) => decide (i ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
          S.image (fun i (u : W n) => decide (i ∉ u))).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack bank.length C ∧
          C.output < bank.length + C.size ∧ C.size ≤ p ∧
          ∀ f ∈ (Finset.univ.image (fun i (x : Fin n → Bool) => !(x i)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && !(x e.2)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => x e.1 && !(x e.2)) ∪
              (∅ : Finset (Fin n × Fin n)).image (fun e x => !(x e.1) && x e.2)).image
              (fun f (u : W n) => f (fun i => decide (i ∈ u))),
            ∃ j < bank.length + C.size,
              ∀ u ∈ A.filter (fun u => lost u < w u),
                (C.wires (bank.map (fun g => g u))).getD j false = f u) ↔
        (∀ j : Fin n, ∃ i ∈ S, id i = j) ∧ n + 3 * (∅ : Finset (Fin n × Fin n)).card - S.card ≤ p) := by
    have hfilter_eq : ∀ lost : W n → ℕ,
        A.filter (fun u => lost u < w u) = Finset.univ.filter (fun u => lost u < w u) := by
      intro lost; ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h, h⟩⟩
    have hbank_eq : ∀ S : W n,
        ({fun _ : W n => false, fun _ : W n => true} ∪
          Finset.univ.image (fun i (u : W n) => decide (i ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          (∅ : Finset (Fin n × Fin n)).image (fun e (u : W n) => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
          S.image (fun i (u : W n) => decide (i ∉ u))).toList =
        (rawV n ∪ S.image (negV (n := n))).toList := by
      intro S; rw [hraw_eq, hneg_eq]
    have hrhs_eq : ∀ (S : W n) (p : ℕ),
        ((∀ j : Fin n, ∃ i ∈ S, id i = j) ∧ n + 3 * (∅ : Finset (Fin n × Fin n)).card - S.card ≤ p) ↔
        ((∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) := by
      intro S p; simp
    constructor
    · intro hv lost hlost S p
      let lost' : W n → ℕ := fun u => if u ∈ A then lost u else 0
      have hsum : (∑ u : W n, lost' u) < D := by
        have : (∑ u : W n, lost' u) = A.sum lost := by
          simp [lost', Finset.sum_ite_mem, Finset.univ_inter]
        omega
      have hrem : Finset.univ.filter (fun u => lost' u < w u) = A.filter (fun u => lost u < w u) := by
        ext u
        by_cases hw : 0 < w u
        · have hu : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          simp [lost', hu]
        · have hu : u ∉ A := fun h => hw (Finset.mem_filter.mp h).2
          have hz : w u = 0 := by omega
          simp [lost', hu, hz]
      have h := hv lost' hsum S p
      rw [hbank_eq, htarget_eq, hrhs_eq, ← hrem]
      exact h
    · intro hc lost hlost S p
      have hsum : A.sum lost ≤ D - 1 := by
        have hle : A.sum lost ≤ ∑ u : W n, lost u :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega
      have h := hc lost hsum S p
      rw [hbank_eq, htarget_eq, hrhs_eq, hfilter_eq] at h
      exact h
  rw [hlhs, hcrit]

  have hov : ∀ j : Fin n,
      (A.filter (fun u => Disjoint u (Finset.univ.filter (fun i : Fin n => id i = j)) ∧
        u ∪ Finset.univ.filter (fun i : Fin n => id i = j) ∈ A)).sum
        (fun u => min (w u) (w (u ∪ Finset.univ.filter (fun i : Fin n => id i = j)))) =
      ovCoord w j := by
    intro j
    simp_rw [hblock]
    unfold ovCoord
    have hunion : ∀ u : W n, u ∪ {j} = insert j u := by
      intro u; ext x; simp [or_comm]
    simp_rw [hunion]
    rw [← Finset.sum_subset (s₁ := A.filter (fun u => Disjoint u {j} ∧ insert j u ∈ A))
        (s₂ := Finset.univ.filter (fun u => j ∉ u))]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hu ⊢
      exact hu.2.1
    · intro u hu hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right, A] at hu hnot
      by_cases h1 : 0 < w u
      · have h2 : ¬ (0 < w (insert j u)) := fun h2 => hnot ⟨h1, hu, h2⟩
        have hw0 : w (insert j u) = 0 := by omega
        simp [hw0]
      · have hw0 : w u = 0 := by omega
        simp [hw0]
  have hgap : ∀ f g : (Fin n → Bool) → Bool,
      (A.filter (fun u => f (fun i => decide (i ∈ u)) ≠ g (fun i => decide (i ∈ u)))).sum w =
      gapFun w (fun u => f (fun i => decide (i ∈ u))) (fun u => g (fun i => decide (i ∈ u))) := by
    intro f g
    unfold gapFun
    rw [← Finset.sum_subset (s₁ := A.filter (fun u => f (fun i => decide (i ∈ u)) ≠ g (fun i => decide (i ∈ u)))) (s₂ := Finset.univ.filter (fun u => f (fun i => decide (i ∈ u)) ≠ g (fun i => decide (i ∈ u))))]
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.2
    · intro u hu hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hu hnot
      have : ¬ (0 < w u) := fun h => hnot ⟨h, hu⟩
      omega
  refine and_congr (forall_congr' fun j => by rw [hov]; omega)
    (and_congr ?_ ?_)
  · constructor
    · intro h f hf g hg hne
      rw [← htarget_eq] at hf hg
      obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hg
      have hne0 : f0 ≠ g0 := fun heq => hne (by rw [heq])
      have := h f0 hf0 g0 hg0 hne0
      rw [hgap] at this; omega
    · intro h f0 hf0 g0 hg0 hne0
      have hf : (fun u : W n => f0 (fun i => decide (i ∈ u))) ∈ needV n := by
        rw [← htarget_eq]; exact Finset.mem_image_of_mem _ hf0
      have hg : (fun u : W n => g0 (fun i => decide (i ∈ u))) ∈ needV n := by
        rw [← htarget_eq]; exact Finset.mem_image_of_mem _ hg0
      have hne : (fun u : W n => f0 (fun i => decide (i ∈ u))) ≠ (fun u : W n => g0 (fun i => decide (i ∈ u))) :=
        fun heq => hne0 (hval_inj f0 g0 heq)
      have := h _ hf _ hg hne
      rw [hgap]; omega
  · constructor
    · intro h f hf g hg
      rw [← htarget_eq] at hf
      rw [← hval_raw] at hg
      obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hg
      have := h f0 hf0 g0 hg0
      rw [hgap] at this; omega
    · intro h f0 hf0 g0 hg0
      have hf : (fun u : W n => f0 (fun i => decide (i ∈ u))) ∈ needV n := by
        rw [← htarget_eq]; exact Finset.mem_image_of_mem _ hf0
      have hg : (fun u : W n => g0 (fun i => decide (i ∈ u))) ∈ rawV n := by
        rw [← hval_raw]; exact Finset.mem_image_of_mem _ hg0
      have := h _ hf _ hg
      rw [hgap]; omega

lemma min_pair_le {L x1 x2 : ℕ} (h1 : x1 ≤ L) (h2 : x2 ≤ L) :
    min x1 (L - x1) + min x2 (L - x2) ≤ min x1 x2 + min (L - x1) (L - x2) := by
  omega

lemma ovCoord_b_le_ovCoord {b : Fin n} {w : W n → ℕ} {L : ℕ}
    (hconst : ∀ u : W n, b ∉ u → w u + w (insert b u) = L) (j : Fin n) :
    ovCoord w b ≤ ovCoord w j := by
  classical
  by_cases hjb : j = b
  · subst hjb; exact le_rfl
  ·
    unfold ovCoord
    let S0 : Finset (W n) := Finset.univ.filter (fun u => b ∉ u ∧ j ∉ u)
    have hL : (Finset.univ.filter (fun u : W n => b ∉ u)).sum (fun u => min (w u) (w (insert b u))) =
        S0.sum (fun u => min (w u) (w (insert b u)) + min (w (insert j u)) (w (insert b (insert j u)))) := by
      rw [Finset.sum_add_distrib]
      have hsplit : Finset.univ.filter (fun u : W n => b ∉ u) =
          S0 ∪ S0.image (insert j) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, S0]
        constructor
        · intro hb
          by_cases hj : j ∈ u
          · right; refine ⟨u.erase j, ⟨?_, Finset.notMem_erase j u⟩, Finset.insert_erase hj⟩
            exact fun h => hb (Finset.mem_of_mem_erase h)
          · left; exact ⟨hb, hj⟩
        · rintro (⟨hb, _⟩ | ⟨v, ⟨hb, _⟩, rfl⟩)
          · exact hb
          · simp [hb, Ne.symm hjb]
      have hdisj : Disjoint S0 (S0.image (insert j)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at hu1
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
        exact hu1.2 (Finset.mem_insert_self j v)
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · intro u1 hu1 u2 hu2 heq
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        have h := congrArg (fun s => s.erase j) heq
        rwa [Finset.erase_insert h1.2, Finset.erase_insert h2.2] at h
    have hR : (Finset.univ.filter (fun u : W n => j ∉ u)).sum (fun u => min (w u) (w (insert j u))) =
        S0.sum (fun u => min (w u) (w (insert j u)) + min (w (insert b u)) (w (insert j (insert b u)))) := by
      rw [Finset.sum_add_distrib]
      have hsplit : Finset.univ.filter (fun u : W n => j ∉ u) =
          S0 ∪ S0.image (insert b) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, S0]
        constructor
        · intro hj
          by_cases hb : b ∈ u
          · right; refine ⟨u.erase b, ⟨Finset.notMem_erase b u, ?_⟩, Finset.insert_erase hb⟩
            exact fun h => hj (Finset.mem_of_mem_erase h)
          · left; exact ⟨hb, hj⟩
        · rintro (⟨_, hj⟩ | ⟨v, ⟨_, hj⟩, rfl⟩)
          · exact hj
          · simp [hj, hjb]
      have hdisj : Disjoint S0 (S0.image (insert b)) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at hu1
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
        exact hu1.1 (Finset.mem_insert_self b v)
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image]
      · intro u1 hu1 u2 hu2 heq
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        have h := congrArg (fun s => s.erase b) heq
        rwa [Finset.erase_insert h1.1, Finset.erase_insert h2.1] at h
    rw [hL, hR]
    apply Finset.sum_le_sum
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S0] at hu
    have h1 := hconst u hu.1
    have h2 := hconst (insert j u) (by simp [hu.1, Ne.symm hjb])
    have hcomm : insert j (insert b u) = insert b (insert j u) := Finset.insert_comm j b u
    rw [hcomm]
    have hw1 : w (insert b u) = L - w u := by omega
    have hw2 : w (insert b (insert j u)) = L - w (insert j u) := by omega
    rw [hw1, hw2]
    exact min_pair_le (by omega) (by omega)

lemma ovCoord_le_gapFun_neg {w : W n → ℕ} (i : Fin n) {g : W n → Bool}
    (hg : g ∈ rawV n ∨ (g ∈ needV n ∧ negV i ≠ g)) :
    ovCoord w i ≤ gapFun w (negV i) g := by
  classical

  unfold ovCoord gapFun
  have hpart : (Finset.univ.filter (fun u : W n => negV i u ≠ g u)).sum w =
      (Finset.univ.filter (fun u : W n => i ∉ u)).sum (fun u =>
        (if negV i u ≠ g u then w u else 0) +
        (if negV i (insert i u) ≠ g (insert i u) then w (insert i u) else 0)) := by
    rw [Finset.sum_add_distrib]
    have h1 : (Finset.univ.filter (fun u : W n => negV i u ≠ g u)).sum w =
        Finset.univ.sum (fun u : W n => if negV i u ≠ g u then w u else 0) := by
      rw [Finset.sum_filter]
    rw [h1]
    have hsplit : (Finset.univ : Finset (W n)) =
        (Finset.univ.filter (fun u => i ∉ u)) ∪ (Finset.univ.filter (fun u => i ∉ u)).image (insert i) := by
      ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_image, true_and, true_iff]
      by_cases hi : i ∈ u
      · right; exact ⟨u.erase i, Finset.notMem_erase i u, Finset.insert_erase hi⟩
      · left; exact hi
    have hdisj : Disjoint (Finset.univ.filter (fun u : W n => i ∉ u))
        ((Finset.univ.filter (fun u : W n => i ∉ u)).image (insert i)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu2
      exact hu1 (Finset.mem_insert_self i v)
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_image (s := Finset.univ.filter (fun u : W n => i ∉ u)) (by
      intro u1 hu1 u2 hu2 heq
      have hi1 := (Finset.mem_filter.mp (show u1 ∈ Finset.univ.filter (fun u : W n => i ∉ u) from hu1)).2
      have hi2 := (Finset.mem_filter.mp (show u2 ∈ Finset.univ.filter (fun u : W n => i ∉ u) from hu2)).2
      have h := congrArg (fun s => s.erase i) heq
      rwa [Finset.erase_insert hi1, Finset.erase_insert hi2] at h)]
  rw [hpart]
  apply Finset.sum_le_sum
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hneg1 : negV i u = true := by simp [negV, bitV, hu]
  have hneg2 : negV i (insert i u) = false := by simp [negV, bitV]
  rcases hg with hg_raw | ⟨hg_need, hne⟩
  · simp only [rawV, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg_raw
    rcases hg_raw with (rfl | rfl) | ⟨j, rfl⟩
    · simp [hneg1, hneg2]
    · simp [hneg1, hneg2]
    · by_cases hji : j = i
      · subst hji; simp [hneg1, hneg2, bitV, hu]
      · have hgj : bitV j (insert i u) = bitV j u := by simp [bitV, hji]
        rw [hneg1, hneg2, hgj]
        cases bitV j u <;> simp
  · simp only [needV, Finset.mem_image, Finset.mem_univ, true_and] at hg_need
    obtain ⟨j, rfl⟩ := hg_need
    have hji : j ≠ i := fun h => hne (by rw [h])
    have hgj : negV j (insert i u) = negV j u := by simp [negV, bitV, hji]
    rw [hneg1, hneg2, hgj]
    cases negV j u <;> simp

lemma validV_iff_le_ovCoord_b {b : Fin n} {w : W n → ℕ} {L : ℕ}
    (hconst : ∀ u : W n, b ∉ u → w u + w (insert b u) = L) (D : ℕ) (hD : 0 < D) :
    validV n D w ↔ D ≤ ovCoord w b := by
  rw [validV_iff_criterion w D hD]
  constructor
  · intro h; exact h.1 b
  · intro h
    refine ⟨fun j => h.trans (ovCoord_b_le_ovCoord hconst j), ?_, ?_⟩
    · intro f hf g hg hne
      simp only [needV, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      exact (h.trans (ovCoord_b_le_ovCoord hconst i)).trans (ovCoord_le_gapFun_neg i (Or.inr ⟨hg, hne⟩))
    · intro f hf g hg
      simp only [needV, Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨i, rfl⟩ := hf
      exact (h.trans (ovCoord_b_le_ovCoord hconst i)).trans (ovCoord_le_gapFun_neg i (Or.inl hg))

open Classical in
lemma score_eq_ovCoord_b {b : Fin n} {w : W n → ℕ} {L M : ℕ}
    (hconst : ∀ u : W n, b ∉ u → w u + w (insert b u) = L)
    (hle : ovCoord w b ≤ M) :
    ((Finset.Icc 1 M).filter (fun d => validV n d w)).card = ovCoord w b := by
  classical
  have hfilt : (Finset.Icc 1 M).filter (fun d => validV n d w) = Finset.Icc 1 (ovCoord w b) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd1, _⟩, hv⟩
      exact ⟨hd1, (validV_iff_le_ovCoord_b hconst d (by omega)).mp hv⟩
    · rintro ⟨hd1, hd2⟩
      exact ⟨⟨hd1, hd2.trans hle⟩, (validV_iff_le_ovCoord_b hconst d (by omega)).mpr hd2⟩
  rw [hfilt, Nat.card_Icc]
  omega

end Score

section BankScore

variable {n : ℕ} (b : Fin n) (row : Fin (2 ^ (n - 1)) ≃ {x : W n // b ∉ x})
variable {k : ℕ}

def loV (j : Fin (2 ^ (n - 1))) : W n := (row j).val
def hiV (j : Fin (2 ^ (n - 1))) : W n := insert b (loV b row j)

def blockV (c : Finset (Fin (2 ^ (n - 1)))) : Finset (W n) :=
  c.image (loV b row) ∪ (Finset.univ \ c).image (hiV b row)

lemma loV_inj : Function.Injective (loV b row) := by
  intro j1 j2 h; exact row.injective (Subtype.ext h)

lemma hiV_inj : Function.Injective (hiV b row) := by
  intro j1 j2 h
  have h1 := congrArg (fun s => s.erase b) h
  simp only [hiV, loV] at h1
  rw [Finset.erase_insert (row j1).property, Finset.erase_insert (row j2).property] at h1
  exact row.injective (Subtype.ext h1)

lemma mem_blockV_lo (c : Finset (Fin (2 ^ (n - 1)))) (j : Fin (2 ^ (n - 1))) :
    loV b row j ∈ blockV b row c ↔ j ∈ c := by
  simp only [blockV, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j', hj', heq⟩ | ⟨j', _, heq⟩)
    · rwa [loV_inj b row heq] at hj'
    · exfalso
      have hb : b ∈ hiV b row j' := Finset.mem_insert_self b _
      rw [heq] at hb
      exact (row j).property hb
  · intro hj; left; exact ⟨j, hj, rfl⟩

lemma mem_blockV_hi (c : Finset (Fin (2 ^ (n - 1)))) (j : Fin (2 ^ (n - 1))) :
    hiV b row j ∈ blockV b row c ↔ j ∉ c := by
  simp only [blockV, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j', _, heq⟩ | ⟨j', hj', heq⟩)
    · exfalso
      have hb : b ∈ hiV b row j := Finset.mem_insert_self b _
      rw [← heq] at hb
      exact (row j').property hb
    · rwa [hiV_inj b row heq] at hj'
  · intro hj; right; exact ⟨j, hj, rfl⟩

def bankV {K : ℕ} (A : Finset (Fin (2 ^ (n - 1)))) (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) : Prop :=
  (∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅

def wFun {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K)) (x : W n) : ℕ :=
  (Finset.univ.filter (fun i : Fin K =>
    i ∉ H ∧ x ∈ blockV b row (Finset.univ.filter (fun j => i ∈ F j)))).card

lemma wFun_lo {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K))
    (j : Fin (2 ^ (n - 1))) :
    wFun b row F H (loV b row j) = (F j \ H).card := by
  unfold wFun
  congr 1; ext i
  simp [mem_blockV_lo, and_comm]

lemma wFun_hi {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K))
    (j : Fin (2 ^ (n - 1))) :
    wFun b row F H (hiV b row j) = ((Finset.univ \ H) \ F j).card := by
  unfold wFun
  congr 1; ext i
  simp [mem_blockV_hi]

lemma wFun_pair_sum {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K))
    (u : W n) (hu : b ∉ u) :
    wFun b row F H u + wFun b row F H (insert b u) = K - H.card := by
  let j := row.symm ⟨u, hu⟩
  have hlo : u = loV b row j := by simp [loV, j]
  have hhi : insert b u = hiV b row j := by simp [hiV, hlo]
  rw [hhi, hlo, wFun_lo, wFun_hi]
  have hdisj : Disjoint (F j \ H) ((Finset.univ \ H) \ F j) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp at h1 h2; exact h2.2 h1.1
  have hunion : (F j \ H) ∪ ((Finset.univ \ H) \ F j) = Finset.univ \ H := by
    ext i; by_cases hi : i ∈ F j <;> by_cases hh : i ∈ H <;> simp [hi, hh]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_sdiff_of_subset (Finset.subset_univ H),
    Finset.card_univ, Fintype.card_fin]

lemma ovCoord_wFun {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K)) :
    ovCoord (wFun b row F H) b =
      ∑ j : Fin (2 ^ (n - 1)), min ((F j \ H).card) (((Finset.univ \ H) \ F j).card) := by
  unfold ovCoord
  let e : Fin (2 ^ (n - 1)) ≃ {u : W n // b ∉ u} := row
  rw [← Finset.sum_coe_sort (Finset.univ.filter (fun u : W n => b ∉ u))]
  let e2 : Fin (2 ^ (n - 1)) ≃ {u : W n // u ∈ Finset.univ.filter (fun u : W n => b ∉ u)} :=
    e.trans ⟨fun ⟨u, hu⟩ => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩,
             fun ⟨u, hu⟩ => ⟨u, (Finset.mem_filter.mp hu).2⟩,
             fun _ => rfl, fun _ => rfl⟩
  rw [← Equiv.sum_comp e2]
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (e2 j).val = loV b row j := rfl
  have h2 : insert b (e2 j).val = hiV b row j := rfl
  rw [h2, h1, wFun_lo, wFun_hi]

lemma ovCoord_wFun_le {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K)) :
    ovCoord (wFun b row F H) b ≤ K * 2 ^ (n - 1) := by
  rw [ovCoord_wFun]
  calc ∑ j : Fin (2 ^ (n - 1)), min ((F j \ H).card) (((Finset.univ \ H) \ F j).card)
      ≤ ∑ _j : Fin (2 ^ (n - 1)), K := by
        apply Finset.sum_le_sum; intro j _
        exact (min_le_left _ _).trans ((Finset.card_le_univ _).trans (by simp))
    _ = K * 2 ^ (n - 1) := by simp [mul_comm]

open Classical in
noncomputable def scoreV {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K)) : ℕ :=
  ((Finset.Icc 1 (K * 2 ^ (n - 1))).filter (fun d => validV n d (wFun b row F H))).card

lemma scoreV_eq_sum {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K)) :
    scoreV b row F H =
      ∑ j : Fin (2 ^ (n - 1)), min ((F j \ H).card) (((Finset.univ \ H) \ F j).card) := by
  unfold scoreV
  rw [score_eq_ovCoord_b (wFun_pair_sum b row F H) (ovCoord_wFun_le b row F H), ovCoord_wFun]

def degF {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (u : Fin K) : ℕ :=
  (Finset.univ.filter (fun j => u ∈ F j)).card

def codegF {K : ℕ} (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (u v : Fin K) : ℕ :=
  (Finset.univ.filter (fun j => u ∈ F j ∧ v ∈ F j)).card

lemma scoreV_empty {A : Finset (Fin (2 ^ (n - 1)))}
    {F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))}
    (hF : bankV (k := k) A F) :
    scoreV b row F ∅ = k * A.card := by
  rw [scoreV_eq_sum]
  have hterm : ∀ j : Fin (2 ^ (n - 1)),
      min ((F j \ ∅).card) (((Finset.univ \ ∅) \ F j).card) = if j ∈ A then k else 0 := by
    intro j
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      have hcard : (F j).card = k := hF.1 j hj
      have hcomp : (Finset.univ \ F j).card = k + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]; omega
      simp [hcard, hcomp]
    · rw [if_neg hj, hF.2 j hj]; simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma scoreV_singleton {A : Finset (Fin (2 ^ (n - 1)))}
    {F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))}
    (hF : bankV (k := k) A F) (hk : 1 ≤ k) (u : Fin (2 * k + 1)) :
    scoreV b row F {u} + degF F u = k * A.card := by
  rw [scoreV_eq_sum]
  have hdeg : degF F u = ∑ j : Fin (2 ^ (n - 1)), if u ∈ F j then 1 else 0 := by
    simp [degF, Finset.sum_boole]
  rw [hdeg, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin (2 ^ (n - 1)),
      min ((F j \ {u}).card) (((Finset.univ \ {u}) \ F j).card) + (if u ∈ F j then 1 else 0) =
      if j ∈ A then k else 0 := by
    intro j
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      have hcard : (F j).card = k := hF.1 j hj
      by_cases hu : u ∈ F j
      · have h1 : (F j \ {u}).card = k - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu), Finset.card_singleton, hcard]
        have h2 : ((Finset.univ \ {u}) \ F j).card = k + 1 := by
          have heq : (Finset.univ \ {u}) \ F j = Finset.univ \ F j := by
            ext x; by_cases hx : x = u <;> simp [hx, hu]
          rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]; omega
        rw [h1, h2, if_pos hu]; omega
      · have h1 : (F j \ {u}).card = k := by
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hu, hcard]
        have h2 : ((Finset.univ \ {u}) \ F j).card = k := by
          have heq : (Finset.univ \ {u}) \ F j = Finset.univ \ insert u (F j) := by
            ext x; simp [and_comm, not_or]
          rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem hu, hcard]; omega
        rw [h1, h2, if_neg hu]; omega
    · rw [if_neg hj, hF.2 j hj]; simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma scoreV_pair {A : Finset (Fin (2 ^ (n - 1)))}
    {F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))}
    (hF : bankV (k := k) A F) (hk : 2 ≤ k) {u v : Fin (2 * k + 1)} (huv : u ≠ v) :
    scoreV b row F {u, v} + codegF F u v = (k - 1) * A.card := by
  rw [scoreV_eq_sum]
  have hco : codegF F u v = ∑ j : Fin (2 ^ (n - 1)), if u ∈ F j ∧ v ∈ F j then 1 else 0 := by
    simp [codegF, Finset.sum_boole]
  rw [hco, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin (2 ^ (n - 1)),
      min ((F j \ {u, v}).card) (((Finset.univ \ {u, v}) \ F j).card) +
        (if u ∈ F j ∧ v ∈ F j then 1 else 0) =
      if j ∈ A then k - 1 else 0 := by
    intro j
    by_cases hj : j ∈ A
    · rw [if_pos hj]
      have hcard : (F j).card = k := hF.1 j hj
      have hHcard : ({u, v} : Finset (Fin (2 * k + 1))).card = 2 := Finset.card_pair huv
      have hsum : (F j \ {u, v}).card + ((Finset.univ \ {u, v}) \ F j).card = 2 * k - 1 := by
        have hdisj : Disjoint (F j \ {u, v}) ((Finset.univ \ {u, v}) \ F j) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; exact h2.2 h1.1
        have hunion : (F j \ {u, v}) ∪ ((Finset.univ \ {u, v}) \ F j) = Finset.univ \ {u, v} := by
          ext x; by_cases hx : x ∈ F j <;> by_cases hh : x ∈ ({u, v} : Finset _) <;> simp [hx, hh]
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hHcard]; omega
      by_cases hu : u ∈ F j <;> by_cases hv : v ∈ F j
      · have hsub : ({u, v} : Finset _) ⊆ F j := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have h1 : (F j \ {u, v}).card = k - 2 := by rw [Finset.card_sdiff_of_subset hsub, hcard, hHcard]
        rw [if_pos ⟨hu, hv⟩]; omega
      · have h1 : (F j \ {u, v}).card = k - 1 := by
          have heq : F j \ {u, v} = (F j).erase u := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
            exact ⟨fun ⟨hx, hxu, _⟩ => ⟨hxu, hx⟩, fun ⟨hxu, hx⟩ => ⟨hx, hxu, fun hxv => hv (hxv ▸ hx)⟩⟩
          rw [heq, Finset.card_erase_of_mem hu, hcard]
        rw [if_neg (by tauto)]; omega
      · have h1 : (F j \ {u, v}).card = k - 1 := by
          have heq : F j \ {u, v} = (F j).erase v := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
            exact ⟨fun ⟨hx, _, hxv⟩ => ⟨hxv, hx⟩, fun ⟨hxv, hx⟩ => ⟨hx, fun hxu => hu (hxu ▸ hx), hxv⟩⟩
          rw [heq, Finset.card_erase_of_mem hv, hcard]
        rw [if_neg (by tauto)]; omega
      · have h1 : (F j \ {u, v}).card = k := by
          have heq : F j \ {u, v} = F j := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨And.left, fun hx => ⟨hx, fun hxu => hu (hxu ▸ hx), fun hxv => hv (hxv ▸ hx)⟩⟩
          rw [heq, hcard]
        rw [if_neg (by tauto)]; omega
    · rw [if_neg hj, hF.2 j hj]; simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_codegF {A : Finset (Fin (2 ^ (n - 1)))}
    {F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))}
    (hF : bankV (k := k) A F) (u : Fin (2 * k + 1)) :
    (Finset.univ.filter (fun v => v ≠ u)).sum (fun v => codegF F u v) = (k - 1) * degF F u := by
  simp only [codegF, degF, Finset.card_eq_sum_ones]
  have hrew : ∀ v, (Finset.univ.filter (fun j => u ∈ F j ∧ v ∈ F j)).sum (fun _ => 1) =
      (Finset.univ.filter (fun j => u ∈ F j)).sum (fun j => if v ∈ F j then 1 else 0) := by
    intro v; rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _; by_cases h1 : u ∈ F j <;> by_cases h2 : v ∈ F j <;> simp [h1, h2]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hjA : j ∈ A := by
    by_contra hnot
    rw [hF.2 j hnot] at hj; exact Finset.notMem_empty _ hj
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have heq : (Finset.univ.filter (fun v => v ≠ u)).filter (fun v => v ∈ F j) = (F j).erase u := by
    ext v; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem hj, hF.1 j hjA, mul_one]

end BankScore

end PEqualNP.Outside.L_meta_60460_aux

namespace PEqualNP.Outside.L_meta_60460_aux

open scoped BigOperators

theorem list_sum_map_fin {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ r : Fin l.length, f l[r] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_get <;> simp

section Switch

variable {n k : ℕ}

def cyc4 {K : ℕ} (a b c d : Fin K) (H : Finset (Fin K)) : ℤ :=
  (if H = {a, b} then 1 else 0) - (if H = {b, c} then 1 else 0) +
  (if H = {c, d} then 1 else 0) - (if H = {d, a} then 1 else 0)

def Distinct4 {K : ℕ} (a b c d : Fin K) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

lemma pair_eq_iff {α : Type*} [DecidableEq α] {x y u v : α} :
    ({x, y} : Finset α) = {u, v} ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  constructor
  · intro h
    have hx : x ∈ ({u, v} : Finset α) := h ▸ Finset.mem_insert_self x {y}
    have hy : y ∈ ({u, v} : Finset α) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hu : u ∈ ({x, y} : Finset α) := h.symm ▸ Finset.mem_insert_self u {v}
    have hv : v ∈ ({x, y} : Finset α) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hu hv
    rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rcases hu with h3 | h3 <;> rcases hv with h4 | h4 <;> grind
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm x y

set_option maxHeartbeats 2000000 in
lemma realize_cyc4_list (hk : 2 ≤ k)
    (cs : List (Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1) × Fin (2 * k + 1)))
    (hdist : ∀ q ∈ cs, Distinct4 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hlen : 2 * cs.length ≤ 2 ^ (n - 1)) :
    ∃ (A : Finset (Fin (2 ^ (n - 1))))
      (F G : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))),
      bankV (k := k) A F ∧ bankV (k := k) A G ∧
      (∀ u : Fin (2 * k + 1), degF F u = degF G u) ∧
      (∀ u v : Fin (2 * k + 1), u ≠ v →
        (codegF F u v : ℤ) - (codegF G u v : ℤ) =
          (cs.map (fun q => cyc4 q.1 q.2.1 q.2.2.1 q.2.2.2 {u, v})).sum) := by
  classical
  have hexS : ∀ r : Fin cs.length, ∃ S : Finset (Fin (2 * k + 1)),
      S.card = k - 2 ∧
      let q := cs[r.val]
      q.1 ∉ S ∧ q.2.1 ∉ S ∧ q.2.2.1 ∉ S ∧ q.2.2.2 ∉ S := by
    intro r
    let q := cs[r.val]
    let Q : Finset (Fin (2 * k + 1)) := {q.1, q.2.1, q.2.2.1, q.2.2.2}
    have hcard_compl : k - 2 ≤ (Finset.univ \ Q).card := by
      have hQ : Q.card ≤ 4 := by
        calc Q.card ≤ ({q.2.1, q.2.2.1, q.2.2.2} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({q.2.2.1, q.2.2.2} : Finset _).card + 2 := by have := Finset.card_insert_le q.2.1 {q.2.2.1, q.2.2.2}; omega
          _ ≤ ({q.2.2.2} : Finset _).card + 3 := by have := Finset.card_insert_le q.2.2.1 {q.2.2.2}; omega
          _ = 4 := by simp
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard_compl
    refine ⟨S, hScard, ?_, ?_, ?_, ?_⟩
    · intro h; have := Finset.mem_sdiff.mp (hSsub h); exact this.2 (by simp [Q, q])
    · intro h; have := Finset.mem_sdiff.mp (hSsub h); exact this.2 (by simp [Q, q])
    · intro h; have := Finset.mem_sdiff.mp (hSsub h); exact this.2 (by simp [Q, q])
    · intro h; have := Finset.mem_sdiff.mp (hSsub h); exact this.2 (by simp [Q, q])
  choose S hScard hSdisj using hexS
  let A : Finset (Fin (2 ^ (n - 1))) := Finset.univ.filter (fun j => j.val < 2 * cs.length)
  let F : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)) := fun j =>
    if hj : j.val < 2 * cs.length then
      let r : Fin cs.length := ⟨j.val / 2, by omega⟩
      let q := cs[r.val]
      if j.val % 2 = 0 then {q.1, q.2.1} ∪ S r else {q.2.2.1, q.2.2.2} ∪ S r
    else ∅
  let G : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1)) := fun j =>
    if hj : j.val < 2 * cs.length then
      let r : Fin cs.length := ⟨j.val / 2, by omega⟩
      let q := cs[r.val]
      if j.val % 2 = 0 then {q.2.1, q.2.2.1} ∪ S r else {q.2.2.2, q.1} ∪ S r
    else ∅
  have hcard_union : ∀ (x y : Fin (2 * k + 1)) (T : Finset (Fin (2 * k + 1))),
      x ≠ y → x ∉ T → y ∉ T → T.card = k - 2 → ({x, y} ∪ T).card = k := by
    intro x y T hxy hx hy hT
    have hdisj : Disjoint ({x, y} : Finset _) T := by
      rw [Finset.disjoint_left]; intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy, hT]; omega
  refine ⟨A, F, G, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro j hj
      have hj' : j.val < 2 * cs.length := (Finset.mem_filter.mp hj).2
      simp only [F, dif_pos hj']
      let r : Fin cs.length := ⟨j.val / 2, by omega⟩
      have hd := hdist cs[r.val] (List.getElem_mem r.isLt)
      have hs := hSdisj r
      split_ifs
      · exact hcard_union _ _ _ hd.1 hs.1 hs.2.1 (hScard r)
      · exact hcard_union _ _ _ hd.2.2.2.2.2 hs.2.2.1 hs.2.2.2 (hScard r)
    · intro j hj
      have hj' : ¬ j.val < 2 * cs.length := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [F, hj']
  · constructor
    · intro j hj
      have hj' : j.val < 2 * cs.length := (Finset.mem_filter.mp hj).2
      simp only [G, dif_pos hj']
      let r : Fin cs.length := ⟨j.val / 2, by omega⟩
      have hd := hdist cs[r.val] (List.getElem_mem r.isLt)
      have hs := hSdisj r
      split_ifs
      · exact hcard_union _ _ _ hd.2.2.2.1 hs.2.1 hs.2.2.1 (hScard r)
      · exact hcard_union _ _ _ hd.2.2.1.symm hs.2.2.2 hs.1 (hScard r)
    · intro j hj
      have hj' : ¬ j.val < 2 * cs.length := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [G, hj']
  · intro u
    have hsum_pair : ∀ (fn : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))),
        (∀ j, ¬ j.val < 2 * cs.length → fn j = ∅) →
        degF fn u = ∑ r : Fin cs.length,
          ((if u ∈ fn ⟨2 * r.val, by omega⟩ then 1 else 0) +
           (if u ∈ fn ⟨2 * r.val + 1, by omega⟩ then 1 else 0)) := by
      intro fn hfn0
      simp only [degF, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← Finset.sum_subset (Finset.subset_univ A) (by
        intro j _ hj
        have hj' : ¬ j.val < 2 * cs.length := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hfn0 j hj'])]
      let e : Fin cs.length × Fin 2 ≃ {j : Fin (2 ^ (n - 1)) // j ∈ A} :=
        { toFun := fun ⟨r, t⟩ => ⟨⟨2 * r.val + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 2 * r.val + t.val < 2 * cs.length; have := t.isLt; have := r.isLt; omega⟩⟩
          invFun := fun ⟨j, hj⟩ =>
            have hj' : j.val < 2 * cs.length := (Finset.mem_filter.mp hj).2
            (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨r, t⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
          right_inv := fun ⟨j, hj⟩ => by apply Subtype.ext; apply Fin.ext; dsimp only; omega }
      rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _
      rw [Fin.sum_univ_two]; rfl
    rw [hsum_pair F (fun j hj => by simp [F, hj]), hsum_pair G (fun j hj => by simp [G, hj])]
    apply Finset.sum_congr rfl; intro r _
    have h0 : 2 * r.val < 2 * cs.length := by omega
    have h1 : 2 * r.val + 1 < 2 * cs.length := by omega
    have hd := hdist cs[r.val] (List.getElem_mem r.isLt)
    have hs := hSdisj r
    have hr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin cs.length) = r := by apply Fin.ext; dsimp only; omega
    have hr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin cs.length) = r := by apply Fin.ext; dsimp only; omega
    simp only [F, G, dif_pos h0, dif_pos h1, show (2 * r.val) % 2 = 0 by omega, ite_true,
      show (2 * r.val + 1) % 2 ≠ 0 by omega, ite_false, hr0, hr1,
      show (2 * r.val + 1) / 2 = r.val by omega,
      show (2 * r.val) / 2 = r.val by omega,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hd with ⟨h12, h13, h14, h23, h24, h34⟩
    by_cases huS : u ∈ S r
    · simp [huS]
    · by_cases h1u : u = cs[r.val].1 <;> by_cases h2u : u = cs[r.val].2.1 <;>
      by_cases h3u : u = cs[r.val].2.2.1 <;> by_cases h4u : u = cs[r.val].2.2.2 <;>
      simp_all
  · intro u v huv
    have hsum_pair : ∀ (fn : Fin (2 ^ (n - 1)) → Finset (Fin (2 * k + 1))),
        (∀ j, ¬ j.val < 2 * cs.length → fn j = ∅) →
        (codegF fn u v : ℤ) = ∑ r : Fin cs.length,
          ((if u ∈ fn ⟨2 * r.val, by omega⟩ ∧ v ∈ fn ⟨2 * r.val, by omega⟩ then (1 : ℤ) else 0) +
           (if u ∈ fn ⟨2 * r.val + 1, by omega⟩ ∧ v ∈ fn ⟨2 * r.val + 1, by omega⟩ then (1 : ℤ) else 0)) := by
      intro fn hfn0
      simp only [codegF, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      rw [← Finset.sum_subset (Finset.subset_univ A) (by
        intro j _ hj
        have hj' : ¬ j.val < 2 * cs.length := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hfn0 j hj'])]
      let e : Fin cs.length × Fin 2 ≃ {j : Fin (2 ^ (n - 1)) // j ∈ A} :=
        { toFun := fun ⟨r, t⟩ => ⟨⟨2 * r.val + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 2 * r.val + t.val < 2 * cs.length; have := t.isLt; have := r.isLt; omega⟩⟩
          invFun := fun ⟨j, hj⟩ =>
            have hj' : j.val < 2 * cs.length := (Finset.mem_filter.mp hj).2
            (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩)
          left_inv := fun ⟨r, t⟩ => by apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
          right_inv := fun ⟨j, hj⟩ => by apply Subtype.ext; apply Fin.ext; dsimp only; omega }
      rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp e, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _
      rw [Fin.sum_univ_two]; rfl
    rw [hsum_pair F (fun j hj => by simp [F, hj]), hsum_pair G (fun j hj => by simp [G, hj]),
      ← Finset.sum_sub_distrib, list_sum_map_fin]
    apply Finset.sum_congr rfl; intro r _
    have h0 : 2 * r.val < 2 * cs.length := by omega
    have h1 : 2 * r.val + 1 < 2 * cs.length := by omega
    have hd := hdist cs[r.val] (List.getElem_mem r.isLt)
    have hs := hSdisj r
    have hr0 : (⟨(2 * r.val) / 2, by omega⟩ : Fin cs.length) = r := by apply Fin.ext; dsimp only; omega
    have hr1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin cs.length) = r := by apply Fin.ext; dsimp only; omega
    simp only [F, G, dif_pos h0, dif_pos h1, show (2 * r.val) % 2 = 0 by omega, ite_true,
      show (2 * r.val + 1) % 2 ≠ 0 by omega, ite_false, hr0, hr1,
      show (2 * r.val + 1) / 2 = r.val by omega,
      show (2 * r.val) / 2 = r.val by omega,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, cyc4, pair_eq_iff]
    have hfe : ∀ h, (⟨r.val, h⟩ : Fin cs.length) = r := fun h => rfl
    simp only [hfe, Fin.getElem_fin]
    dsimp only at hs
    clear hsum_pair hcard_union hdist hSdisj hScard F G A
    generalize cs[r.val] = q at hd hs ⊢
    obtain ⟨a, b', c, d⟩ := q
    dsimp only at hd hs ⊢
    rcases hd with ⟨hab, hac, had, hbc, hbd, hcd⟩
    rcases hs with ⟨haS, hbS, hcS, hdS⟩
    have hu5 : u = a ∨ u = b' ∨ u = c ∨ u = d ∨ (u ≠ a ∧ u ≠ b' ∧ u ≠ c ∧ u ≠ d) := by tauto
    have hv5 : v = a ∨ v = b' ∨ v = c ∨ v = d ∨ (v ≠ a ∧ v ≠ b' ∧ v ≠ c ∧ v ≠ d) := by tauto
    have huv' := huv.symm
    have hba := hab.symm; have hca := hac.symm; have hda := had.symm
    have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
    by_cases huS : u ∈ S r <;> by_cases hvS : v ∈ S r <;>
    rcases hu5 with hu | hu | hu | hu | ⟨hu1, hu2, hu3, hu4⟩ <;>
    rcases hv5 with hv | hv | hv | hv | ⟨hv1, hv2, hv3, hv4⟩ <;>
    (try subst u) <;> (try subst v) <;> simp_all

end Switch

section GraphKernel

variable {K : ℕ}

def Eset (K : ℕ) : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard 2

noncomputable def partsV (U : Finset (Finset (Fin K))) : Finset (Finset (Fin K)) :=
  Finset.univ.image (fun i : Fin K =>
    (@Finset.filter _ (fun j : Fin K => Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) i j) (fun _ => Classical.propDecidable _) Finset.univ))

def triV (U : Finset (Finset (Fin K))) (V : Finset (Fin K)) : Prop :=
  V.card = 3 ∧ ∀ H ∈ Eset K, H ⊆ V → H ∈ U

def starV (U : Finset (Finset (Fin K))) (V : Finset (Fin K)) : Prop :=
  ∃ c ∈ V, ∀ H ∈ U, H ⊆ V → c ∈ H

def shapesV (U : Finset (Finset (Fin K))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ((partsV U).filter (triV U)).card ≤ 1 ∧ ∀ V ∈ partsV U, triV U V ∨ starV U V

lemma mem_Eset_pair {u v : Fin K} (huv : u ≠ v) : ({u, v} : Finset (Fin K)) ∈ Eset K := by
  simp [Eset, Finset.mem_powersetCard, Finset.card_pair huv]

lemma partsV_mem_self (U : Finset (Finset (Fin K))) (i : Fin K) :
    i ∈ (@Finset.filter _ (fun j : Fin K => Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) i j) (fun _ => Classical.propDecidable _) Finset.univ) := by
  simp [Relation.EqvGen.refl]

lemma partsV_eq_of_mem {U : Finset (Finset (Fin K))} {i j : Fin K}
    (hij : Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) i j) :
    (@Finset.filter _ (fun x : Fin K => Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) i x) (fun _ => Classical.propDecidable _) Finset.univ) =
    (@Finset.filter _ (fun x : Fin K => Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) j x) (fun _ => Classical.propDecidable _) Finset.univ) := by
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hij) h,
         fun h => Relation.EqvGen.trans _ _ _ hij h⟩

lemma partsV_disjoint {U : Finset (Finset (Fin K))} {V₁ V₂ : Finset (Fin K)}
    (h1 : V₁ ∈ partsV U) (h2 : V₂ ∈ partsV U) (hne : V₁ ≠ V₂) : Disjoint V₁ V₂ := by
  unfold partsV at h1 h2
  obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  exact hne (partsV_eq_of_mem (Relation.EqvGen.trans _ _ _ hx1 (Relation.EqvGen.symm _ _ hx2)))

lemma partsV_edge_subset {U : Finset (Finset (Fin K))} {V : Finset (Fin K)}
    (hV : V ∈ partsV U) {u v : Fin K} (he : {u, v} ∈ U) (hu : u ∈ V) : v ∈ V := by
  unfold partsV at hV
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact Relation.EqvGen.trans _ _ _ hu (Relation.EqvGen.rel _ _ he)

lemma eqvGen_cross {α : Type*} {R : α → α → Prop} (hsym : ∀ x y, R x y → R y x)
    (S : Finset α) {a b : α} (h : Relation.EqvGen R a b) :
    (a ∈ S → b ∉ S → ∃ u ∈ S, ∃ v ∉ S, R u v) ∧
    (b ∈ S → a ∉ S → ∃ u ∈ S, ∃ v ∉ S, R u v) := by
  induction h with
  | rel x y hxy =>
    exact ⟨fun hx hy => ⟨x, hx, y, hy, hxy⟩, fun hy hx => ⟨y, hy, x, hx, hsym x y hxy⟩⟩
  | refl x => exact ⟨fun hx hnx => absurd hx hnx, fun hx hnx => absurd hx hnx⟩
  | symm x y _ ih => exact ⟨ih.2, ih.1⟩
  | trans x y z _ _ ih1 ih2 =>
    constructor
    · intro hx hz
      by_cases hy : y ∈ S
      · exact ih2.1 hy hz
      · exact ih1.1 hx hy
    · intro hz hx
      by_cases hy : y ∈ S
      · exact ih1.2 hy hx
      · exact ih2.2 hz hy

def HasWalk (U : Finset (Finset (Fin K))) : ℕ → Fin K → Fin K → Prop
  | 0, a, b => a = b
  | L + 1, a, b => ∃ w, HasWalk U L a w ∧ {w, b} ∈ U

lemma hasWalk_symm {U : Finset (Finset (Fin K))} : ∀ {L : ℕ} {a b : Fin K},
    HasWalk U L a b → HasWalk U L b a := by
  intro L
  induction L with
  | zero => intro a b h; exact h.symm
  | succ L ih =>
    intro a b ⟨w, hw, hwb⟩
    have hbw : {b, w} ∈ U := by first | assumption | rw [Finset.pair_comm]; assumption

    have hprepend : ∀ {M : ℕ} {x y z : Fin K}, {x, y} ∈ U → HasWalk U M y z → HasWalk U (M + 1) x z := by
      intro M
      induction M with
      | zero => intro x y z hxy hyz; subst hyz; exact ⟨x, rfl, hxy⟩
      | succ M ihM =>
        intro x y z hxy ⟨t, hyt, htz⟩
        exact ⟨t, ihM hxy hyt, htz⟩
    exact hprepend hbw (ih hw)

lemma hasWalk_trans {U : Finset (Finset (Fin K))} {L1 L2 : ℕ} {a b c : Fin K}
    (h1 : HasWalk U L1 a b) (h2 : HasWalk U L2 b c) : HasWalk U (L1 + L2) a c := by
  induction L2 generalizing c with
  | zero => subst h2; simpa using h1
  | succ L2 ih =>
    obtain ⟨w, hbw, hwc⟩ := h2
    exact ⟨w, ih hbw, hwc⟩

lemma eqvGen_to_hasWalk {U : Finset (Finset (Fin K))} {a b : Fin K}
    (h : Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) a b) :
    ∃ L, HasWalk U L a b := by
  induction h with
  | rel x y hxy => exact ⟨1, x, rfl, hxy⟩
  | refl x => exact ⟨0, rfl⟩
  | symm _ _ _ ih => obtain ⟨L, hL⟩ := ih; exact ⟨L, hasWalk_symm hL⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    obtain ⟨L1, h1⟩ := ih1; obtain ⟨L2, h2⟩ := ih2; exact ⟨L1 + L2, hasWalk_trans h1 h2⟩

lemma ker_zero_on_tri {δ : Finset (Fin K) → ℤ} {a b c : Fin K}
    (hker : ∀ u : Fin K, (Finset.univ.filter (fun v => v ≠ u)).sum (fun v => δ {u, v}) = 0)
    (hsupp : ∀ u ∈ ({a, b, c} : Finset (Fin K)), ∀ v : Fin K, v ≠ u → δ {u, v} ≠ 0 → v ∈ ({a, b, c} : Finset (Fin K))) :
    ∀ u ∈ ({a, b, c} : Finset (Fin K)), ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
  have h2 : ∀ x y : Fin K,
      (∀ u ∈ ({x, y} : Finset (Fin K)), ∀ v : Fin K, v ≠ u → δ {u, v} ≠ 0 → v ∈ ({x, y} : Finset (Fin K))) →
      ∀ u ∈ ({x, y} : Finset (Fin K)), ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
    intro x y hs u hu v hv
    by_contra hne
    have hv_in := hs u hu v hv hne
    have h0 := hker u
    rw [Finset.sum_eq_single v] at h0
    · exact hne h0
    · intro w hw hwv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_contra h2
      have hw_in := hs u hu w hw h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv_in hw_in
      rcases hu with rfl | rfl <;> rcases hv_in with rfl | rfl <;> rcases hw_in with rfl | rfl <;> tauto
    · intro h; simp [hv] at h
  by_cases hab : a = b
  · subst hab
    have hsub : ({a, a, c} : Finset (Fin K)) = {a, c} := by ext x; simp
    rw [hsub] at hsupp ⊢; exact h2 a c hsupp
  · by_cases hac : a = c
    · subst hac
      have hsub : ({a, b, a} : Finset (Fin K)) = {a, b} := by ext x; simp [or_comm]
      rw [hsub] at hsupp ⊢; exact h2 a b hsupp
    · by_cases hbc : b = c
      · subst hbc
        have hsub : ({a, b, b} : Finset (Fin K)) = {a, b} := by ext x; simp
        rw [hsub] at hsupp ⊢; exact h2 a b hsupp
      · have hka : δ {a, b} + δ {a, c} = 0 := by
          have h0 := hker a
          rw [← Finset.sum_subset (s₁ := {b, c}) (by intro w hw; simp at hw ⊢; rcases hw with rfl | rfl <;> [exact Ne.symm hab; exact Ne.symm hac]) (by
            intro w hw hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            by_contra hne
            have := hsupp a (by simp) w hw hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at this hnot
            tauto)] at h0
          rwa [Finset.sum_pair hbc] at h0
        have hkb : δ {b, a} + δ {b, c} = 0 := by
          have h0 := hker b
          rw [← Finset.sum_subset (s₁ := {a, c}) (by intro w hw; simp at hw ⊢; rcases hw with rfl | rfl <;> [exact hab; exact Ne.symm hbc]) (by
            intro w hw hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            by_contra hne
            have := hsupp b (by simp) w hw hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at this hnot
            tauto)] at h0
          rwa [Finset.sum_pair hac] at h0
        have hkc : δ {c, a} + δ {c, b} = 0 := by
          have h0 := hker c
          rw [← Finset.sum_subset (s₁ := {a, b}) (by intro w hw; simp at hw ⊢; rcases hw with rfl | rfl <;> [exact hac; exact hbc]) (by
            intro w hw hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            by_contra hne
            have := hsupp c (by simp) w hw hne
            simp only [Finset.mem_insert, Finset.mem_singleton] at this hnot
            tauto)] at h0
          rwa [Finset.sum_pair hab] at h0
        rw [Finset.pair_comm b a] at hkb
        rw [Finset.pair_comm c a, Finset.pair_comm c b] at hkc
        have hab0 : δ {a, b} = 0 := by omega
        have hac0 : δ {a, c} = 0 := by omega
        have hbc0 : δ {b, c} = 0 := by omega
        have hba0 : δ {b, a} = 0 := by rw [Finset.pair_comm b a]; exact hab0
        have hca0 : δ {c, a} = 0 := by rw [Finset.pair_comm c a]; exact hac0
        have hcb0 : δ {c, b} = 0 := by rw [Finset.pair_comm c b]; exact hbc0
        intro u hu v hv
        by_contra hne
        have hv_in := hsupp u hu v hv hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv_in
        rcases hu with rfl | rfl | rfl <;> rcases hv_in with rfl | rfl | rfl
        all_goals first | exact hv rfl | apply hne; assumption

lemma ker_leaf_zero {δ : Finset (Fin K) → ℤ} {u w : Fin K}
    (hker : ∀ x : Fin K, (Finset.univ.filter (fun v => v ≠ x)).sum (fun v => δ {x, v}) = 0)
    (honly : ∀ v : Fin K, v ≠ u → δ {u, v} ≠ 0 → v = w) :
    ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
  intro v hv
  by_contra hne
  have hvw : v = w := honly v hv hne
  subst hvw
  have h0 := hker u
  rw [Finset.sum_eq_single v] at h0
  · exact hne h0
  · intro x hx hxv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra h2
    exact hxv (honly x hx h2)
  · intro h; simp [hv] at h

lemma ker_zero_of_shapes_insert {U : Finset (Finset (Fin K))} (hU : shapesV U)
    (e0 : Finset (Fin K)) (δ : Finset (Fin K) → ℤ)
    (hker : ∀ u : Fin K, (Finset.univ.filter (fun v => v ≠ u)).sum (fun v => δ {u, v}) = 0)
    (hsupp : ∀ u v : Fin K, u ≠ v → δ {u, v} ≠ 0 → {u, v} ∈ U ∨ {u, v} = e0) :
    ∀ u v : Fin K, u ≠ v → δ {u, v} = 0 := by
  classical
  have hstar_at_most_one : ∀ V ∈ partsV U, starV U V →
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → {x, y} ≠ e0) →
      ∀ u ∈ V, ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
    intro V hV ⟨c, hcV, hc⟩ hno_in
    have hleaf : ∀ u ∈ V, u ≠ c → u ∉ e0 → ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
      intro u huV huc hue
      apply ker_leaf_zero (w := c) hker
      intro v hvu hne
      rcases hsupp u v (Ne.symm hvu) (by first | assumption | rw [Finset.pair_comm u v]; assumption) with hUuv | heuv
      · have hvV : v ∈ V := partsV_edge_subset hV hUuv huV
        have hsub : ({u, v} : Finset (Fin K)) ⊆ V := by
          intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
        have hc_in := hc {u, v} hUuv hsub
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
        rcases hc_in with rfl | rfl
        · exact absurd rfl huc
        · rfl
      · exfalso; apply hue; rw [← heuv]; exact Finset.mem_insert_self u {v}
    by_cases hex : ∃ x ∈ V, x ∈ e0
    · obtain ⟨x, hxV, hxe⟩ := hex
      have hother_not : ∀ u ∈ V, u ≠ c → u ≠ x → ∀ v : Fin K, v ≠ u → δ {u, v} = 0 := by
        intro u huV huc hux
        apply ker_leaf_zero (w := c) hker
        intro v hvu hne
        rcases hsupp u v (Ne.symm hvu) (by first | assumption | rw [Finset.pair_comm u v]; assumption) with hUuv | heuv
        · have hvV : v ∈ V := partsV_edge_subset hV hUuv huV
          have hsub : ({u, v} : Finset (Fin K)) ⊆ V := by
            intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
          have hc_in := hc {u, v} hUuv hsub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl
          · exact absurd rfl huc
          · rfl
        · exfalso
          have hx_in : x ∈ ({u, v} : Finset (Fin K)) := heuv ▸ hxe
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
          rcases hx_in with rfl | rfl
          · exact hux rfl
          · exact hno_in u huV x hxV (Ne.symm hvu) heuv
      by_cases hxc : x = c
      · subst x
        have hc0 : ∀ v : Fin K, v ≠ c → δ {c, v} = 0 := by
          by_cases hey : ∃ y : Fin K, y ≠ c ∧ {c, y} = e0
          · obtain ⟨y, _, hy⟩ := hey
            apply ker_leaf_zero (w := y) hker
            intro v hvc hne
            rcases hsupp c v (Ne.symm hvc) (by first | assumption | rw [Finset.pair_comm c v]; assumption) with hUcv | hecv
            · have hvV : v ∈ V := partsV_edge_subset hV hUcv hcV
              exact absurd (by rw [Finset.pair_comm]; exact hother_not v hvV hvc hvc c (Ne.symm hvc)) hne
            · have heq : ({c, v} : Finset (Fin K)) = {c, y} := hecv.trans hy.symm
              rw [pair_eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨_, he⟩
              · rfl
              · exact False.elim (hvc he)
          · push_neg at hey
            intro v hvc
            by_contra hne
            rcases hsupp c v (Ne.symm hvc) (by first | assumption | rw [Finset.pair_comm c v]; assumption) with hUcv | hecv
            · have hvV : v ∈ V := partsV_edge_subset hV hUcv hcV
              exact hne (by rw [Finset.pair_comm]; exact hother_not v hvV hvc hvc c (Ne.symm hvc))
            · exact hey v hvc hecv
        intro u huV v hvu
        by_cases huc : u = c
        · subst huc; exact hc0 v hvu
        · exact hother_not u huV huc huc v hvu
      · have hc0 : ∀ v : Fin K, v ≠ c → δ {c, v} = 0 := by
          apply ker_leaf_zero (w := x) hker
          intro v hvc hne
          rcases hsupp c v (Ne.symm hvc) (by first | assumption | rw [Finset.pair_comm c v]; assumption) with hUcv | hecv
          · have hvV : v ∈ V := partsV_edge_subset hV hUcv hcV
            by_cases hvx : v = x
            · exact hvx
            · exact absurd (by rw [Finset.pair_comm]; exact hother_not v hvV hvc hvx c (Ne.symm hvc)) hne
          · exfalso
            have hx_in : x ∈ ({c, v} : Finset (Fin K)) := hecv ▸ hxe
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            rcases hx_in with rfl | rfl
            · exact hxc rfl
            · exact hno_in c hcV x hxV (Ne.symm hvc) hecv
        have hx0 : ∀ v : Fin K, v ≠ x → δ {x, v} = 0 := by
          by_cases hey : ∃ y : Fin K, y ≠ x ∧ {x, y} = e0
          · obtain ⟨y, _, hy⟩ := hey
            apply ker_leaf_zero (w := y) hker
            intro v hvx hne
            rcases hsupp x v (Ne.symm hvx) (by first | assumption | rw [Finset.pair_comm x v]; assumption) with hUxv | hexv
            · have hvV : v ∈ V := partsV_edge_subset hV hUxv hxV
              have hsub : ({x, v} : Finset (Fin K)) ⊆ V := by
                intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
              have hc_in := hc {x, v} hUxv hsub
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
              rcases hc_in with rfl | rfl
              · exact absurd rfl hxc
              · exact absurd (by rw [Finset.pair_comm]; exact hc0 x hxc) hne
            · have heq : ({x, v} : Finset (Fin K)) = {x, y} := hexv.trans hy.symm
              rw [pair_eq_iff] at heq
              rcases heq with ⟨_, rfl⟩ | ⟨_, he⟩
              · rfl
              · exact False.elim (hvx he)
          · push_neg at hey
            intro v hvx
            by_contra hne
            rcases hsupp x v (Ne.symm hvx) (by first | assumption | rw [Finset.pair_comm x v]; assumption) with hUxv | hexv
            · have hvV : v ∈ V := partsV_edge_subset hV hUxv hxV
              have hsub : ({x, v} : Finset (Fin K)) ⊆ V := by
                intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
              have hc_in := hc {x, v} hUxv hsub
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
              rcases hc_in with rfl | rfl
              · exact hxc rfl
              · exact hne (by rw [Finset.pair_comm]; exact hc0 x hxc)
            · exact hey v hvx hexv
        intro u huV v hvu
        by_cases huc : u = c
        · subst huc; exact hc0 v hvu
        · by_cases hux : u = x
          · subst hux; exact hx0 v hvu
          · exact hother_not u huV huc hux v hvu
    · push_neg at hex
      have hc0 : ∀ v : Fin K, v ≠ c → δ {c, v} = 0 := by
        intro v hvc
        by_contra hne
        rcases hsupp c v (Ne.symm hvc) (by first | assumption | rw [Finset.pair_comm c v]; assumption) with hUcv | hecv
        · have hvV : v ∈ V := partsV_edge_subset hV hUcv hcV
          exact hne (by rw [Finset.pair_comm]; exact hleaf v hvV hvc (hex v hvV) c (Ne.symm hvc))
        · exact hex c hcV (hecv ▸ Finset.mem_insert_self c {v})
      intro u huV v hvu
      by_cases huc : u = c
      · subst huc; exact hc0 v hvu
      · exact hleaf u huV huc (hex u huV) v hvu
  intro u v huv
  let Vu := (@Finset.filter _ (fun j : Fin K => Relation.EqvGen (fun x y : Fin K => {x, y} ∈ U) u j) (fun _ => Classical.propDecidable _) Finset.univ)
  have hVu : Vu ∈ partsV U := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have huVu : u ∈ Vu := partsV_mem_self U u
  rcases hU.2 Vu hVu with htri | hstar
  · obtain ⟨a, b, c, hab, hac, hbc, hVu_eq⟩ := Finset.card_eq_three.mp htri.1
    have hno_cross : ∀ x ∈ Vu, ∀ y : Fin K, y ≠ x → δ {x, y} ≠ 0 → y ∈ Vu := by
      intro x hxVu y hyx hne
      rcases hsupp x y (Ne.symm hyx) (by first | assumption | rw [Finset.pair_comm x y]; assumption) with hUxy | hexy
      · exact partsV_edge_subset hVu hUxy hxVu
      · by_contra hyVu
        let Vy := (@Finset.filter _ (fun j : Fin K => Relation.EqvGen (fun a' b' : Fin K => {a', b'} ∈ U) y j) (fun _ => Classical.propDecidable _) Finset.univ)
        have hVy : Vy ∈ partsV U := Finset.mem_image_of_mem _ (Finset.mem_univ y)
        have hyVy : y ∈ Vy := partsV_mem_self U y
        have hne_V : Vy ≠ Vu := fun h => hyVu (h ▸ hyVy)
        rcases hU.2 Vy hVy with htriY | hstarY
        · have hcard2 : 2 ≤ ((partsV U).filter (triV U)).card := by
            have hsub : ({Vu, Vy} : Finset _) ⊆ (partsV U).filter (triV U) := by
              intro z hz; simp at hz; rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hVu, htri⟩
              · exact Finset.mem_filter.mpr ⟨hVy, htriY⟩
            calc 2 = ({Vu, Vy} : Finset _).card := (Finset.card_pair hne_V.symm).symm
              _ ≤ ((partsV U).filter (triV U)).card := Finset.card_le_card hsub
          have := hU.1; omega
        · have hxVy : x ∉ Vy := by
            intro h
            exact Finset.disjoint_left.mp (partsV_disjoint hVy hVu hne_V) h hxVu
          have hno_in : ∀ p ∈ Vy, ∀ q ∈ Vy, p ≠ q → {p, q} ≠ e0 := by
            intro p hp q hq _ heq
            have hx_in : x ∈ ({p, q} : Finset (Fin K)) := (heq.trans hexy.symm) ▸ Finset.mem_insert_self x {y}
            simp at hx_in; rcases hx_in with rfl | rfl <;> exact hxVy ‹_›
          have := hstar_at_most_one Vy hVy hstarY hno_in y hyVy x (Ne.symm hyx)
          rw [Finset.pair_comm] at this
          exact hne this
    rw [hVu_eq] at huVu hno_cross
    exact ker_zero_on_tri hker hno_cross u huVu v (Ne.symm huv)
  · by_cases hin : ∃ x ∈ Vu, ∃ y ∈ Vu, x ≠ y ∧ {x, y} = e0
    · obtain ⟨x, hxVu, y, hyVu, hxy, he0⟩ := hin
      obtain ⟨c, hcVu, hc⟩ := hstar
      have hother : ∀ w ∈ Vu, w ∉ ({c, x, y} : Finset (Fin K)) → ∀ z : Fin K, z ≠ w → δ {w, z} = 0 := by
        intro w hwVu hw3
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw3
        apply ker_leaf_zero (w := c) hker
        intro z hzw hne
        rcases hsupp w z (Ne.symm hzw) (by first | assumption | rw [Finset.pair_comm w z]; assumption) with hUwz | hewz
        · have hzVu : z ∈ Vu := partsV_edge_subset hVu hUwz hwVu
          have hsub : ({w, z} : Finset (Fin K)) ⊆ Vu := by
            intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
          have hc_in := hc {w, z} hUwz hsub
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl
          · exact absurd rfl hw3.1
          · rfl
        · exfalso
          have hw_in : w ∈ ({x, y} : Finset (Fin K)) := (he0.symm ▸ hewz) ▸ Finset.mem_insert_self w {z}
          simp at hw_in; rcases hw_in with rfl | rfl <;> tauto
      have hstay : ∀ w ∈ ({c, x, y} : Finset (Fin K)), ∀ z : Fin K, z ≠ w →
          δ {w, z} ≠ 0 → z ∈ ({c, x, y} : Finset (Fin K)) := by
        intro w hw3 z hzw hne
        by_contra hz3
        rcases hsupp w z (Ne.symm hzw) (by first | assumption | rw [Finset.pair_comm w z]; assumption) with hUwz | hewz
        · have hwVu : w ∈ Vu := by simp at hw3; rcases hw3 with rfl | rfl | rfl <;> assumption
          have hzVu : z ∈ Vu := partsV_edge_subset hVu hUwz hwVu
          exact hne (by rw [Finset.pair_comm]; exact hother z hzVu hz3 w (Ne.symm hzw))
        · have hz_in : z ∈ ({x, y} : Finset (Fin K)) :=
            (he0.symm ▸ hewz) ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          simp at hz_in; rcases hz_in with rfl | rfl <;> exact hz3 (by simp)
      by_cases hu3 : u ∈ ({c, x, y} : Finset (Fin K))
      · exact ker_zero_on_tri hker hstay u hu3 v (Ne.symm huv)
      · exact hother u huVu hu3 v (Ne.symm huv)
    · push_neg at hin
      exact hstar_at_most_one Vu hVu hstar hin u huVu v (Ne.symm huv)

lemma exists_P4_of_not_tri_not_star {U : Finset (Finset (Fin K))} (hUE : U ⊆ Eset K)
    {V : Finset (Fin K)} (hV : V ∈ partsV U) (hnt : ¬ triV U V) (hns : ¬ starV U V) :
    ∃ a b c d : Fin K, Distinct4 a b c d ∧ {a, b} ∈ U ∧ {b, c} ∈ U ∧ {c, d} ∈ U := by
  classical
  have hVne : V.Nonempty := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨i, partsV_mem_self U i⟩
  let degU : Fin K → ℕ := fun x => (Finset.univ.filter (fun y : Fin K => {x, y} ∈ U)).card
  obtain ⟨c, hcV, hc_max⟩ := Finset.exists_max_image V degU hVne
  have hex_edge : ∃ x y : Fin K, x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ {x, y} ∈ U ∧ x ≠ c ∧ y ≠ c := by
    have hnot : ¬ (∀ H ∈ U, H ⊆ V → c ∈ H) := fun h => hns ⟨c, hcV, h⟩
    push_neg at hnot
    obtain ⟨H, hHU, hHV, hcH⟩ := hnot
    have hH2 : H.card = 2 := (Finset.mem_powersetCard.mp (hUE hHU)).2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hH2
    have hxV : x ∈ V := hHV (Finset.mem_insert_self x {y})
    have hyV : y ∈ V := hHV (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hxc : x ≠ c := fun h => hcH (h ▸ Finset.mem_insert_self x {y})
    have hyc : y ≠ c := fun h => hcH (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    exact ⟨x, y, hxV, hyV, hxy, hHU, hxc, hyc⟩
  obtain ⟨x, y, hxV, hyV, hxy, hxyU, hxc, hyc⟩ := hex_edge
  by_cases hcx : {c, x} ∈ U
  · by_cases hcy : {c, y} ∈ U
    · have hsub3 : ({c, x, y} : Finset (Fin K)) ⊆ V := by
        intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c, x, y} : Finset (Fin K)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxc.symm, hyc.symm]), Finset.card_pair hxy]
      have hV_ne3 : V ≠ {c, x, y} := by
        intro heq
        apply hnt
        refine ⟨by rw [heq, hcard3], ?_⟩
        intro H hHE hHV
        have hH2 := (Finset.mem_powersetCard.mp hHE).2
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hH2
        have hu := hHV (Finset.mem_insert_self u {v})
        have hv := hHV (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        rw [heq] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        all_goals try exact absurd rfl huv
        all_goals try exact hcx
        all_goals try exact hcy
        all_goals try exact hxyU
        all_goals try (rw [Finset.pair_comm]; exact hcx)
        all_goals try (rw [Finset.pair_comm]; exact hcy)
        all_goals try (rw [Finset.pair_comm]; exact hxyU)
      obtain ⟨z, hzV, hz3⟩ : ∃ z ∈ V, z ∉ ({c, x, y} : Finset (Fin K)) := by
        by_contra hall; push_neg at hall
        exact hV_ne3 (Finset.Subset.antisymm hall hsub3)
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcV hzV
      have hrel : Relation.EqvGen (fun a' b' : Fin K => {a', b'} ∈ U) c z :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcV) hzV
      obtain ⟨u, hu3, d, hd3, hud⟩ :=
        (eqvGen_cross (fun a' b' h => by first | assumption | rw [Finset.pair_comm]; assumption) {c, x, y} hrel).1 (by simp) hz3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu3 hd3
      rcases hu3 with hu | hu | hu
      · subst u
        exact ⟨d, c, x, y, ⟨hd3.1, hd3.2.1, hd3.2.2, hxc.symm, hyc.symm, hxy⟩, by rw [Finset.pair_comm d c]; exact hud, hcx, hxyU⟩
      · subst u
        exact ⟨d, x, c, y, ⟨hd3.2.1, hd3.1, hd3.2.2, hxc, hxy, hyc.symm⟩, by rw [Finset.pair_comm d x]; exact hud, by rw [Finset.pair_comm x c]; exact hcx, hcy⟩
      · subst u
        exact ⟨d, y, c, x, ⟨hd3.2.2, hd3.1, hd3.2.1, hyc, hxy.symm, hxc.symm⟩, by rw [Finset.pair_comm d y]; exact hud, by rw [Finset.pair_comm y c]; exact hcy, hcx⟩
    · have hdeg_x : 2 ≤ degU x := by
        have hsub : ({c, y} : Finset (Fin K)) ⊆ Finset.univ.filter (fun z : Fin K => {x, z} ∈ U) := by
          intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
          · rwa [Finset.pair_comm]
          · exact hxyU
        calc 2 = ({c, y} : Finset (Fin K)).card := (Finset.card_pair hyc.symm).symm
          _ ≤ degU x := Finset.card_le_card hsub
      have hdeg_c : 2 ≤ degU c := hdeg_x.trans (hc_max x hxV)
      have hex_d : ∃ d : Fin K, d ≠ x ∧ {c, d} ∈ U := by
        by_contra hall; push_neg at hall
        have hsub : Finset.univ.filter (fun z : Fin K => {c, z} ∈ U) ⊆ {x} := by
          intro z hz; simp at hz ⊢; by_contra hzx; exact hall z hzx hz
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        change (Finset.univ.filter (fun z : Fin K => {c, z} ∈ U)).card ≥ 2 at hdeg_c
        omega
      obtain ⟨d, hdx, hcd⟩ := hex_d
      have hdc : d ≠ c := by
        intro h; subst h
        have := (Finset.mem_powersetCard.mp (hUE hcd)).2
        simp at this
      have hdy : d ≠ y := fun h => hcy (h ▸ hcd)
      exact ⟨d, c, x, y, ⟨hdc, hdx, hdy, hxc.symm, hyc.symm, hxy⟩, by first | assumption | rw [Finset.pair_comm]; assumption, hcx, hxyU⟩
  · by_cases hcy : {c, y} ∈ U
    · have hdeg_y : 2 ≤ degU y := by
        have hsub : ({c, x} : Finset (Fin K)) ⊆ Finset.univ.filter (fun z : Fin K => {y, z} ∈ U) := by
          intro z hz; simp at hz ⊢; rcases hz with rfl | rfl
          · rwa [Finset.pair_comm]
          · rwa [Finset.pair_comm]
        calc 2 = ({c, x} : Finset (Fin K)).card := (Finset.card_pair hxc.symm).symm
          _ ≤ degU y := Finset.card_le_card hsub
      have hdeg_c : 2 ≤ degU c := hdeg_y.trans (hc_max y hyV)
      have hex_d : ∃ d : Fin K, d ≠ y ∧ {c, d} ∈ U := by
        by_contra hall; push_neg at hall
        have hsub : Finset.univ.filter (fun z : Fin K => {c, z} ∈ U) ⊆ {y} := by
          intro z hz; simp at hz ⊢; by_contra hzy; exact hall z hzy hz
        have := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at this
        change (Finset.univ.filter (fun z : Fin K => {c, z} ∈ U)).card ≥ 2 at hdeg_c
        omega
      obtain ⟨d, hdy, hcd⟩ := hex_d
      have hdc : d ≠ c := by
        intro h; subst h
        have := (Finset.mem_powersetCard.mp (hUE hcd)).2
        simp at this
      have hdx : d ≠ x := fun h => hcx (h ▸ hcd)
      exact ⟨d, c, y, x, ⟨hdc, hdy, hdx, hyc.symm, hxc.symm, hxy.symm⟩, by first | assumption | rw [Finset.pair_comm]; assumption, hcy, by first | assumption | rw [Finset.pair_comm]; assumption⟩
    ·
      obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hV
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcV hxV
      have hrel : Relation.EqvGen (fun a' b' : Fin K => {a', b'} ∈ U) c x :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hcV) hxV
      have hexW : ∃ L, ∃ z ∈ ({x, y} : Finset (Fin K)), HasWalk U L c z := by
        obtain ⟨L, hL⟩ := eqvGen_to_hasWalk hrel
        exact ⟨L, x, by simp, hL⟩
      let L := Nat.find hexW
      have hL : ∃ z ∈ ({x, y} : Finset (Fin K)), HasWalk U L c z := Nat.find_spec hexW
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt
        obtain ⟨z, hz, hw⟩ := hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        have hcases : L = 0 ∨ L = 1 := by omega
        rcases hcases with h0 | h1
        · rw [h0] at hw; dsimp [HasWalk] at hw
          rcases hz with rfl | rfl <;> [exact hxc hw.symm; exact hyc hw.symm]
        · rw [h1] at hw; obtain ⟨w, hcw, hwz⟩ := hw; dsimp [HasWalk] at hcw; subst hcw
          rcases hz with rfl | rfl <;> [exact hcx hwz; exact hcy hwz]
      obtain ⟨z, hz, hw⟩ := hL
      have hL_eq : L = (L - 2) + 2 := by omega
      rw [hL_eq] at hw
      obtain ⟨p1, ⟨p2, hp2, hp21⟩, hp1z⟩ := hw
      have hp1 : HasWalk U (L - 1) c p1 := by
        rw [show L - 1 = (L - 2) + 1 by omega]
        exact ⟨p2, hp2, hp21⟩
      have hp1_not : p1 ∉ ({x, y} : Finset (Fin K)) := fun h =>
        Nat.find_min hexW (m := L - 1) (by omega) ⟨p1, h, hp1⟩
      have hp2_not : p2 ∉ ({x, y} : Finset (Fin K)) := fun h =>
        Nat.find_min hexW (m := L - 2) (by omega) ⟨p2, h, hp2⟩
      have hp21_ne : p2 ≠ p1 := by
        intro h; subst h; have := (Finset.mem_powersetCard.mp (hUE hp21)).2; simp at this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz hp1_not hp2_not
      rcases hz with hz | hz
      · subst z
        exact ⟨p2, p1, x, y, ⟨hp21_ne, hp2_not.1, hp2_not.2, hp1_not.1, hp1_not.2, hxy⟩, hp21, hp1z, hxyU⟩
      · subst z
        exact ⟨p2, p1, y, x, ⟨hp21_ne, hp2_not.2, hp2_not.1, hp1_not.2, hp1_not.1, hxy.symm⟩, hp21, hp1z, by rw [Finset.pair_comm y x]; exact hxyU⟩

lemma card_supp_ge_four {δ : Finset (Fin K) → ℤ}
    (hker : ∀ u : Fin K, (Finset.univ.filter (fun v => v ≠ u)).sum (fun v => δ {u, v}) = 0)
    (hne : ∃ H ∈ Eset K, δ H ≠ 0) :
    4 ≤ ((Eset K).filter (fun H => δ H ≠ 0)).card := by
  classical
  let S := (Eset K).filter (fun H => δ H ≠ 0)
  obtain ⟨H0, hH0E, hH0ne⟩ := hne
  have hH0S : H0 ∈ S := Finset.mem_filter.mpr ⟨hH0E, hH0ne⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hH0E).2

  have hex_c : ∃ c : Fin K, c ≠ a ∧ c ≠ b ∧ δ {a, c} ≠ 0 := by
    by_contra hall; push_neg at hall
    have h0 := ker_leaf_zero (w := b) hker (fun v hva hne => by
      by_contra hvb; exact hne (hall v hva hvb)) b (Ne.symm hab)
    exact hH0ne h0
  obtain ⟨c, hca, hcb, hac_ne⟩ := hex_c

  have hex_d : ∃ d : Fin K, d ≠ b ∧ d ≠ a ∧ δ {b, d} ≠ 0 := by
    by_contra hall; push_neg at hall
    have h0 := ker_leaf_zero (w := a) hker (fun v hvb hne => by
      by_contra hva; exact hne (hall v hvb hva)) a hab
    rw [Finset.pair_comm] at h0
    exact hH0ne h0
  obtain ⟨d, hdb, hda, hbd_ne⟩ := hex_d
  by_cases hcd : c = d
  · subst hcd

    have hex4 : ∃ u ∈ ({a, b, c} : Finset (Fin K)), ∃ v : Fin K, v ≠ u ∧ δ {u, v} ≠ 0 ∧ v ∉ ({a, b, c} : Finset (Fin K)) := by
      by_contra hall; push_neg at hall
      have := ker_zero_on_tri hker (fun u hu v hv hne => by
        by_contra hnot; exact hnot (hall u hu v hv hne)) a (by simp) b (Ne.symm hab)
      exact hH0ne this
    obtain ⟨u, hu3, v, hvu, huv_ne, hv3⟩ := hex4
    have hsub : ({({a, b} : Finset (Fin K)), {a, c}, {b, c}, {u, v}} : Finset (Finset (Fin K))) ⊆ S := by
      intro H hH; simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · exact hH0S
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hca.symm, hac_ne⟩
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hcb.symm, hbd_ne⟩
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hvu.symm, huv_ne⟩
    have h4 : ({({a, b} : Finset (Fin K)), {a, c}, {b, c}, {u, v}} : Finset (Finset (Fin K))).card = 4 := by
      have hne_uv : ∀ x y : Fin K, x ∈ ({a, b, c} : Finset (Fin K)) → y ∈ ({a, b, c} : Finset (Fin K)) →
          ({x, y} : Finset (Fin K)) ≠ {u, v} := by
        intro x y hx hy heq
        have hv_in : v ∈ ({x, y} : Finset (Fin K)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp at hv_in; rcases hv_in with rfl | rfl <;> exact hv3 ‹_›
      have hab_ac : ({a, b} : Finset (Fin K)) ≠ {a, c} := by
        intro he
        have hb : b ∈ ({a, c} : Finset (Fin K)) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        exact hb.elim (Ne.symm hab) hcb.symm
      have hab_bc : ({a, b} : Finset (Fin K)) ≠ {b, c} := by
        intro he
        have ha : a ∈ ({b, c} : Finset (Fin K)) := he ▸ Finset.mem_insert_self a {b}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        exact ha.elim hab hca.symm
      have hac_bc : ({a, c} : Finset (Fin K)) ≠ {b, c} := by
        intro he
        have ha : a ∈ ({b, c} : Finset (Fin K)) := he ▸ Finset.mem_insert_self a {c}
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        exact ha.elim hab hca.symm
      have hab_uv := hne_uv a b (by simp) (by simp)
      have hac_uv := hne_uv a c (by simp) (by simp)
      have hbc_uv := hne_uv b c (by simp) (by simp)
      have hAB : ({a, b} : Finset (Fin K)) ∉ ({{a, c}, {b, c}, {u, v}} : Finset (Finset (Fin K))) := by
        simp [hab_ac, hab_bc, hab_uv]
      have hAC : ({a, c} : Finset (Fin K)) ∉ ({{b, c}, {u, v}} : Finset (Finset (Fin K))) := by
        simp [hac_bc, hac_uv]
      rw [Finset.card_insert_of_notMem hAB, Finset.card_insert_of_notMem hAC,
        Finset.card_pair hbc_uv]
    exact h4 ▸ Finset.card_le_card hsub
  ·
    have hex_e : ∃ e : Fin K, e ≠ c ∧ e ≠ a ∧ δ {c, e} ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 := ker_leaf_zero (w := a) hker (fun v hvc hne => by
        by_contra hva; exact hne (hall v hvc hva)) a hca.symm
      rw [Finset.pair_comm] at h0
      exact hac_ne h0
    obtain ⟨e, hec, hea, hce_ne⟩ := hex_e
    have hsub : ({({a, b} : Finset (Fin K)), {a, c}, {b, d}, {c, e}} : Finset (Finset (Fin K))) ⊆ S := by
      intro H hH; simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl | rfl | rfl
      · exact hH0S
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hca.symm, hac_ne⟩
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hdb.symm, hbd_ne⟩
      · exact Finset.mem_filter.mpr ⟨mem_Eset_pair hec.symm, hce_ne⟩
    have h4 : ({({a, b} : Finset (Fin K)), {a, c}, {b, d}, {c, e}} : Finset (Finset (Fin K))).card = 4 := by
      have hp {x y z w : Fin K} (h : ({x, y} : Finset (Fin K)) = {z, w}) := pair_eq_iff.mp h
      have h₁ : ({a, b} : Finset (Fin K)) ∉ ({{a, c}, {b, d}, {c, e}} : Finset (Finset (Fin K))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := hp h; grind, fun h => by have := hp h; grind, fun h => by have := hp h; grind⟩
      have h₂ : ({a, c} : Finset (Fin K)) ∉ ({{b, d}, {c, e}} : Finset (Finset (Fin K))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := hp h; grind, fun h => by have := hp h; grind⟩
      have h₃ : ({b, d} : Finset (Fin K)) ≠ {c, e} := by
        intro h; have := hp h; grind
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂, Finset.card_pair h₃]
    exact h4 ▸ Finset.card_le_card hsub

lemma card_le_of_shapesV {U : Finset (Finset (Fin K))} (hK : 5 ≤ K) (hUE : U ⊆ Eset K)
    (hU : shapesV U) : U.card ≤ K - 1 := by
  classical

  have hedge_comp : ∀ H ∈ U, ∃! V ∈ partsV U, H ⊆ V := by
    intro H hHU
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hUE hHU)).2
    let Vu := (@Finset.filter _ (fun j : Fin K => Relation.EqvGen (fun x y : Fin K => {x, y} ∈ U) u j) (fun _ => Classical.propDecidable _) Finset.univ)
    refine ⟨Vu, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), ?_⟩, ?_⟩
    · intro z hz; simp at hz; rcases hz with hz | hz
      · subst z; exact partsV_mem_self U u
      · subst z; exact partsV_edge_subset (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hHU (partsV_mem_self U u)
    · intro V ⟨hV, hsub⟩
      by_contra hne
      exact Finset.disjoint_left.mp (partsV_disjoint hV (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hne)
        (hsub (Finset.mem_insert_self u {v})) (partsV_mem_self U u)
  have hU_sum : U.card = (partsV U).sum (fun V => (U.filter (fun H => H ⊆ V)).card) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext H; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hHU; obtain ⟨V, ⟨hV, hsub⟩, _⟩ := hedge_comp H hHU; exact ⟨V, hV, hHU, hsub⟩
      · rintro ⟨_, _, hHU, _⟩; exact hHU
    · intro V1 hV1 V2 hV2 hne
      change Disjoint (U.filter (fun H => H ⊆ V1)) (U.filter (fun H => H ⊆ V2))
      rw [Finset.disjoint_left]
      intro H hH1 hH2
      simp only [Finset.mem_filter] at hH1 hH2
      obtain ⟨V, _, huniq⟩ := hedge_comp H hH1.1
      exact hne ((huniq V1 ⟨hV1, hH1.2⟩).trans (huniq V2 ⟨hV2, hH2.2⟩).symm)
  have hK_sum : K = (partsV U).sum Finset.card := by
    have hunion : (partsV U).biUnion id = Finset.univ := by
      ext i; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), partsV_mem_self U i⟩
    have hcard := Finset.card_biUnion (s := partsV U) (t := id) (fun V1 h1 V2 h2 hne => partsV_disjoint h1 h2 hne)
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hstar_le : ∀ V ∈ partsV U, starV U V → (U.filter (fun H => H ⊆ V)).card ≤ V.card - 1 := by
    intro V _ ⟨c, hcV, hc⟩
    have hinj : ∀ H ∈ U.filter (fun H => H ⊆ V), ∃ v ∈ V.erase c, H = {c, v} := by
      intro H hH
      simp only [Finset.mem_filter] at hH
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hUE hH.1)).2
      have hcH := hc {u, v} hH.1 hH.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcH
      rcases hcH with hcu | hcv
      · subst u
        exact ⟨v, Finset.mem_erase.mpr ⟨Ne.symm huv, hH.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩, rfl⟩
      · subst v
        exact ⟨u, Finset.mem_erase.mpr ⟨huv, hH.2 (Finset.mem_insert_self u {c})⟩, Finset.pair_comm u c⟩
    have hsub : U.filter (fun H => H ⊆ V) ⊆ (V.erase c).image (fun v => ({c, v} : Finset (Fin K))) := by
      intro H hH; obtain ⟨v, hv, rfl⟩ := hinj H hH; exact Finset.mem_image_of_mem _ hv
    calc (U.filter (fun H => H ⊆ V)).card
        ≤ ((V.erase c).image (fun v => ({c, v} : Finset (Fin K)))).card := Finset.card_le_card hsub
      _ ≤ (V.erase c).card := Finset.card_image_le
      _ = V.card - 1 := Finset.card_erase_of_mem hcV
  have htri_le : ∀ V ∈ partsV U, triV U V → (U.filter (fun H => H ⊆ V)).card ≤ V.card := by
    intro V _ htri
    have hsub : U.filter (fun H => H ⊆ V) ⊆ V.powersetCard 2 := by
      intro H hH; simp only [Finset.mem_filter] at hH
      exact Finset.mem_powersetCard.mpr ⟨hH.2, (Finset.mem_powersetCard.mp (hUE hH.1)).2⟩
    calc (U.filter (fun H => H ⊆ V)).card
        ≤ (V.powersetCard 2).card := Finset.card_le_card hsub
      _ = V.card.choose 2 := Finset.card_powersetCard 2 V
      _ = 3 := by rw [htri.1]; decide
      _ = V.card := htri.1.symm

  let T := (partsV U).filter (triV U)
  let R := (partsV U).filter (fun V => ¬ triV U V)
  have hRne : R.Nonempty := by
    by_contra hRe
    rw [Finset.not_nonempty_iff_eq_empty] at hRe
    have hparts_eq : partsV U = T := by
      ext V; simp only [T, Finset.mem_filter]
      exact ⟨fun hV => ⟨hV, by by_contra hnt; exact Finset.notMem_empty V (hRe ▸ Finset.mem_filter.mpr ⟨hV, hnt⟩)⟩, And.left⟩
    have hTle : T.card ≤ 1 := hU.1
    have hKle : K ≤ 3 := by
      rw [hK_sum, hparts_eq]
      calc T.sum Finset.card ≤ T.sum (fun _ => 3) := Finset.sum_le_sum (fun V hV => le_of_eq (Finset.mem_filter.mp hV).2.1)
        _ = T.card * 3 := by simp
        _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 hTle
        _ = 3 := by norm_num
    omega
  have hdisjTR : Disjoint T R := by
    rw [Finset.disjoint_left]; intro V h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunionTR : T ∪ R = partsV U := by
    ext V; simp only [T, R, Finset.mem_union, Finset.mem_filter]; by_cases h : triV U V <;> simp [h]
  rw [hU_sum, ← hunionTR, Finset.sum_union hdisjTR]
  have hK_split : K = T.sum Finset.card + R.sum Finset.card := by
    calc
      K = (partsV U).sum Finset.card := hK_sum
      _ = T.sum Finset.card + R.sum Finset.card := by
        rw [← hunionTR, Finset.sum_union hdisjTR]
  have hT_sum : T.sum (fun V => (U.filter (fun H => H ⊆ V)).card) ≤ T.sum Finset.card :=
    Finset.sum_le_sum (fun V hV => htri_le V (Finset.mem_filter.mp hV).1 (Finset.mem_filter.mp hV).2)
  have hR_sum : R.sum (fun V => (U.filter (fun H => H ⊆ V)).card) + R.card ≤ R.sum Finset.card := by
    have h1 : R.sum (fun V => (U.filter (fun H => H ⊆ V)).card + 1) ≤ R.sum Finset.card := by
      apply Finset.sum_le_sum
      intro V hV
      have hV' := (Finset.mem_filter.mp hV).1
      have hnt := (Finset.mem_filter.mp hV).2
      have hst : starV U V := (hU.2 V hV').resolve_left hnt
      have hle := hstar_le V hV' hst
      have hpos : 1 ≤ V.card := by
        obtain ⟨c, hcV, _⟩ := hst; exact Finset.card_pos.mpr ⟨c, hcV⟩
      omega
    rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
  have hRpos : 1 ≤ R.card := Finset.card_pos.mpr hRne
  omega

lemma exists_star_shapesV (hK : 1 ≤ K) :
    ∃ U ⊆ Eset K, U.card = K - 1 ∧ shapesV U := by
  classical
  let c0 : Fin K := ⟨0, hK⟩
  let U : Finset (Finset (Fin K)) := (Finset.univ.erase c0).image (fun v => ({c0, v} : Finset (Fin K)))
  have hUE : U ⊆ Eset K := by
    intro H hH
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hH
    exact mem_Eset_pair (Ne.symm (Finset.mem_erase.mp hv).1)
  have hUcard : U.card = K - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin]
    · intro v1 hv1 v2 hv2 heq
      have h1 := (Finset.mem_erase.mp hv1).1
      have h2 := (Finset.mem_erase.mp hv2).1
      rw [pair_eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd rfl h2
  have hparts : partsV U = {Finset.univ} := by
    have hall : ∀ i j : Fin K, Relation.EqvGen (fun u v : Fin K => {u, v} ∈ U) i j := by
      have hc : ∀ v : Fin K, Relation.EqvGen (fun u w : Fin K => {u, w} ∈ U) c0 v := by
        intro v
        by_cases hv : v = c0
        · subst hv; exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel c0 v (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩))
      intro i j
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hc i)) (hc j)
    ext V; simp only [partsV, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; ext j; simp [hall i j]
    · rintro rfl; refine ⟨c0, ?_⟩; ext j; simp [hall c0 j]
  refine ⟨U, hUE, hUcard, ?_, ?_⟩
  · rw [hparts]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro V hV
    rw [hparts, Finset.mem_singleton] at hV; subst hV
    right
    refine ⟨c0, Finset.mem_univ c0, ?_⟩
    intro H hHU _
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hHU
    exact Finset.mem_insert_self c0 {v}

end GraphKernel

section Main

open Classical

set_option maxHeartbeats 3200000 in
theorem main_proof (n : ℕ) (b : Fin n) (row : Fin (2 ^ (n - 1)) ≃ {x : W n // b ∉ x})
    (k : ℕ) (hk : 2 ≤ k)
    (hP : 8 * ((Eset (2 * k + 1)).card - (2 * k + 1)) ≤ 2 ^ (n - 1)) :
    let K := 2 * k + 1
    let E := Eset K
    let before := fun (F G : Fin (2 ^ (n - 1)) → Finset (Fin K)) =>
      ∀ H : Finset (Fin K), H.card < 2 → scoreV b row F H = scoreV b row G H
    let agrees := fun (F G : Fin (2 ^ (n - 1)) → Finset (Fin K)) (Q : Finset (Finset (Fin K))) =>
      ∀ H ∈ Q, scoreV b row F H = scoreV b row G H
    let exact := fun Q => ∀ A F G, bankV (k := k) A F → bankV (k := k) A G → before F G →
      agrees F G Q → agrees F G E
    let flagged := fun Q : Finset (Finset (Fin K)) =>
      ∀ Z ⊆ Q, Z.card ≤ 1 → exact (Q \ Z)
    let noisy := fun Q : Finset (Finset (Fin K)) =>
      ∀ A F G, bankV (k := k) A F → bankV (k := k) A G → before F G →
        ∀ y : Finset (Fin K) → ℕ,
          (Q.filter (fun H => scoreV b row F H ≠ y H)).card ≤ 1 →
          (Q.filter (fun H => scoreV b row G H ≠ y H)).card ≤ 1 → agrees F G E
    (∀ Q ⊆ E, (flagged Q ↔ shapesV (E \ Q)) ∧ (noisy Q ↔ (E \ Q).card ≤ 1)) ∧
    (∀ t : ℕ, (∃ Q ⊆ E, Q.card ≤ t ∧ flagged Q) ↔ E.card - K + 1 ≤ t) := by
  intro K E before agrees exact flagged noisy
  have hK5 : 5 ≤ K := by dsimp [K]; omega
  have hEcard : E.card = K * (K - 1) / 2 := by
    simp only [E, Eset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hm_ge : K ≤ E.card - K := by
    rw [hEcard]
    have hmul : 2 * (2 * K) ≤ K * (K - 1) := by
      calc
        2 * (2 * K) = K * 4 := by ring
        _ ≤ K * (K - 1) := Nat.mul_le_mul_left K (by omega)
    have hdiv : 2 * K ≤ K * (K - 1) / 2 :=
      (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm 2 (2 * K)] using hmul)
    omega
  change 8 * (E.card - K) ≤ 2 ^ (n - 1) at hP
  have hP6 : 6 ≤ 2 ^ (n - 1) := by omega
  have hP2 : 2 ≤ 2 ^ (n - 1) := by omega

  have hbefore_iff : ∀ A F G, bankV (k := k) A F → bankV (k := k) A G →
      (before F G ↔ ∀ u : Fin K, degF F u = degF G u) := by
    intro A F G hF hG
    constructor
    · intro hb u
      have h1 := scoreV_singleton b row hF (by omega) u
      have h2 := scoreV_singleton b row hG (by omega) u
      have hsc := hb {u} (by simp)
      omega
    · intro hdeg H hH
      have hcases : H.card = 0 ∨ H.card = 1 := by omega
      rcases hcases with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, scoreV_empty b row hF, scoreV_empty b row hG]
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
        have h1' := scoreV_singleton b row hF (by omega) u
        have h2' := scoreV_singleton b row hG (by omega) u
        have hd := hdeg u
        omega

  have hscore_pair_iff : ∀ A F G, bankV (k := k) A F → bankV (k := k) A G →
      ∀ u v : Fin K, u ≠ v →
        (scoreV b row F {u, v} = scoreV b row G {u, v} ↔ codegF F u v = codegF G u v) := by
    intro A F G hF hG u v huv
    have h1 := scoreV_pair b row hF hk huv
    have h2 := scoreV_pair b row hG hk huv
    omega

  have hdelta_ker : ∀ A F G, bankV (k := k) A F → bankV (k := k) A G → before F G →
      let δ : Finset (Fin K) → ℤ := fun H =>
        if h : H.card = 2 then
          let uv := Finset.card_eq_two.mp h
          (codegF F uv.choose uv.choose_spec.choose : ℤ) - (codegF G uv.choose uv.choose_spec.choose : ℤ)
        else 0
      (∀ u v : Fin K, u ≠ v → δ {u, v} = (codegF F u v : ℤ) - (codegF G u v : ℤ)) ∧
      (∀ u : Fin K, (Finset.univ.filter (fun v => v ≠ u)).sum (fun v => δ {u, v}) = 0) := by
    intro A F G hF hG hb
    have hdeg := (hbefore_iff A F G hF hG).mp hb
    have hcodeg_symm : ∀ (fn : Fin (2 ^ (n - 1)) → Finset (Fin K)) (u v : Fin K), codegF fn u v = codegF fn v u := by
      intro fn u v; unfold codegF; congr 1; ext j; simp [and_comm]
    let δ : Finset (Fin K) → ℤ := fun H =>
      if h : H.card = 2 then
        let uv := Finset.card_eq_two.mp h
        (codegF F uv.choose uv.choose_spec.choose : ℤ) - (codegF G uv.choose uv.choose_spec.choose : ℤ)
      else 0
    have hval : ∀ u v : Fin K, u ≠ v → δ {u, v} = (codegF F u v : ℤ) - (codegF G u v : ℤ) := by
      intro u v huv
      have h2 : ({u, v} : Finset (Fin K)).card = 2 := Finset.card_pair huv
      simp only [δ, dif_pos h2]
      have hspec := (Finset.card_eq_two.mp h2).choose_spec.choose_spec.2
      rw [pair_eq_iff] at hspec
      rcases hspec with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact congrArg₂ (fun x y => (codegF F x y : ℤ) - (codegF G x y : ℤ)) h1.symm h2'.symm
      · calc
          _ = (codegF F v u : ℤ) - (codegF G v u : ℤ) :=
            congrArg₂ (fun x y => (codegF F x y : ℤ) - (codegF G x y : ℤ)) h2'.symm h1.symm
          _ = _ := by rw [hcodeg_symm F v u, hcodeg_symm G v u]
    refine ⟨hval, ?_⟩
    intro u
    have hsum : (Finset.univ.filter (fun v : Fin K => v ≠ u)).sum (fun v => δ {u, v}) =
        ((Finset.univ.filter (fun v : Fin K => v ≠ u)).sum (fun v => codegF F u v) : ℤ) -
        ((Finset.univ.filter (fun v : Fin K => v ≠ u)).sum (fun v => codegF G u v) : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      exact hval u v (Finset.mem_filter.mp hv).2.symm
    rw [hsum, ← Nat.cast_sum, ← Nat.cast_sum, sum_codegF hF u, sum_codegF hG u, hdeg u, sub_self]

  have hpart1 : ∀ Q ⊆ E, (flagged Q ↔ shapesV (E \ Q)) ∧ (noisy Q ↔ (E \ Q).card ≤ 1) := by
    intro Q hQE
    set U := E \ Q
    have hUE : U ⊆ E := Finset.sdiff_subset
    constructor
    ·
      constructor
      · intro hflag
        by_contra hnot
        simp only [shapesV, not_and_or, not_le, not_forall] at hnot
        rcases hnot with h2tri | ⟨V, hV, hnot_or⟩
        ·
          have hcard2 : 2 ≤ ((partsV U).filter (triV U)).card := by omega
          obtain ⟨V1, hV1, V2, hV2, hV12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((partsV U).filter (triV U)).card)
          have hV1p := (Finset.mem_filter.mp hV1).1
          have hV1t := (Finset.mem_filter.mp hV1).2
          have hV2p := (Finset.mem_filter.mp hV2).1
          have hV2t := (Finset.mem_filter.mp hV2).2
          have hdisj := partsV_disjoint hV1p hV2p hV12
          obtain ⟨a, b', c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hV1t.1
          obtain ⟨d, e, f, hde, hdf, hef, rfl⟩ := Finset.card_eq_three.mp hV2t.1
          have hne_cross : ∀ x ∈ ({a, b', c} : Finset (Fin K)), ∀ y ∈ ({d, e, f} : Finset (Fin K)), x ≠ y := by
            intro x hx y hy heq; exact Finset.disjoint_left.mp hdisj hx (heq ▸ hy)
          have hcd : c ≠ d := hne_cross c (by simp) d (by simp)
          have hcd_notU : ({c, d} : Finset (Fin K)) ∉ U := fun h =>
            Finset.disjoint_left.mp hdisj (partsV_edge_subset hV1p h (by simp)) (by simp)
          have hcdQ : ({c, d} : Finset (Fin K)) ∈ Q := by
            by_contra hnotQ; exact hcd_notU (Finset.mem_sdiff.mpr ⟨mem_Eset_pair hcd, hnotQ⟩)
          let cs : List (Fin K × Fin K × Fin K × Fin K) := [(b', c, d, f), (a, c, d, e), (f, b', a, e)]
          have hdist_cs : ∀ q ∈ cs, Distinct4 q.1 q.2.1 q.2.2.1 q.2.2.2 := by
            intro q hq; simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hq
            have had := hne_cross a (by simp) d (by simp)
            have hae := hne_cross a (by simp) e (by simp)
            have haf := hne_cross a (by simp) f (by simp)
            have hbd := hne_cross b' (by simp) d (by simp)
            have hbe := hne_cross b' (by simp) e (by simp)
            have hbf := hne_cross b' (by simp) f (by simp)
            have hce := hne_cross c (by simp) e (by simp)
            have hcf := hne_cross c (by simp) f (by simp)
            rcases hq with rfl | rfl | rfl <;>
              exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
          obtain ⟨A, F, G, hF, hG, hdeg, hcodeg⟩ := realize_cyc4_list (n := n) hk cs hdist_cs (by simp [cs]; omega)
          have hbFG : before F G := (hbefore_iff A F G hF hG).mpr hdeg
          have hagree : agrees F G (Q \ {{c, d}}) := by
            intro H hH
            have hHE : H ∈ E := hQE (Finset.mem_sdiff.mp hH).1
            have hHnotU : H ∉ U := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hH).1
            have hHne_cd : H ≠ {c, d} := by
              intro heq; exact (Finset.mem_sdiff.mp hH).2 (by simp [heq])
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hHE).2
            rw [hscore_pair_iff A F G hF hG u v huv]
            have hdiff := hcodeg u v huv
            have hzero : (cs.map (fun q => cyc4 q.1 q.2.1 q.2.2.1 q.2.2.2 {u, v})).sum = 0 := by

              have hne1 : ({u, v} : Finset (Fin K)) ≠ {b', c} := fun h => hHnotU (h ▸ hV1t.2 _ (mem_Eset_pair hbc) (by intro z hz; simp at hz ⊢; tauto))
              have hne2 : ({u, v} : Finset (Fin K)) ≠ {a, c} := fun h => hHnotU (h ▸ hV1t.2 _ (mem_Eset_pair hac) (by intro z hz; simp at hz ⊢; tauto))
              have hne3 : ({u, v} : Finset (Fin K)) ≠ {b', a} := fun h => hHnotU (h ▸ hV1t.2 _ (mem_Eset_pair hab.symm) (by intro z hz; simp at hz ⊢; tauto))
              have hne4 : ({u, v} : Finset (Fin K)) ≠ {d, f} := fun h => hHnotU (h ▸ hV2t.2 _ (mem_Eset_pair hdf) (by intro z hz; simp at hz ⊢; tauto))
              have hne5 : ({u, v} : Finset (Fin K)) ≠ {d, e} := fun h => hHnotU (h ▸ hV2t.2 _ (mem_Eset_pair hde) (by intro z hz; simp at hz ⊢; tauto))
              have hne6 : ({u, v} : Finset (Fin K)) ≠ {e, f} := fun h => hHnotU (h ▸ hV2t.2 _ (mem_Eset_pair hef) (by intro z hz; simp at hz ⊢; tauto))
              have hne7 : ({u, v} : Finset (Fin K)) ≠ {f, e} := fun h => hne6 (h.trans (Finset.pair_comm f e))
              simp only [cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4,
                hne1, hne2, hne3, hne4, hne5, hne6, hne7, hHne_cd, ite_false, Finset.pair_comm e a]
              ring
            rw [hzero] at hdiff
            omega
          have hall := hflag {{c, d}} (Finset.singleton_subset_iff.mpr hcdQ) (by simp) A F G hF hG hbFG hagree
          have hcd_eq := (hscore_pair_iff A F G hF hG c d hcd).mp (hall {c, d} (mem_Eset_pair hcd))
          have hdiff := hcodeg c d hcd
          have hne_all : ∀ x y : Fin K, x ≠ y → ({c, d} : Finset (Fin K)) = {x, y} → (c = x ∧ d = y) ∨ (c = y ∧ d = x) :=
            fun _ _ _ h => pair_eq_iff.mp h
          have had := hne_cross a (by simp) d (by simp)
          have hae := hne_cross a (by simp) e (by simp)
          have haf := hne_cross a (by simp) f (by simp)
          have hbd := hne_cross b' (by simp) d (by simp)
          have hbe := hne_cross b' (by simp) e (by simp)
          have hbf := hne_cross b' (by simp) f (by simp)
          have hce := hne_cross c (by simp) e (by simp)
          have hcf := hne_cross c (by simp) f (by simp)
          have hval_cd : (cs.map (fun q => cyc4 q.1 q.2.1 q.2.2.1 q.2.2.2 {c, d})).sum = -2 := by
            simp only [cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4, pair_eq_iff]
            simp [hab, hac, hbc, hde, hdf, hef, hcd, had, hae, haf, hbd, hbe, hbf, hce, hcf,
              hab.symm, hac.symm, hbc.symm, hde.symm, hdf.symm, hef.symm, hcd.symm,
              had.symm, hae.symm, haf.symm, hbd.symm, hbe.symm, hbf.symm, hce.symm, hcf.symm]
          rw [hval_cd] at hdiff
          omega
        ·
          rw [not_or] at hnot_or
          obtain ⟨a, b', c, d, hd4, habU, hbcU, hcdU⟩ := exists_P4_of_not_tri_not_star hUE hV hnot_or.1 hnot_or.2
          obtain ⟨A, F, G, hF, hG, hdeg, hcodeg⟩ := realize_cyc4_list (n := n) hk [(a, b', c, d)]
            (by intro q hq; simp at hq; subst hq; exact hd4) (by simp; omega)
          have hbFG : before F G := (hbefore_iff A F G hF hG).mpr hdeg
          let Z : Finset (Finset (Fin K)) := if ({d, a} : Finset (Fin K)) ∈ Q then {{d, a}} else ∅
          have hZQ : Z ⊆ Q := by dsimp [Z]; split_ifs with h <;> simp [h]
          have hZcard : Z.card ≤ 1 := by dsimp [Z]; split_ifs <;> simp
          have hagree : agrees F G (Q \ Z) := by
            intro H hH
            have hHQ : H ∈ Q := (Finset.mem_sdiff.mp hH).1
            have hHE : H ∈ E := hQE hHQ
            have hHnotU : H ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hHQ
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hHE).2
            rw [hscore_pair_iff A F G hF hG u v huv]
            have hdiff := hcodeg u v huv
            have hne1 : ({u, v} : Finset (Fin K)) ≠ {a, b'} := fun h => hHnotU (h ▸ habU)
            have hne2 : ({u, v} : Finset (Fin K)) ≠ {b', c} := fun h => hHnotU (h ▸ hbcU)
            have hne3 : ({u, v} : Finset (Fin K)) ≠ {c, d} := fun h => hHnotU (h ▸ hcdU)
            have hne4 : ({u, v} : Finset (Fin K)) ≠ {d, a} := by
              intro h; rw [h] at hH hHQ
              have := (Finset.mem_sdiff.mp hH).2
              simp [Z, hHQ] at this
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4,
              hne1, hne2, hne3, hne4, ite_false] at hdiff
            omega
          have hall := hflag Z hZQ hZcard A F G hF hG hbFG hagree
          have hab_eq := (hscore_pair_iff A F G hF hG a b' hd4.1).mp (hall {a, b'} (mem_Eset_pair hd4.1))
          have hdiff := hcodeg a b' hd4.1
          rcases hd4 with ⟨h12, h13, h14, h23, h24, h34⟩
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4, pair_eq_iff] at hdiff
          simp [h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hdiff
          omega
      ·
        intro hshapes Z hZQ hZcard A F G hF hG hbFG hagree
        obtain ⟨hval, hker⟩ := hdelta_ker A F G hF hG hbFG
        let δ : Finset (Fin K) → ℤ := fun H =>
          if h : H.card = 2 then
            let uv := Finset.card_eq_two.mp h
            (codegF F uv.choose uv.choose_spec.choose : ℤ) - (codegF G uv.choose uv.choose_spec.choose : ℤ)
          else 0
        change ∀ u v : Fin K, u ≠ v → δ {u, v} = (codegF F u v : ℤ) - (codegF G u v : ℤ) at hval
        have he0_ex : ∃ e0 : Finset (Fin K), ∀ H ∈ Z, H = e0 := by
          have hcases : Z.card = 0 ∨ Z.card = 1 := by omega
          rcases hcases with h0 | h1
          · exact ⟨∅, fun H hH => absurd (Finset.card_eq_zero.mp h0 ▸ hH) (Finset.notMem_empty H)⟩
          · obtain ⟨e0, rfl⟩ := Finset.card_eq_one.mp h1
            exact ⟨e0, fun H hH => Finset.mem_singleton.mp hH⟩
        obtain ⟨e0, he0⟩ := he0_ex
        have hsupp : ∀ u v : Fin K, u ≠ v → δ {u, v} ≠ 0 → {u, v} ∈ U ∨ {u, v} = e0 := by
          intro u v huv hne
          by_cases hQ : ({u, v} : Finset (Fin K)) ∈ Q
          · right
            by_contra hne0
            have hnotZ : ({u, v} : Finset (Fin K)) ∉ Z := fun h => hne0 (he0 _ h)
            have heq := (hscore_pair_iff A F G hF hG u v huv).mp (hagree {u, v} (Finset.mem_sdiff.mpr ⟨hQ, hnotZ⟩))
            rw [hval u v huv] at hne
            omega
          · left; exact Finset.mem_sdiff.mpr ⟨mem_Eset_pair huv, hQ⟩
        have hzero := ker_zero_of_shapes_insert hshapes e0 δ hker hsupp
        intro H hHE
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hHE).2
        rw [hscore_pair_iff A F G hF hG u v huv]
        have h0 := hzero u v huv
        rw [hval u v huv] at h0
        omega
    ·
      constructor
      · intro hnoisy
        by_contra hgt
        have h2 : 1 < U.card := by omega
        obtain ⟨e1, he1U, e2, he2U, he12⟩ := Finset.one_lt_card.mp h2
        obtain ⟨a, b', hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hUE he1U)).2
        obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp (hUE he2U)).2

        have hcyc : ∃ p q r s : Fin K, Distinct4 p q r s ∧
            ({a, b'} : Finset (Fin K)) ∈ ({({p, q} : Finset (Fin K)), {q, r}, {r, s}, {s, p}} : Finset _) ∧
            ({c, d} : Finset (Fin K)) ∈ ({({p, q} : Finset (Fin K)), {q, r}, {r, s}, {s, p}} : Finset _) := by
          by_cases hac : a = c
          · subst hac
            have hbd : b' ≠ d := fun h => he12 (by rw [h])
            have hex4 : ∃ w : Fin K, w ∉ ({a, b', d} : Finset (Fin K)) := by
              by_contra hall; push_neg at hall
              have hle : (Finset.univ : Finset (Fin K)).card ≤ ({a, b', d} : Finset (Fin K)).card :=
                Finset.card_le_card (fun x _ => hall x)
              have h3 : ({a, b', d} : Finset (Fin K)).card ≤ 3 := by
                calc ({a, b', d} : Finset (Fin K)).card ≤ ({b', d} : Finset (Fin K)).card + 1 := Finset.card_insert_le _ _
                  _ ≤ ({d} : Finset (Fin K)).card + 2 := by have := Finset.card_insert_le b' {d}; omega
                  _ = 3 := by simp
              rw [Finset.card_univ, Fintype.card_fin] at hle; omega
            obtain ⟨w, hw⟩ := hex4
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact ⟨b', a, d, w, ⟨hab.symm, hbd, (Ne.symm hw.2.1), hcd, (Ne.symm hw.1), (Ne.symm hw.2.2)⟩,
              by simp [Finset.pair_comm], by simp⟩
          · by_cases had : a = d
            · subst had
              have hbc : b' ≠ c := fun h => he12 (by rw [h, Finset.pair_comm])
              have hex4 : ∃ w : Fin K, w ∉ ({a, b', c} : Finset (Fin K)) := by
                by_contra hall; push_neg at hall
                have hle : (Finset.univ : Finset (Fin K)).card ≤ ({a, b', c} : Finset (Fin K)).card :=
                  Finset.card_le_card (fun x _ => hall x)
                have h3 : ({a, b', c} : Finset (Fin K)).card ≤ 3 := by
                  calc ({a, b', c} : Finset (Fin K)).card ≤ ({b', c} : Finset (Fin K)).card + 1 := Finset.card_insert_le _ _
                    _ ≤ ({c} : Finset (Fin K)).card + 2 := by have := Finset.card_insert_le b' {c}; omega
                    _ = 3 := by simp
                rw [Finset.card_univ, Fintype.card_fin] at hle; omega
              obtain ⟨w, hw⟩ := hex4
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
              exact ⟨b', a, c, w, ⟨hab.symm, hbc, (Ne.symm hw.2.1), hcd.symm, (Ne.symm hw.1), (Ne.symm hw.2.2)⟩,
                by simp [Finset.pair_comm], by simp [Finset.pair_comm]⟩
            · by_cases hbc : b' = c
              · subst hbc
                have hex4 : ∃ w : Fin K, w ∉ ({a, b', d} : Finset (Fin K)) := by
                  by_contra hall; push_neg at hall
                  have hle : (Finset.univ : Finset (Fin K)).card ≤ ({a, b', d} : Finset (Fin K)).card :=
                    Finset.card_le_card (fun x _ => hall x)
                  have h3 : ({a, b', d} : Finset (Fin K)).card ≤ 3 := by
                    calc ({a, b', d} : Finset (Fin K)).card ≤ ({b', d} : Finset (Fin K)).card + 1 := Finset.card_insert_le _ _
                      _ ≤ ({d} : Finset (Fin K)).card + 2 := by have := Finset.card_insert_le b' {d}; omega
                      _ = 3 := by simp
                  rw [Finset.card_univ, Fintype.card_fin] at hle; omega
                obtain ⟨w, hw⟩ := hex4
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
                exact ⟨a, b', d, w, ⟨hab, had, (Ne.symm hw.1), hcd, (Ne.symm hw.2.1), (Ne.symm hw.2.2)⟩,
                  by simp, by simp⟩
              · by_cases hbd : b' = d
                · subst hbd
                  have hex4 : ∃ w : Fin K, w ∉ ({a, b', c} : Finset (Fin K)) := by
                    by_contra hall; push_neg at hall
                    have hle : (Finset.univ : Finset (Fin K)).card ≤ ({a, b', c} : Finset (Fin K)).card :=
                      Finset.card_le_card (fun x _ => hall x)
                    have h3 : ({a, b', c} : Finset (Fin K)).card ≤ 3 := by
                      calc ({a, b', c} : Finset (Fin K)).card ≤ ({b', c} : Finset (Fin K)).card + 1 := Finset.card_insert_le _ _
                        _ ≤ ({c} : Finset (Fin K)).card + 2 := by have := Finset.card_insert_le b' {c}; omega
                        _ = 3 := by simp
                    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
                  obtain ⟨w, hw⟩ := hex4
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
                  exact ⟨a, b', c, w, ⟨hab, hac, (Ne.symm hw.1), hcd.symm, (Ne.symm hw.2.1), (Ne.symm hw.2.2)⟩,
                    by simp, by simp [Finset.pair_comm]⟩
                · exact ⟨a, b', c, d, ⟨hab, hac, had, hbc, hbd, hcd⟩, by simp, by simp⟩
        obtain ⟨p, q, r, s, hd4, he1_in, he2_in⟩ := hcyc
        obtain ⟨A, F, G, hF, hG, hdeg, hcodeg⟩ := realize_cyc4_list (n := n) hk [(p, q, r, s)]
          (by intro t ht; simp at ht; subst ht; exact hd4) (by simp; omega)
        have hbFG : before F G := (hbefore_iff A F G hF hG).mpr hdeg

        let C4 : Finset (Finset (Fin K)) := {{p, q}, {q, r}, {r, s}, {s, p}}
        have hdiff_sub : Q.filter (fun H => scoreV b row F H ≠ scoreV b row G H) ⊆ C4 \ {{a, b'}, {c, d}} := by
          intro H hH
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hH ⊢
          have hHE := hQE hH.1
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hHE).2
          have hne_co : codegF F u v ≠ codegF G u v := fun h => hH.2 ((hscore_pair_iff A F G hF hG u v huv).mpr h)
          have hdiff := hcodeg u v huv
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4] at hdiff
          refine ⟨?_, fun h => (Finset.mem_sdiff.mp he1U).2 (h ▸ hH.1), fun h => (Finset.mem_sdiff.mp he2U).2 (h ▸ hH.1)⟩
          by_contra hnotC4
          simp only [C4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotC4
          simp [hnotC4.1, hnotC4.2.1, hnotC4.2.2.1, hnotC4.2.2.2] at hdiff
          omega
        have hC4_card : (C4 \ {{a, b'}, {c, d}}).card ≤ 2 := by
          have hsub : ({{a, b'}, {c, d}} : Finset _) ⊆ C4 := by
            intro H hH; simp at hH; rcases hH with rfl | rfl <;> assumption
          have hC4_le : C4.card ≤ 4 := by
            dsimp [C4]
            calc ({({p, q} : Finset (Fin K)), {q, r}, {r, s}, {s, p}} : Finset _).card
                ≤ ({({q, r} : Finset (Fin K)), {r, s}, {s, p}} : Finset _).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({({r, s} : Finset (Fin K)), {s, p}} : Finset _).card + 2 := by have := Finset.card_insert_le ({q, r} : Finset (Fin K)) {{r, s}, {s, p}}; omega
              _ ≤ ({({s, p} : Finset (Fin K))} : Finset _).card + 3 := by have := Finset.card_insert_le ({r, s} : Finset (Fin K)) {{s, p}}; omega
              _ = 4 := by simp
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair he12]; omega
        let Dset := Q.filter (fun H => scoreV b row F H ≠ scoreV b row G H)
        have hDle2 : Dset.card ≤ 2 := (Finset.card_le_card hdiff_sub).trans hC4_card

        have hex_y : ∃ y : Finset (Fin K) → ℕ,
            (Q.filter (fun H => scoreV b row F H ≠ y H)).card ≤ 1 ∧
            (Q.filter (fun H => scoreV b row G H ≠ y H)).card ≤ 1 := by
          by_cases hDne : Dset.Nonempty
          · obtain ⟨H1, hH1⟩ := hDne
            let y : Finset (Fin K) → ℕ := fun H => if H = H1 then scoreV b row F H else scoreV b row G H
            refine ⟨y, ?_, ?_⟩
            · have hsubF : Q.filter (fun H => scoreV b row F H ≠ y H) ⊆ Dset.erase H1 := by
                intro H hH
                simp only [Finset.mem_filter, Finset.mem_erase, Dset, y] at hH ⊢
                by_cases h1 : H = H1
                · simp [h1] at hH
                · simp only [h1, ite_false] at hH; exact ⟨h1, hH.1, hH.2⟩
              have := Finset.card_le_card hsubF
              rw [Finset.card_erase_of_mem hH1] at this; omega
            · have hsubG : Q.filter (fun H => scoreV b row G H ≠ y H) ⊆ {H1} := by
                intro H hH
                simp only [Finset.mem_filter, Finset.mem_singleton, y] at hH ⊢
                by_contra h1; simp [h1] at hH
              exact (Finset.card_le_card hsubG).trans (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty] at hDne
            refine ⟨scoreV b row G, ?_, ?_⟩
            · change Dset.card ≤ 1; rw [hDne]; simp
            · simp
        obtain ⟨y, hyF, hyG⟩ := hex_y
        have hall := hnoisy A F G hF hG hbFG y hyF hyG
        have hpq_eq := (hscore_pair_iff A F G hF hG p q hd4.1).mp (hall {p, q} (mem_Eset_pair hd4.1))
        have hdiff := hcodeg p q hd4.1
        rcases hd4 with ⟨h12, h13, h14, h23, h24, h34⟩
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, cyc4, pair_eq_iff] at hdiff
        simp [h12, h13, h14, h23, h24, h34, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hdiff
        omega
      ·
        intro hUle A F G hF hG hbFG y hyF hyG
        by_contra hnot_ag
        simp only [agrees, not_forall] at hnot_ag
        obtain ⟨H0, hH0E, hH0ne⟩ := hnot_ag
        obtain ⟨hval, hker⟩ := hdelta_ker A F G hF hG hbFG
        let δ : Finset (Fin K) → ℤ := fun H =>
          if h : H.card = 2 then
            let uv := Finset.card_eq_two.mp h
            (codegF F uv.choose uv.choose_spec.choose : ℤ) - (codegF G uv.choose uv.choose_spec.choose : ℤ)
          else 0
        change ∀ u v : Fin K, u ≠ v → δ {u, v} = (codegF F u v : ℤ) - (codegF G u v : ℤ) at hval
        have hne : ∃ H ∈ E, δ H ≠ 0 := by
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hH0E).2
          refine ⟨{u, v}, hH0E, ?_⟩
          rw [hval u v huv]
          intro h0; exact hH0ne ((hscore_pair_iff A F G hF hG u v huv).mpr (by omega))
        have h4 := card_supp_ge_four hker hne

        have hsub : E.filter (fun H => δ H ≠ 0) ⊆
            U ∪ Q.filter (fun H => scoreV b row F H ≠ y H) ∪ Q.filter (fun H => scoreV b row G H ≠ y H) := by
          intro H hH
          simp only [Finset.mem_filter, Finset.mem_union] at hH ⊢
          by_cases hHQ : H ∈ Q
          · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hH.1).2
            have hne_sc : scoreV b row F {u, v} ≠ scoreV b row G {u, v} := by
              intro h; rw [hscore_pair_iff A F G hF hG u v huv] at h
              rw [hval u v huv] at hH; omega
            by_cases hFy : scoreV b row F {u, v} = y {u, v}
            · right; exact ⟨hHQ, fun hGy => hne_sc (hFy.trans hGy.symm)⟩
            · left; right; exact ⟨hHQ, hFy⟩
          · left; left; exact Finset.mem_sdiff.mpr ⟨hH.1, hHQ⟩
        have hcard_le : (E.filter (fun H => δ H ≠ 0)).card ≤
            U.card + (Q.filter (fun H => scoreV b row F H ≠ y H)).card +
            (Q.filter (fun H => scoreV b row G H ≠ y H)).card := by
          calc (E.filter (fun H => δ H ≠ 0)).card
              ≤ (U ∪ Q.filter (fun H => scoreV b row F H ≠ y H) ∪ Q.filter (fun H => scoreV b row G H ≠ y H)).card :=
                Finset.card_le_card hsub
            _ ≤ (U ∪ Q.filter (fun H => scoreV b row F H ≠ y H)).card + (Q.filter (fun H => scoreV b row G H ≠ y H)).card :=
                Finset.card_union_le _ _
            _ ≤ U.card + (Q.filter (fun H => scoreV b row F H ≠ y H)).card + (Q.filter (fun H => scoreV b row G H ≠ y H)).card := by
                have := Finset.card_union_le U (Q.filter (fun H => scoreV b row F H ≠ y H)); omega
        simp only [E] at *
        omega
  refine ⟨hpart1, ?_⟩

  intro t
  constructor
  · rintro ⟨Q, hQE, hQt, hflag⟩
    have hshapes : shapesV (E \ Q) := (hpart1 Q hQE).1.mp hflag
    have hUle : (E \ Q).card ≤ K - 1 := card_le_of_shapesV hK5 Finset.sdiff_subset hshapes
    rw [Finset.card_sdiff_of_subset hQE] at hUle
    omega
  · intro ht
    obtain ⟨U, hUE, hUcard, hshapes⟩ := exists_star_shapesV (K := K) (by omega)
    refine ⟨E \ U, Finset.sdiff_subset, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset hUE, hUcard]
      change E.card - (K - 1) ≤ t
      omega
    · rw [(hpart1 (E \ U) Finset.sdiff_subset).1]
      have hss : E \ (E \ U) = U := Finset.sdiff_sdiff_eq_self hUE
      rwa [hss]

end Main

section Transfer

lemma keeps_transfer {n : ℕ} (L1 L2 : W n → List (W n → Bool)) (N1 N2 : Finset (W n → Bool))
    (hL : L1 = L2) (hN : N1 = N2) (A : Finset (W n)) :
    (∀ (S : W n) (p : ℕ),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (L1 S).length C ∧
        C.output < (L1 S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ N1, ∃ j < (L1 S).length + C.size,
          ∀ x ∈ A, (C.wires ((L1 S).map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    (∀ (S : W n) (p : ℕ),
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (L2 S).length C ∧
        C.output < (L2 S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ N2, ∃ j < (L2 S).length + C.size,
          ∀ x ∈ A, (C.wires ((L2 S).map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) := by
  subst hL hN; rfl

lemma sdiff_cl {α : Type*} [DecidableEq α] (s t : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff α (fun a b => Classical.propDecidable (a = b))) s t = s \ t := by
  ext x; simp

lemma filter_cl {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    @Finset.filter α p (fun a => Classical.propDecidable (p a)) s = s.filter p := by
  ext x; simp

open Classical in
lemma score_transfer {n : ℕ} (b : Fin n) (row : Fin (2 ^ (n - 1)) ≃ {x : W n // b ∉ x}) {K : ℕ}
    (F : Fin (2 ^ (n - 1)) → Finset (Fin K)) (H : Finset (Fin K))
    (kp : Finset (W n) → Prop) (hkp : ∀ A, kp A ↔ keepsV n A)
    (w : W n → ℕ) (hw : w = wFun b row F H) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
     ((Finset.Icc 1 (K * 2 ^ (n - 1))).filter (fun d => ∀ lost : W n → ℕ, (∑ x, lost x) < d →
        kp (Finset.univ.filter (fun x => lost x < w x)))).card) = scoreV b row F H := by
  subst hw
  dsimp only [scoreV]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro d _
  dsimp only [validV]
  apply forall_congr'; intro lost
  apply imp_congr_right; intro _
  rw [hkp]
  apply Iff.of_eq
  congr 1
  ext x
  simp

end Transfer

end PEqualNP.Outside.L_meta_60460_aux

set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_meta_60460 : (∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k : Nat, 2 ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard 2
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < 2 → score F H = score G H
        let m := E.card-K
        let agrees := fun (F G : Fin P → Finset (Fin K)) (Q : Finset (Finset (Fin K))) =>
          ∀ H ∈ Q, score F H = score G H
        let parts := fun U : Finset (Finset (Fin K)) => Finset.univ.image (fun i : Fin K =>
          Finset.univ.filter (fun j : Fin K => Relation.EqvGen (fun u v : Fin K => {u,v} ∈ U) i j))
        let shapes := fun U : Finset (Finset (Fin K)) =>
          let tri := fun V : Finset (Fin K) => V.card = 3 ∧ ∀ H ∈ E, H ⊆ V → H ∈ U
          ((parts U).filter tri).card ≤ 1 ∧ ∀ V ∈ parts U,
            tri V ∨ ∃ c ∈ V, ∀ H ∈ U, H ⊆ V → c ∈ H
        let exact := fun Q => ∀ A F G, bank A F → bank A G → before F G →
          agrees F G Q → agrees F G E
        let flagged := fun Q : Finset (Finset (Fin K)) =>
          ∀ Z ⊆ Q, Z.card ≤ 1 → exact (Q \ Z)
        let noisy := fun Q : Finset (Finset (Fin K)) =>
          ∀ A F G, bank A F → bank A G → before F G → ∀ y : Finset (Fin K) → Nat,
            (Q.filter (fun H => score F H ≠ y H)).card ≤ 1 →
            (Q.filter (fun H => score G H ≠ y H)).card ≤ 1 → agrees F G E
        8*m ≤ P →
          (∀ Q ⊆ E, (flagged Q ↔ shapes (E \ Q)) ∧ (noisy Q ↔ (E \ Q).card ≤ 1)) ∧
          (∀ t : Nat, (∃ Q ⊆ E, Q.card ≤ t ∧ flagged Q) ↔ E.card-K+1 ≤ t)) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k hk K E bank score before m agrees parts
    shapes exact flagged noisy hP
  have hbit : bit = PEqualNP.Outside.L_meta_60460_aux.bitV (n := n) := by
    funext i x; simp [bit, PEqualNP.Outside.L_meta_60460_aux.bitV]
  have hneg : neg = PEqualNP.Outside.L_meta_60460_aux.negV (n := n) := by
    funext i x; simp only [neg, PEqualNP.Outside.L_meta_60460_aux.negV, hbit]
  have hkeeps : ∀ A, keeps A ↔ PEqualNP.Outside.L_meta_60460_aux.keepsV n A := by
    intro A
    dsimp only [keeps, PEqualNP.Outside.L_meta_60460_aux.keepsV]
    refine PEqualNP.Outside.L_meta_60460_aux.keeps_transfer _
      (fun S => (PEqualNP.Outside.L_meta_60460_aux.rawV n ∪
        S.image (PEqualNP.Outside.L_meta_60460_aux.negV (n := n))).toList) _
      (PEqualNP.Outside.L_meta_60460_aux.needV n) ?_ ?_ A
    · funext S
      congr 1
      ext g
      simp only [raw, PEqualNP.Outside.L_meta_60460_aux.rawV, hbit, hneg]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact Iff.rfl
    · simp only [need, PEqualNP.Outside.L_meta_60460_aux.needV, hneg]
      ext g
      simp
  have hscore : ∀ F H, score F H = PEqualNP.Outside.L_meta_60460_aux.scoreV b row F H := by
    intro F H
    refine PEqualNP.Outside.L_meta_60460_aux.score_transfer b row F H keeps hkeeps _ ?_
    funext x
    unfold PEqualNP.Outside.L_meta_60460_aux.wFun
    congr 1
    ext i
    simp [block, lo, hi, PEqualNP.Outside.L_meta_60460_aux.blockV,
      PEqualNP.Outside.L_meta_60460_aux.loV, PEqualNP.Outside.L_meta_60460_aux.hiV]
    try (intro _; apply Iff.of_eq; congr!)
  have hshapes : ∀ U, shapes U ↔ PEqualNP.Outside.L_meta_60460_aux.shapesV U := by
    intro U
    have hp : parts U = PEqualNP.Outside.L_meta_60460_aux.partsV U := by
      simp only [parts, PEqualNP.Outside.L_meta_60460_aux.partsV]
      ext V
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      apply exists_congr; intro i
      apply Iff.of_eq; congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Iff.of_eq; congr 1; funext u v; congr
      all_goals exact Subsingleton.elim _ _
    simp only [shapes, PEqualNP.Outside.L_meta_60460_aux.shapesV, hp,
      PEqualNP.Outside.L_meta_60460_aux.triV, PEqualNP.Outside.L_meta_60460_aux.starV]
    exact Iff.rfl
  have hmain := PEqualNP.Outside.L_meta_60460_aux.main_proof n b row k hk hP
  have hsc : score = fun F H => PEqualNP.Outside.L_meta_60460_aux.scoreV b row F H := by
    funext F H; exact hscore F H
  have hsh : shapes = PEqualNP.Outside.L_meta_60460_aux.shapesV := by
    funext U; exact propext (hshapes U)
  clear_value score shapes
  subst hsc hsh
  dsimp only at hmain
  simp only [noisy, flagged, exact, agrees, before, E, K, bank,
    PEqualNP.Outside.L_meta_60460_aux.sdiff_cl, PEqualNP.Outside.L_meta_60460_aux.filter_cl]
  exact hmain
