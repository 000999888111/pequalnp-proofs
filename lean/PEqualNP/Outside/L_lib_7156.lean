import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7156_aux

def M : Nat := (2741427178 : Nat) + (2257252413 : Nat) * 4294967296

def pt (n : Nat) : Fin 6 → Bool := fun i => n.testBit i

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def Cov (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem code_pt : ∀ n : Fin 64, code (pt n) = n := by decide

theorem cov_span2 {c : Fin 6 → Fin 3} {a b z : Fin 6 → Bool} (ha : Cov c a) (hb : Cov c b)
    (hz : ∀ i, z i = a i ∨ z i = b i) : Cov c z := by
  intro i
  rcases hz i with h | h
  · rw [h]; exact ha i
  · rw [h]; exact hb i

theorem cov_span3 {c : Fin 6 → Fin 3} {a b d z : Fin 6 → Bool} (ha : Cov c a) (hb : Cov c b)
    (hd : Cov c d) (hz : ∀ i, z i = a i ∨ z i = b i ∨ z i = d i) : Cov c z := by
  intro i
  rcases hz i with h | h | h
  · rw [h]; exact ha i
  · rw [h]; exact hb i
  · rw [h]; exact hd i

def Fv : Fin 13 → Fin 64 := ![5, 6, 11, 12, 18, 24, 29, 32, 35, 47, 49, 55, 58]

def okP (a b : Fin 64) : Prop :=
  ∀ z : Fin 64, (∀ i : Fin 6, pt z i = pt a i ∨ pt z i = pt b i) → M.testBit z = true

def okT (a b d : Fin 64) : Prop :=
  ∀ z : Fin 64, (∀ i : Fin 6, pt z i = pt a i ∨ pt z i = pt b i ∨ pt z i = pt d i) →
    M.testBit z = true

instance (a b : Fin 64) : Decidable (okP a b) := by unfold okP; infer_instance
instance (a b d : Fin 64) : Decidable (okT a b d) := by unfold okT; infer_instance

theorem Fv_allowed : ∀ k : Fin 13, M.testBit (Fv k) = true := by decide

set_option maxRecDepth 10000 in
theorem fool : ∀ k j : Fin 13, k ≠ j → ¬ okP (Fv k) (Fv j) := by decide

set_option maxRecDepth 10000 in
theorem csp : ∀ k1 : Fin 13, okP (Fv k1) 21 → ∀ k3 : Fin 13, okP (Fv k3) 37 →
    (k1 = k3 → okT (Fv k1) 21 37) → ∀ k2 : Fin 13, okP (Fv k2) 31 →
    (k1 = k2 → okT (Fv k1) 21 31) → ∀ k4 : Fin 13, okP (Fv k4) 45 →
    (k2 = k4 → okT (Fv k2) 31 45) → False := by decide

theorem main (cover : Finset (Fin 6 → Fin 3)) (hcard : cover.card ≤ 13)
    (h : ∀ x : Fin 6 → Bool, (Nat.testBit M (code x) = true ↔ ∃ c ∈ cover, Cov c x)) :
    False := by
  have allowed : ∀ n : Fin 64, M.testBit n = true → ∃ c ∈ cover, Cov c (pt n) :=
    fun n hn => (h (pt n)).mp (by rw [code_pt]; exact hn)
  have forb : ∀ c ∈ cover, ∀ n : Fin 64, Cov c (pt n) → M.testBit n = true := by
    intro c hc n hcov
    have := (h (pt n)).mpr ⟨c, hc, hcov⟩
    rwa [code_pt] at this
  choose G hG hGcov using fun k => allowed (Fv k) (Fv_allowed k)
  have pairOk : ∀ k : Fin 13, ∀ a b : Fin 64, Cov (G k) (pt a) → Cov (G k) (pt b) → okP a b :=
    fun k a b ha hb z hz => forb _ (hG k) z (cov_span2 ha hb hz)
  have tripOk : ∀ k : Fin 13, ∀ a b d : Fin 64, Cov (G k) (pt a) → Cov (G k) (pt b) →
      Cov (G k) (pt d) → okT a b d :=
    fun k a b d ha hb hd z hz => forb _ (hG k) z (cov_span3 ha hb hd hz)
  have inj : Function.Injective G := by
    intro k j hkj
    by_contra hne
    apply fool k j hne
    apply pairOk k _ _ (hGcov k)
    rw [hkj]; exact hGcov j
  have himg : Finset.univ.image G = cover := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨k, rfl⟩ := hc
      exact hG k
    · rw [Finset.card_image_of_injective _ inj]
      simpa using hcard
  have covk : ∀ n : Fin 64, M.testBit n = true → ∃ k, Cov (G k) (pt n) := by
    intro n hn
    obtain ⟨c, hc, hcov⟩ := allowed n hn
    rw [← himg] at hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
    obtain ⟨k, rfl⟩ := hc
    exact ⟨k, hcov⟩
  obtain ⟨k1, h1⟩ := covk 21 (by decide)
  obtain ⟨k2, h2⟩ := covk 31 (by decide)
  obtain ⟨k3, h3⟩ := covk 37 (by decide)
  obtain ⟨k4, h4⟩ := covk 45 (by decide)
  apply csp k1 (pairOk k1 _ _ (hGcov k1) h1) k3 (pairOk k3 _ _ (hGcov k3) h3)
    (fun e => by subst e; exact tripOk k1 _ _ _ (hGcov k1) h1 h3)
    k2 (pairOk k2 _ _ (hGcov k2) h2)
    (fun e => by subst e; exact tripOk k1 _ _ _ (hGcov k1) h1 h2)
    k4 (pairOk k4 _ _ (hGcov k4) h4)
    (fun e => by subst e; exact tripOk k2 _ _ _ (hGcov k2) h2 h4)

end PEqualNP.Outside.L_lib_7156_aux

open PEqualNP.Outside.L_lib_7156_aux in
theorem PEqualNP.Outside.L_lib_7156 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2741427178 : Nat) + (2257252413 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro hc
  obtain ⟨cover, hcard, hiff⟩ := hc
  exact main cover hcard hiff
