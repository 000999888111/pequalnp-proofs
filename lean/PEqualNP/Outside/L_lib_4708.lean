import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4708

def allPts : (b : ℕ) → List (Fin b → Bool)
  | 0 => [Fin.elim0]
  | b + 1 => (allPts b).flatMap (fun f => [(Fin.cons false f : Fin (b + 1) → Bool), (Fin.cons true f : Fin (b + 1) → Bool)])

theorem mem_allPts : ∀ {b : ℕ} (p : Fin b → Bool), p ∈ allPts b
  | 0, p => by
      simp only [allPts, List.mem_singleton]
      funext i
      exact i.elim0
  | b + 1, p => by
      simp only [allPts, List.mem_flatMap]
      refine ⟨Fin.tail p, mem_allPts _, ?_⟩
      have h := Fin.cons_self_tail p
      cases h0 : p 0 <;> rw [h0] at h <;> simp [h]

theorem sum_ind {b k : ℕ} (R : Finset (Fin b → Bool)) (g : (Fin b → Bool) → ZMod k) :
    ∀ L : List ((Fin b → Bool) × ZMod k), (∀ e ∈ L, e.1 ∈ R) →
      (∑ p ∈ R, (L.map (fun e => if e.1 = p then e.2 else 0)).sum * g p) =
        (L.map (fun e => e.2 * g e.1)).sum
  | [], _ => by simp
  | e :: L, h => by
      have he : e.1 ∈ R := h e (by simp)
      have ih := sum_ind R g L (fun e' he' => h e' (by simp [he']))
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, ite_mul,
        zero_mul, Finset.sum_ite_eq, he, ite_true]

def HullP {b : ℕ} (k : ℕ) (P : (Fin b → Bool) → Prop) [DecidablePred P] (x : Fin b → Bool) : Prop :=
  ∃ c : (Fin b → Bool) → ZMod k,
    (∑ p ∈ Finset.univ.filter P, c p) = 1 ∧
    ∀ i, (∑ p ∈ Finset.univ.filter P, c p * (if p i then 1 else 0)) = (if x i then 1 else 0)

theorem pos_of {b k : ℕ} (P : (Fin b → Bool) → Prop) [DecidablePred P]
    (cert : List ((Fin b → ZMod k) × ZMod k))
    (hc : ∀ p ∈ allPts b,
      (P p → ∀ e ∈ cert, (∑ i, e.1 i * (if p i then 1 else 0)) = e.2) ∧
      (¬ P p → ∃ e ∈ cert, (∑ i, e.1 i * (if p i then 1 else 0)) ≠ e.2)) :
    @Finset.filter (Fin b → Bool) (fun x => HullP k P x) (fun x => Classical.propDecidable (HullP k P x)) Finset.univ = Finset.univ.filter P := by
  classical
  have hall := fun p => hc p (mem_allPts p)
  ext x
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hh⟩
    obtain ⟨c, h1, h2⟩ := hh
    by_contra hxR
    have hxP : ¬ P x := fun h => hxR (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨e, he, hne⟩ := (hall x).2 hxP
    apply hne
    calc (∑ i, e.1 i * (if x i then 1 else 0))
        = ∑ i, e.1 i * ∑ p ∈ Finset.univ.filter P, c p * (if p i then 1 else 0) := by
          simp only [h2]
      _ = ∑ p ∈ Finset.univ.filter P, c p * ∑ i, e.1 i * (if p i then 1 else 0) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun i _ => ?_))
          ring
      _ = ∑ p ∈ Finset.univ.filter P, c p * e.2 :=
          Finset.sum_congr rfl (fun p hp => by rw [(hall p).1 (Finset.mem_filter.1 hp).2 e he])
      _ = e.2 := by rw [← Finset.sum_mul, h1, one_mul]
  · intro hxR
    have hxP : P x := (Finset.mem_filter.1 hxR).2
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
    · beta_reduce
      rw [Finset.sum_eq_single_of_mem x hxR (fun p _ hp => by simp [hp])]
      simp
    · beta_reduce
      rw [Finset.sum_eq_single_of_mem x hxR (fun p _ hp => by simp [hp])]
      simp

theorem neg_of {b k : ℕ} (P : (Fin b → Bool) → Prop) [DecidablePred P] (x : Fin b → Bool)
    (L : List ((Fin b → Bool) × ZMod k)) (hx : ¬ P x) (hL : ∀ e ∈ L, P e.1)
    (h1 : (L.map (fun e => e.2)).sum = 1)
    (h2 : ∀ i, (L.map (fun e => e.2 * (if e.1 i then 1 else 0))).sum = (if x i then 1 else 0)) :
    ¬ (@Finset.filter (Fin b → Bool) (fun x => HullP k P x) (fun x => Classical.propDecidable (HullP k P x)) Finset.univ = Finset.univ.filter P) := by
  classical
  intro h
  have hL' : ∀ e ∈ L, e.1 ∈ Finset.univ.filter P :=
    fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, hL e he⟩
  have hmem : x ∈ Finset.univ.filter P := by
    rw [← h, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => (L.map (fun e => if e.1 = p then e.2 else 0)).sum, ?_, fun i => ?_⟩
    · have h3 := sum_ind (Finset.univ.filter P) (fun _ => (1 : ZMod k)) L hL'
      simp only [mul_one] at h3
      exact h3.trans h1
    · have h3 := sum_ind (Finset.univ.filter P) (fun p => (if p i then 1 else 0 : ZMod k)) L hL'
      beta_reduce at h3 ⊢
      rw [h3]
      exact h2 i
  exact hx (Finset.mem_filter.1 hmem).2

end PEqualNP.Outside.L_lib_4708

theorem PEqualNP.Outside.L_lib_4708 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel) := by
  exact fun h => PEqualNP.Outside.L_lib_4708.neg_of (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 12, 24, 25, 28, 35, 38, 39, 51, 54, 55, 57, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1)) ![true, true, false, false, false, false] [((![false, false, false, false, false, false] : Fin 6 → Bool), (3 : ZMod 4)), ((![true, false, false, false, false, false] : Fin 6 → Bool), (1 : ZMod 4)), ((![false, true, false, false, false, false] : Fin 6 → Bool), (1 : ZMod 4))] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h.symm
