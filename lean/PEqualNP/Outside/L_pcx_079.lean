import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

namespace PEqualNP.Outside.L_pcx_079

private def boundary {d : ℕ} (U : Finset (Fin d → Bool)) : Finset ((Fin d → Bool) × Fin d) :=
  Finset.univ.filter (fun p =>
    p.1 p.2 = false ∧ ¬ (p.1 ∈ U ↔ Function.update p.1 p.2 true ∈ U))

private def slice {d : ℕ} (b : Bool) (U : Finset (Fin (d + 1) → Bool)) :
    Finset (Fin d → Bool) :=
  Finset.univ.filter (fun x => Fin.cons b x ∈ U)

private lemma mem_slice {d : ℕ} (b : Bool) (U : Finset (Fin (d + 1) → Bool))
    (x : Fin d → Bool) : x ∈ slice b U ↔ Fin.cons b x ∈ U := by
  simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]

private def prepend {d : ℕ} (b : Bool) : (Fin d → Bool) ↪ (Fin (d + 1) → Bool) :=
  ⟨@Fin.cons d (fun _ => Bool) b, @Fin.cons_right_injective d (fun _ => Bool) b⟩

private lemma map_slice {d : ℕ} (b : Bool) (U : Finset (Fin (d + 1) → Bool)) :
    (slice b U).map (prepend b) = U.filter (fun x => x 0 = b) := by
  ext x
  rw [Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨y, hy, h⟩
    change Fin.cons b y = x at h
    subst x
    exact ⟨(mem_slice b U y).mp hy, Fin.cons_zero _ _⟩
  · rintro ⟨hx, hb⟩
    have h : Fin.cons b (Fin.tail x) = x := by rw [← hb, Fin.cons_self_tail]
    exact ⟨Fin.tail x, (mem_slice b U _).mpr (h.symm ▸ hx), h⟩

private lemma card_slices {d : ℕ} (U : Finset (Fin (d + 1) → Bool)) :
    (slice false U).card + (slice true U).card = U.card := by
  have hf : U.filter (fun x => ¬ x 0 = false) = U.filter (fun x => x 0 = true) := by
    ext x
    simp only [Finset.mem_filter]
    cases x 0 <;> simp
  have h := Finset.card_filter_add_card_filter_not (s := U) (fun x => x 0 = false)
  rw [hf, ← map_slice false U, ← map_slice true U, Finset.card_map, Finset.card_map] at h
  exact h

private def cross {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

private lemma mem_cross {α : Type*} [DecidableEq α] (A B : Finset α) (x : α) :
    x ∈ cross A B ↔ ¬ (x ∈ A ↔ x ∈ B) := by
  simp only [cross, Finset.mem_union, Finset.mem_sdiff]
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]

private lemma card_cross_bounds {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ B.card + (cross A B).card ∧ B.card ≤ A.card + (cross A B).card := by
  have hA : (A \ B).card ≤ (cross A B).card :=
    Finset.card_le_card Finset.subset_union_left
  have hB : (B \ A).card ≤ (cross A B).card :=
    Finset.card_le_card Finset.subset_union_right
  have hAB : A.card ≤ (A \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  have hBA : B.card ≤ (B \ A).card + A.card := Finset.card_le_card_sdiff_add_card
  omega

private lemma mem_boundary {d : ℕ} (U : Finset (Fin d → Bool))
    (p : (Fin d → Bool) × Fin d) : p ∈ boundary U ↔
      p.1 p.2 = false ∧ ¬ (p.1 ∈ U ↔ Function.update p.1 p.2 true ∈ U) := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]

private def liftEdge {d : ℕ} (b : Bool) :
    ((Fin d → Bool) × Fin d) ↪ ((Fin (d + 1) → Bool) × Fin (d + 1)) :=
  (prepend b).prodMap (Fin.succEmb d)

private def crossEdge {d : ℕ} : (Fin d → Bool) ↪ ((Fin (d + 1) → Bool) × Fin (d + 1)) :=
  ⟨fun x => (prepend false x, 0), fun _ _ h => (prepend false).injective (congrArg Prod.fst h)⟩

private lemma lift_subset {d : ℕ} (b : Bool) (U : Finset (Fin (d + 1) → Bool)) :
    (boundary (slice b U)).map (liftEdge b) ⊆ boundary U := by
  intro p hp
  rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
  apply (mem_boundary U _).mpr
  change (Fin.cons b q.1 : Fin (d + 1) → Bool) q.2.succ = false ∧
    ¬ (Fin.cons b q.1 ∈ U ↔ Function.update (Fin.cons b q.1) q.2.succ true ∈ U)
  rw [Fin.cons_succ, ← Fin.cons_update, ← mem_slice b U q.1, ← mem_slice b U _]
  exact (mem_boundary (slice b U) q).mp hq

private lemma cross_subset {d : ℕ} (U : Finset (Fin (d + 1) → Bool)) :
    (cross (slice false U) (slice true U)).map crossEdge ⊆ boundary U := by
  intro p hp
  rcases Finset.mem_map.mp hp with ⟨x, hx, rfl⟩
  apply (mem_boundary U _).mpr
  change (Fin.cons false x : Fin (d + 1) → Bool) 0 = false ∧
    ¬ (Fin.cons false x ∈ U ↔ Function.update (Fin.cons false x) 0 true ∈ U)
  rw [Fin.cons_zero, Fin.update_cons_zero, ← mem_slice false U x, ← mem_slice true U x]
  exact ⟨rfl, (mem_cross _ _ x).mp hx⟩

private lemma card_boundary_slices {d : ℕ} (U : Finset (Fin (d + 1) → Bool)) :
    (boundary (slice false U)).card + (boundary (slice true U)).card +
      (cross (slice false U) (slice true U)).card ≤ (boundary U).card := by
  let S (b : Bool) := (boundary (slice b U)).map (liftEdge b)
  let C := (cross (slice false U) (slice true U)).map crossEdge
  have hS : Disjoint (S false) (S true) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨y, _, h⟩
    have hh := congrArg (fun e : (Fin (d + 1) → Bool) × Fin (d + 1) => e.1 0) h
    change (Fin.cons true y.1 : Fin (d + 1) → Bool) 0 =
      (Fin.cons false x.1 : Fin (d + 1) → Bool) 0 at hh
    rw [Fin.cons_zero, Fin.cons_zero] at hh
    exact Bool.noConfusion hh
  have hC (b : Bool) : Disjoint (S b) C := by
    rw [Finset.disjoint_left]
    intro p hp hq
    rcases Finset.mem_map.mp hp with ⟨x, _, rfl⟩
    rcases Finset.mem_map.mp hq with ⟨y, _, h⟩
    have hh := congrArg Prod.snd h
    change (0 : Fin (d + 1)) = x.2.succ at hh
    exact x.2.succ_ne_zero hh.symm
  have h := Finset.card_le_card
    (Finset.union_subset (Finset.union_subset (lift_subset false U) (lift_subset true U))
      (cross_subset U))
  change ((S false ∪ S true) ∪ C).card ≤ (boundary U).card at h
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hC false, hC true⟩),
    Finset.card_union_of_disjoint hS] at h
  simpa only [S, C, Finset.card_map] using h

private lemma min_bound (a b n c : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (hab : a ≤ b + c) (hba : b ≤ a + c) :
    min (a + b) (n * 2 - (a + b)) ≤ min a (n - a) + min b (n - b) + c := by
  simp only [Nat.min_def]
  split <;> split <;> split <;> omega

private lemma cube_card_bound {d : ℕ} (U : Finset (Fin d → Bool)) : U.card ≤ 2 ^ d := by
  simpa only [Fintype.card_pi_const, Fintype.card_bool] using U.card_le_univ

private lemma boundary_bound (d : ℕ) (U : Finset (Fin d → Bool)) :
    min U.card (2 ^ d - U.card) ≤ (boundary U).card := by
  induction d with
  | zero =>
      have h := cube_card_bound U
      simp only [pow_zero, Nat.min_def] at h ⊢
      split <;> omega
  | succ d ih =>
      let A := slice false U
      let B := slice true U
      have hc := card_cross_bounds A B
      calc
        _ ≤ min A.card (2 ^ d - A.card) + min B.card (2 ^ d - B.card) + (cross A B).card := by
          rw [pow_succ, ← card_slices U]
          exact min_bound A.card B.card (2 ^ d) (cross A B).card
            (cube_card_bound A) (cube_card_bound B) hc.1 hc.2
        _ ≤ (boundary A).card + (boundary B).card + (cross A B).card :=
          Nat.add_le_add_right (Nat.add_le_add (ih A) (ih B)) _
        _ ≤ _ := card_boundary_slices U

end PEqualNP.Outside.L_pcx_079

theorem PEqualNP.Outside.L_pcx_079 : ∀ (d : ℕ) (U : Finset (Fin d → Bool)), min U.card (2 ^ d - U.card) ≤ ((Finset.univ : Finset ((Fin d → Bool) × Fin d)).filter (fun p => p.1 p.2 = false ∧ ¬ (p.1 ∈ U ↔ Function.update p.1 p.2 true ∈ U))).card := by
  exact PEqualNP.Outside.L_pcx_079.boundary_bound
