import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_689

lemma z01 (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

lemma b3 : ∀ e1 e2 e3 : Bool, e1 ≠ e2 → e1 ≠ e3 → e2 ≠ e3 → False := by decide

lemma eqz {k : ℕ} (v w : Fin k → ZMod 2) (h : v + w = 0) : v = w := by
  funext r
  have h1 := congrFun h r
  simp only [Pi.add_apply, Pi.zero_apply] at h1
  revert h1
  generalize v r = p
  generalize w r = q
  revert p q
  decide

lemma dbl {k : ℕ} (v : Fin k → ZMod 2) : v + v = 0 := by
  funext r
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v r = p
  revert p
  decide

def dot {k : ℕ} (x y : Fin k → ZMod 2) : ZMod 2 := ∑ r, x r * y r

lemma dot_add {k : ℕ} (x y q : Fin k → ZMod 2) : dot (x + y) q = dot x q + dot y q := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma indep3 {k : ℕ} (X0 X1 X2 : Fin k → ZMod 2) (h0 : X0 ≠ 0) (h1 : X1 ≠ 0) (h2 : X2 ≠ 0)
    (h3 : X0 + X1 ≠ 0) (h4 : X0 + X2 ≠ 0) (h5 : X1 + X2 ≠ 0) (h6 : X0 + X1 + X2 ≠ 0)
    (c : Fin 3 → ZMod 2) (hc : c 0 • X0 + c 1 • X1 + c 2 • X2 = 0) : c = 0 := by
  funext r
  rcases z01 (c 0) with e0 | e0 <;> rcases z01 (c 1) with e1 | e1 <;>
    rcases z01 (c 2) with e2 | e2 <;> rw [e0, e1, e2] at hc <;>
    simp only [zero_smul, one_smul, zero_add, add_zero] at hc <;>
    first
    | exact absurd hc h0 | exact absurd hc h1 | exact absurd hc h2 | exact absurd hc h3
    | exact absurd hc h4 | exact absurd hc h5 | exact absurd hc h6
    | (fin_cases r <;> first | exact e0 | exact e1 | exact e2)

lemma sur {k : ℕ} (X : Fin 3 → Fin k → ZMod 2)
    (hX : ∀ c : Fin 3 → ZMod 2, c 0 • X 0 + c 1 • X 1 + c 2 • X 2 = 0 → c = 0) :
    Function.Surjective (Matrix.of X).mulVecLin := by
  classical
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  apply hf0
  have hfe := LinearMap.pi_apply_eq_sum_univ f
  have hc : (fun r : Fin 3 => f (fun j => if r = j then 1 else 0)) = 0 := by
    apply hX
    funext j
    have h0 : f ((Matrix.of X).mulVecLin (fun s => if s = j then 1 else 0))
        ∈ (LinearMap.range (Matrix.of X).mulVecLin).map f :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    rw [hf] at h0
    have h1 := (Submodule.mem_bot _).mp h0
    rw [hfe, Fin.sum_univ_three] at h1
    have h2 : ∀ r : Fin 3,
        (Matrix.of X).mulVecLin (fun s => if s = j then (1 : ZMod 2) else 0) r = X r j := by
      intro r
      show ∑ s, X r s * (if s = j then (1 : ZMod 2) else 0) = X r j
      simp
    rw [h2, h2, h2] at h1
    simp only [smul_eq_mul] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination h1
  exact LinearMap.ext fun t => (hfe t).trans (Finset.sum_eq_zero fun r _ => by
    rw [show f (fun j => if r = j then 1 else 0) = 0 from congrFun hc r, smul_zero])

lemma cnt {k m d : ℕ} (query : Fin m → (Fin k → ZMod 2))
    (hq : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2,
        d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (X0 X1 X2 : Fin k → ZMod 2) (h0 : X0 ≠ 0) (h1 : X1 ≠ 0) (h2 : X2 ≠ 0)
    (h3 : X0 + X1 ≠ 0) (h4 : X0 + X2 ≠ 0) (h5 : X1 + X2 ≠ 0) (h6 : X0 + X1 + X2 ≠ 0)
    (t0 t1 t2 : ZMod 2) :
    ∃ S : Finset (Fin m), d ≤ S.card ∧ ∀ j ∈ S,
      dot X0 (query j) = t0 ∧ dot X1 (query j) = t1 ∧ dot X2 (query j) = t2 := by
  have hs := sur ![X0, X1, X2] (fun c hc => indep3 X0 X1 X2 h0 h1 h2 h3 h4 h5 h6 c hc)
  refine ⟨_, hq _ hs ![t0, t1, t2], ?_⟩
  intro j hj
  rw [Finset.mem_filter] at hj
  have h := hj.2
  exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

lemma fin1 : ∀ (p p1 p' p1' : ZMod 2) (H a b a' b' : Bool),
    p + p1 = (if Bool.xor a b then 1 else 0) → p' + p1' = (if Bool.xor a' b' then 1 else 0) →
    p + p' = (if Bool.xor a a' then 1 else 0) + 1 →
    ((Bool.xor (decide (p = 1)) H = a ∧ Bool.xor (decide (p1 = 1)) H = b) ∨
      (Bool.xor (decide (p' = 1)) H = a' ∧ Bool.xor (decide (p1' = 1)) H = b')) := by
  intro p p1 p' p1' H a b a' b'
  rcases z01 p with rfl | rfl <;> rcases z01 p1 with rfl | rfl <;>
    rcases z01 p' with rfl | rfl <;> rcases z01 p1' with rfl | rfl <;>
    cases H <;> cases a <;> cases b <;> cases a' <;> cases b' <;> decide

lemma pairL {k m d : ℕ} (query : Fin m → (Fin k → ZMod 2))
    (hq : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2,
        d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (u0 u1 v0 v1 : Fin k → ZMod 2) (n1 : u0 ≠ u1) (n2 : v0 ≠ v1) (n3 : u0 ≠ v0)
    (n4 : u1 ≠ v0) (n5 : u0 ≠ v1) (n6 : u1 ≠ v1) (a b a' b' : Bool)
    (hor : u0 + u1 ≠ v0 + v1 ∨ Bool.xor a b = Bool.xor a' b') (hk : 3 ≤ k)
    (H : Fin m → Bool) :
    ∃ S : Finset (Fin m), d ≤ S.card ∧ ∀ j ∈ S,
      (Bool.xor (decide (dot u0 (query j) = 1)) (H j) = a ∧
        Bool.xor (decide (dot u1 (query j) = 1)) (H j) = b) ∨
      (Bool.xor (decide (dot v0 (query j) = 1)) (H j) = a' ∧
        Bool.xor (decide (dot v1 (query j) = 1)) (H j) = b') := by
  have e1 : u0 + u1 ≠ 0 := fun h => n1 (eqz _ _ h)
  have e2 : v0 + v1 ≠ 0 := fun h => n2 (eqz _ _ h)
  have e3 : u0 + v0 ≠ 0 := fun h => n3 (eqz _ _ h)
  have e4 : (u0 + u1) + (u0 + v0) ≠ 0 :=
    fun h => n4 (eqz _ _ (by linear_combination h - dbl u0))
  by_cases hx : u0 + u1 = v0 + v1
  · have he : Bool.xor a b = Bool.xor a' b' := hor.resolve_left (fun h => h hx)
    obtain ⟨z, hz⟩ : ∃ z : Fin k → ZMod 2,
        z ∉ ({0, u0 + u1, u0 + v0, (u0 + u1) + (u0 + v0)} : Finset (Fin k → ZMod 2)) := by
      by_contra hcon
      push Not at hcon
      have h1 : (Finset.univ : Finset (Fin k → ZMod 2))
          ⊆ {0, u0 + u1, u0 + v0, (u0 + u1) + (u0 + v0)} := fun z _ => hcon z
      have h2 := Finset.card_le_card h1
      have h3 : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp
      have h4 : ({0, u0 + u1, u0 + v0, (u0 + u1) + (u0 + v0)} :
          Finset (Fin k → ZMod 2)).card ≤ 4 := Finset.card_le_four
      have h5 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [Finset.card_univ, h3] at h2
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨z0, z1, z2, z3⟩ := hz
    obtain ⟨S, hS, hSj⟩ := cnt query hq (u0 + u1) (u0 + v0) z e1 e3 z0 e4
      (fun h => z1 (eqz _ _ h).symm) (fun h => z2 (eqz _ _ h).symm)
      (fun h => z3 (eqz _ _ h).symm)
      (if Bool.xor a b then 1 else 0) ((if Bool.xor a a' then 1 else 0) + 1) 0
    refine ⟨S, hS, fun j hj => ?_⟩
    obtain ⟨c0, c1, -⟩ := hSj j hj
    rw [dot_add] at c0 c1
    have c0' : dot v0 (query j) + dot v1 (query j) = if Bool.xor a' b' then 1 else 0 := by
      rw [← dot_add, ← hx, dot_add, c0, he]
    exact fin1 _ _ _ _ (H j) a b a' b' c0 c0' c1
  · obtain ⟨S, hS, hSj⟩ := cnt query hq (u0 + u1) (v0 + v1) (u0 + v0) e1 e2 e3
      (fun h => hx (eqz _ _ h)) e4
      (fun h => n5 (eqz _ _ (by linear_combination h - dbl v0)))
      (fun h => n6 (eqz _ _ (by linear_combination h - dbl u0 - dbl v0)))
      (if Bool.xor a b then 1 else 0) (if Bool.xor a' b' then 1 else 0)
      ((if Bool.xor a a' then 1 else 0) + 1)
    refine ⟨S, hS, fun j hj => ?_⟩
    obtain ⟨c0, c1, c2⟩ := hSj j hj
    rw [dot_add] at c0 c1 c2
    exact fin1 _ _ _ _ (H j) a b a' b' c0 c1 c2

theorem core (k m d l : ℕ) (hk : 3 ≤ k) (query : Fin m → (Fin k → ZMod 2))
    (hq : ∀ (A : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2)), Function.Surjective A →
      ∀ t : Fin 3 → ZMod 2,
        d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card)
    (name : Fin l × Bool ↪ (Fin k → ZMod 2)) (H : Fin m → Bool) (a b : Fin l → Bool) :
    d * l ≤ 2 * d + 2 * ∑ i : Fin l, ((Finset.univ : Finset (Fin m)).filter (fun j =>
      Bool.xor (decide ((∑ r : Fin k, name (i, false) r * query j r) = 1)) (H j) = a i ∧
      Bool.xor (decide ((∑ r : Fin k, name (i, true) r * query j r) = 1)) (H j) = b i)).card := by
  obtain ⟨C, hC⟩ : ∃ C : Fin l → Finset (Fin m), C = fun i =>
      (Finset.univ : Finset (Fin m)).filter (fun j =>
      Bool.xor (decide ((∑ r : Fin k, name (i, false) r * query j r) = 1)) (H j) = a i ∧
      Bool.xor (decide ((∑ r : Fin k, name (i, true) r * query j r) = 1)) (H j) = b i) :=
    ⟨_, rfl⟩
  have hCmem : ∀ i j, (Bool.xor (decide (dot (name (i, false)) (query j) = 1)) (H j) = a i ∧
      Bool.xor (decide (dot (name (i, true)) (query j) = 1)) (H j) = b i) → j ∈ C i := by
    intro i j h
    rw [hC]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have pair : ∀ i i' : Fin l, i ≠ i' →
      (name (i, false) + name (i, true) ≠ name (i', false) + name (i', true) ∨
        Bool.xor (a i) (b i) = Bool.xor (a i') (b i')) →
      d ≤ (C i).card + (C i').card := by
    intro i i' hii hor
    have inj : ∀ (p q : Fin l × Bool), name p = name q → p = q :=
      fun p q h => name.injective h
    obtain ⟨S, hS, hSj⟩ := pairL query hq (name (i, false)) (name (i, true))
      (name (i', false)) (name (i', true))
      (fun h => by have h' := inj _ _ h; simp at h')
      (fun h => by have h' := inj _ _ h; simp at h')
      (fun h => hii (by have h' := inj _ _ h; simpa using h'))
      (fun h => by have h' := inj _ _ h; simp at h')
      (fun h => by have h' := inj _ _ h; simp at h')
      (fun h => hii (by have h' := inj _ _ h; simpa using h'))
      (a i) (b i) (a i') (b i') hor hk H
    have hsub : S ⊆ C i ∪ C i' := by
      intro j hj
      rcases hSj j hj with h | h
      · exact Finset.mem_union_left _ (hCmem i j h)
      · exact Finset.mem_union_right _ (hCmem i' j h)
    exact hS.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin l),
      B = Finset.univ.filter (fun i => 2 * (C i).card < d) := ⟨_, rfl⟩
  have hBm : ∀ i, i ∈ B ↔ 2 * (C i).card < d := by
    intro i
    rw [hB]
    simp
  have hB2 : B.card ≤ 2 := by
    by_contra hcon
    have h3 : 2 < B.card := by omega
    obtain ⟨i1, h1, i2, h2, i3, h3', h12, h13, h23⟩ := Finset.two_lt_card.mp h3
    rw [hBm] at h1 h2 h3'
    have d12 : Bool.xor (a i1) (b i1) ≠ Bool.xor (a i2) (b i2) := fun h => by
      have := pair i1 i2 h12 (Or.inr h)
      omega
    have d13 : Bool.xor (a i1) (b i1) ≠ Bool.xor (a i3) (b i3) := fun h => by
      have := pair i1 i3 h13 (Or.inr h)
      omega
    have d23 : Bool.xor (a i2) (b i2) ≠ Bool.xor (a i3) (b i3) := fun h => by
      have := pair i2 i3 h23 (Or.inr h)
      omega
    exact b3 _ _ _ d12 d13 d23
  have hterm : ∀ i : Fin l, d ≤ 2 * (C i).card + (if i ∈ B then d else 0) := by
    intro i
    by_cases h : i ∈ B
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      have := (hBm i).not.mp h
      omega
  have hsum : ∑ i : Fin l, d ≤ ∑ i : Fin l, (2 * (C i).card + (if i ∈ B then d else 0)) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter] at hsum
  have hBd : B.card * d ≤ 2 * d := Nat.mul_le_mul_right d hB2
  have goal' : d * l ≤ 2 * d + 2 * ∑ i : Fin l, (C i).card := by
    linarith [hsum, hBd]
  subst hC
  exact goal'

theorem main : ∀ (k m d l : ℕ), 3 ≤ k →
  let F := ZMod 2
  let V := Fin k → F
  let dot := fun (u v : V) => ∑ i : Fin k, u i * v i
  ∀ query : Fin m → V,
    (∀ (A : V →ₗ[F] (Fin 3 → F)), Function.Surjective A →
      ∀ t : Fin 3 → F, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card) →
    ∀ (name : Fin l × Bool ↪ V) (H : Fin m → Bool) (a b : Fin l → Bool),
      let E := ∑ i : Fin l, ((Finset.univ : Finset (Fin m)).filter (fun j =>
        Bool.xor (decide (dot (name (i,false)) (query j) = 1)) (H j) = a i ∧
        Bool.xor (decide (dot (name (i,true)) (query j) = 1)) (H j) = b i)).card
      d*l ≤ 2*d+2*E := core

end PEqualNP.Outside.L_lib_689

theorem PEqualNP.Outside.L_lib_689 : ∀ (k m d l : ℕ), 3 ≤ k →
  let F := ZMod 2
  let V := Fin k → F
  let dot := fun (u v : V) => ∑ i : Fin k, u i * v i
  ∀ query : Fin m → V,
    (∀ (A : V →ₗ[F] (Fin 3 → F)), Function.Surjective A →
      ∀ t : Fin 3 → F, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => A (query j) = t)).card) →
    ∀ (name : Fin l × Bool ↪ V) (H : Fin m → Bool) (a b : Fin l → Bool),
      let E := ∑ i : Fin l, ((Finset.univ : Finset (Fin m)).filter (fun j =>
        Bool.xor (decide (dot (name (i,false)) (query j) = 1)) (H j) = a i ∧
        Bool.xor (decide (dot (name (i,true)) (query j) = 1)) (H j) = b i)).card
      d*l ≤ 2*d+2*E :=
  PEqualNP.Outside.L_lib_689.main
