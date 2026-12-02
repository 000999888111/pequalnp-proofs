import Mathlib

namespace PEqualNP.Outside.L_lib_7348
open scoped BigOperators

def path {R : Type} [CommRing R] (v : ℕ → R) (a n : ℕ) : R :=
  ∏ j ∈ Finset.range n, (v (a + 2*j) + v (a + 2*j+1) + v (a + 2*j+2))

lemma path_end {R : Type} [CommRing R] (h2 : (2:R)=0) (v : ℕ → R)
    (hz : ∀ a, (v a + v (a+1) + v (a+2)) * (v a + v (a+2)) = 0)
    (a n : ℕ) : (v a + v (a+2*n)) * path v a n = 0 := by
  induction n with
  | zero => simp [path]; linear_combination v a * h2
  | succ n ih =>
    have hz' := hz (a+2*n)
    simp only [path, Finset.prod_range_succ] at ih ⊢
    have he : a + 2 * (n+1) = a+2*n+2 := by omega
    rw [he]
    linear_combination
      (v (a+2*n)+v (a+2*n+1)+v (a+2*n+2)) * ih +
      (∏ j ∈ Finset.range n, (v (a+2*j)+v (a+2*j+1)+v (a+2*j+2))) * hz' -
      (v (a+2*n) * (∏ j ∈ Finset.range n, (v (a+2*j)+v (a+2*j+1)+v (a+2*j+2))) *
      (v (a+2*n)+v (a+2*n+1)+v (a+2*n+2))) * h2

lemma path_cons {R : Type} [CommRing R] (v : ℕ → R) (a n : ℕ) :
    path v a (n+1) = (v a + v (a+1) + v (a+2)) * path v (a+2) n := by
  unfold path
  rw [Finset.prod_range_succ']
  simp only [mul_zero, add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  congr 2 <;> congr 1 <;> omega

lemma path_shift {R : Type} [CommRing R] (h2 : (2:R)=0) (k : ℕ)
    (v : ℕ → R) (hp : ∀ a, v (a+(2*k+1)) = v a)
    (hz : ∀ a, (v a + v (a+1) + v (a+2)) * (v a + v (a+2)) = 0)
    (a : ℕ) : path v a k = path v (a+2) k := by
  cases k with
  | zero => simp [path]
  | succ n =>
    rw [path_cons]
    conv_rhs => rw [path, Finset.prod_range_succ]
    have he := path_end h2 v hz (a+2) n
    have h0 := hp a
    have h1 := hp (a+1)
    have h0' : v (a+2+2*n+1) = v a := by
      convert h0 using 1 <;> congr 1 <;> omega
    have h1' : v (a+2+2*n+2) = v (a+1) := by
      convert h1 using 1 <;> congr 1 <;> omega
    rw [h0', h1']
    change (v a + v (a+1) + v (a+2)) * path v (a+2) n =
      path v (a+2) n * (v (a+2+2*n) + v a + v (a+1))
    linear_combination he - (path v (a+2) n * v (a+2+2*n)) * h2

lemma path_period {R : Type} [CommRing R] (v : ℕ → R) (N : ℕ)
    (hp : ∀ a, v (a+N) = v a) (a k t : ℕ) :
    path v (a+N*t) k = path v a k := by
  have hv (b t : ℕ) : v (b+N*t) = v b := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show b+N*(t+1) = (b+N*t)+N by ring, hp, ih]
  unfold path
  apply Finset.prod_congr rfl
  intro j hj
  have h0 := hv (a+2*j) t
  have h1 := hv (a+2*j+1) t
  have h2 := hv (a+2*j+2) t
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
    congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2

lemma path_constant {R : Type} [CommRing R] (h2 : (2:R)=0) (k : ℕ)
    (v : ℕ → R) (hp : ∀ a, v (a+(2*k+1)) = v a)
    (hz : ∀ a, (v a + v (a+1) + v (a+2)) * (v a + v (a+2)) = 0)
    (a : ℕ) : path v a k = path v 0 k := by
  have hi (t : ℕ) : path v (2*t) k = path v 0 k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show 2*(t+1) = 2*t+2 by ring, ← path_shift h2 k v hp hz (2*t), ih]
  have he := hi ((k+1)*a)
  rw [show 2*((k+1)*a) = a+(2*k+1)*a by ring,
    path_period v (2*k+1) hp a k a] at he
  exact he

end PEqualNP.Outside.L_lib_7348

theorem PEqualNP.Outside.L_lib_7348 :
∀ (R : Type) [CommRing R], (2 : R) = (0 : R) →
  let e (x y : R) : R := x * x + x * y + y * y
  let s (u b v : R) : R := u + b + v
  let d (u v : R) : R := u + v
  (∀ u b v : R,
    s u b v * d u v = e u b + e b v ∧
    s u b v * s u b v + b * s u b v = e u b + e b v ∧
    d u v * d u v + b * d u v = e u b + e b v) ∧
  (∀ u v w b : R,
    s u b v + s v b w + s w b u = b ∧
    s u b v * s v b w * d w u = (e u b + e b v) * s v b w + s u b v * (e v b + e b w) ∧
    d u v * d v w * d w u = (e u b + e b v) * d v w + d u v * (e v b + e b w)) ∧
  (∀ (k : ℕ) (x : Fin (2 * k + 1) → R),
    let idx (t : ℕ) : Fin (2 * k + 1) := ⟨t % (2 * k + 1), Nat.mod_lt t (Nat.succ_pos (2 * k))⟩
    let P (r : Fin (2 * k + 1)) : R :=
      (Finset.univ : Finset (Fin k)).prod (fun j : Fin k =>
        s (x (idx (r.val + 2 * j.val)))
          (x (idx (r.val + 2 * j.val + 1)))
          (x (idx (r.val + 2 * j.val + 2))))
    (∀ i : Fin (2 * k + 1), e (x i) (x (idx (i.val + 1))) = (0 : R)) →
    ∀ r : Fin (2 * k + 1), P r = P ⟨0, Nat.succ_pos (2 * k)⟩) := by
  intro R _ h2 e s d
  have pair (u b v : R) : s u b v * d u v = e u b + e b v := by
    dsimp [s,d,e]
    linear_combination (u*v-b*b) * h2
  refine ⟨?_, ?_, ?_⟩
  · intro u b v
    refine ⟨pair u b v, ?_, ?_⟩ <;> dsimp [s,d,e]
    · linear_combination (u*b+u*v+b*v) * h2
    · linear_combination (u*v-b*b) * h2
  · intro u v w b
    refine ⟨?_, ?_, ?_⟩
    · dsimp [s]
      linear_combination (u+v+w+b) * h2
    · rw [← pair u b v, ← pair v b w]
      dsimp [s,d]
      linear_combination (-(u+b+v)*(v+b+w)*v) * h2
    · rw [← pair u b v, ← pair v b w]
      dsimp [s,d]
      linear_combination (-(u+v)*(v+w)*(v+b)) * h2
  · intro k x idx P hx r
    let v : ℕ → R := fun a => x (idx a)
    have hv (a : ℕ) : v (a+(2*k+1)) = v a := by
      dsimp [v,idx]
      congr 1
      apply Fin.ext
      simp
    have hi (a : ℕ) : idx ((idx a).val+1) = idx (a+1) := by
      apply Fin.ext
      dsimp [idx]
      exact Nat.mod_add_mod a (2*k+1) 1
    have hz (a : ℕ) : (v a+v (a+1)+v (a+2)) * (v a+v (a+2)) = 0 := by
      have h0 := hx (idx a)
      have h1 := hx (idx (a+1))
      rw [hi] at h0 h1
      have hh := pair (v a) (v (a+1)) (v (a+2))
      dsimp [s,d] at hh
      rw [show a+1+1 = a+2 by omega] at h1
      simpa only [v, h0, h1, add_zero] using hh
    have he := PEqualNP.Outside.L_lib_7348.path_constant h2 k v hv hz r.val
    dsimp [P,s]
    change (∏ j : Fin k, (v (r.val+2*j.val)+v (r.val+2*j.val+1)+v (r.val+2*j.val+2))) =
      ∏ j : Fin k, (v (0+2*j.val)+v (0+2*j.val+1)+v (0+2*j.val+2))
    rw [Fin.prod_univ_eq_prod_range (fun j => v (r.val+2*j)+v (r.val+2*j+1)+v (r.val+2*j+2)),
      Fin.prod_univ_eq_prod_range (fun j => v (0+2*j)+v (0+2*j+1)+v (0+2*j+2))]
    exact he
