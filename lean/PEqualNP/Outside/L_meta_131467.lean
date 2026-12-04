import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131467

noncomputable section Body

-- Adapted from the merged coset fiber proof in L_lib_628.
namespace Fiber

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem linearMap_fiber_card {A B : Type} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (φ : A →ₗ[ZMod 2] B) (b : B) (hb : b ∈ LinearMap.range φ) :
    Nat.card {a : A // φ a = b} * Nat.card (LinearMap.range φ) = Nat.card A := by
  classical
  have hfib_eq : ∀ y : LinearMap.range φ,
      Nat.card {a : A // φ a = y.1} = Nat.card {a : A // φ a = 0} := by
    intro y
    obtain ⟨a0, ha0⟩ := y.2
    refine Nat.card_congr
      { toFun := fun ⟨a, ha⟩ => ⟨a - a0, by rw [map_sub, ha, ha0, sub_self]⟩
        invFun := fun ⟨k, hk⟩ => ⟨k + a0, by rw [map_add, hk, ha0, zero_add]⟩
        left_inv := fun ⟨a, _⟩ => Subtype.ext (sub_add_cancel a a0)
        right_inv := fun ⟨k, _⟩ => Subtype.ext (add_sub_cancel_right k a0) }
  have hsum : Fintype.card A = ∑ y : LinearMap.range φ,
      ((Finset.univ : Finset A).filter (fun a => φ a = y.1)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset A))
      (t := (Finset.univ : Finset (LinearMap.range φ)))
      (f := fun a => (⟨φ a, ⟨a, rfl⟩⟩ : LinearMap.range φ))
      (fun a _ => Finset.mem_univ _)
    rw [Finset.card_univ] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    ext a
    simp [Subtype.ext_iff]
  have hconst : ∀ y : LinearMap.range φ,
      ((Finset.univ : Finset A).filter (fun a => φ a = y.1)).card =
      Nat.card {a : A // φ a = 0} := by
    intro y
    rw [← hfib_eq y, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [hfib_eq ⟨b, hb⟩, Nat.card_eq_fintype_card (α := LinearMap.range φ),
    Nat.card_eq_fintype_card (α := A), hsum, mul_comm]

def dirsSub {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2))
    (H : Submodule (ZMod 2) (Fin t → ZMod 2)) : Submodule (ZMod 2) (Fin g → ZMod 2) :=
  { carrier := {v | ∀ x, (f (x + v) - f x) - (f v - f 0) ∈ H}, add_mem' := fun {u v} hu hv x => by
      have h1 : (f (x + v + u) - f (x + v)) - (f u - f 0) ∈ H := hu (x + v)
      have h2 : (f (x + v) - f x) - (f v - f 0) ∈ H := hv x
      have h3 : (f (v + u) - f v) - (f u - f 0) ∈ H := hu v
      have hmem := H.sub_mem (H.add_mem h1 h2) h3
      have heq : ((f (x + v + u) - f (x + v)) - (f u - f 0) +
          ((f (x + v) - f x) - (f v - f 0))) - ((f (v + u) - f v) - (f u - f 0)) =
          (f (x + (u + v)) - f x) - (f (u + v) - f 0) := by
        rw [show x + v + u = x + (u + v) by abel, show v + u = u + v by abel]
        abel
      rwa [heq] at hmem
    zero_mem' := fun x => by simp
    smul_mem' := fun c {v} hv x => by
      rcases zmod2_cases c with rfl | rfl
      · simp
      · simpa using hv x }

def growSub {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2))
    (prior : Submodule (ZMod 2) (Fin t → ZMod 2)) : Submodule (ZMod 2) (Fin t → ZMod 2) :=
  prior ⊔ Submodule.span (ZMod 2) ((fun value => f value - f 0) '' (dirsSub f prior : Set (Fin g → ZMod 2)))

private def quotShift {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2))
    (K : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    dirsSub f K →ₗ[ZMod 2] ((Fin t → ZMod 2) ⧸ K) :=
  { toFun := fun v => Submodule.Quotient.mk (f v.1 - f 0)
    map_add' := fun u v => by
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
      have h := u.2 v.1
      have heq : (f (u.1 + v.1) - f 0) - ((f u.1 - f 0) + (f v.1 - f 0)) =
          (f (v.1 + u.1) - f v.1) - (f u.1 - f 0) := by
        rw [show u.1 + v.1 = v.1 + u.1 by abel]
        abel
      change (f (u.1 + v.1) - f 0) - ((f u.1 - f 0) + (f v.1 - f 0)) ∈ K
      rw [heq]
      exact h
    map_smul' := fun c v => by
      rcases zmod2_cases c with rfl | rfl
      · simp
      · simp }

private theorem mem_growSub_iff {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2))
    (K : Submodule (ZMod 2) (Fin t → ZMod 2)) (y : Fin t → ZMod 2) :
    y ∈ growSub f K ↔ Submodule.Quotient.mk (p := K) y ∈ LinearMap.range (quotShift f K) := by
  constructor
  · intro hy
    let S : Submodule (ZMod 2) (Fin t → ZMod 2) :=
      (LinearMap.range (quotShift f K)).comap K.mkQ
    have hle : growSub f K ≤ S := by
      refine sup_le ?_ ?_
      · intro z hz
        show K.mkQ z ∈ LinearMap.range (quotShift f K)
        have h0 : K.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero K).2 hz
        rw [h0]
        exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩
    exact hle hy
  · rintro ⟨⟨v, hv⟩, heq⟩
    have hdiff : (f v - f 0) - y ∈ K := (Submodule.Quotient.eq K).1 heq
    have hmem1 : y - (f v - f 0) ∈ K := by
      have := K.neg_mem hdiff
      rwa [neg_sub] at this
    have hmem2 : f v - f 0 ∈ Submodule.span (ZMod 2)
        ((fun value => f value - f 0) '' (dirsSub f K : Set (Fin g → ZMod 2))) :=
      Submodule.subset_span ⟨v, hv, rfl⟩
    have hsum := Submodule.add_mem_sup hmem1 hmem2
    rwa [sub_add_cancel] at hsum

private theorem card_growSub_eq {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2))
    (K : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    Nat.card ↥K * Nat.card (LinearMap.range (quotShift f K)) = Nat.card ↥(growSub f K) := by
  classical
  let K2 := growSub f K
  have hle : K ≤ K2 := le_sup_left
  let π : K2 →ₗ[ZMod 2] ((Fin t → ZMod 2) ⧸ K) := K.mkQ.comp K2.subtype
  have hrange : LinearMap.range π = LinearMap.range (quotShift f K) := by
    ext q
    induction q using Submodule.Quotient.induction_on with
    | H y =>
      constructor
      · rintro ⟨⟨z, hz⟩, hqz⟩
        have hmem : z ∈ K2 := hz
        rw [mem_growSub_iff] at hmem
        have hqeq : Submodule.Quotient.mk (p := K) z = Submodule.Quotient.mk (p := K) y := hqz
        rwa [← hqeq]
      · intro hq
        have hmem : y ∈ K2 := (mem_growSub_iff f K y).2 hq
        exact ⟨⟨y, hmem⟩, rfl⟩
  have hfib := linearMap_fiber_card π 0 (Submodule.zero_mem _)
  rw [hrange] at hfib
  have hker_eq : Nat.card {z : K2 // π z = 0} = Nat.card ↥K := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, (Submodule.Quotient.mk_eq_zero K).1 hz⟩
        invFun := fun ⟨z, hz⟩ => ⟨⟨z, hle hz⟩, (Submodule.Quotient.mk_eq_zero K).2 hz⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hker_eq] at hfib
  exact hfib

private theorem H_stabilize {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2)) :
    let H := fun j : ℕ => ((growSub f)^[j]) (⊥ : Submodule (ZMod 2) (Fin t → ZMod 2))
    H (t + 1) = H t := by
  intro H
  have hmono : ∀ j, H j ≤ H (j + 1) := by
    intro j
    show ((growSub f)^[j]) ⊥ ≤ ((growSub f)^[j + 1]) ⊥
    rw [Function.iterate_succ_apply']
    exact le_sup_left
  have hstick : ∀ k, H (k + 1) = H k → ∀ d, H (k + d) = H k := by
    intro k hk d
    induction d with
    | zero => rfl
    | succ d ihd =>
      have h1 : H (k + (d + 1)) = growSub f (H (k + d)) := by
        show ((growSub f)^[k + d + 1]) ⊥ = growSub f (((growSub f)^[k + d]) ⊥)
        exact Function.iterate_succ_apply' (growSub f) (k + d) ⊥
      rw [h1, ihd]
      exact (Function.iterate_succ_apply' (growSub f) k ⊥).symm.trans hk
  by_contra hne
  have hstrict : ∀ j ≤ t, H j < H (j + 1) := by
    intro j hj
    refine lt_of_le_of_ne (hmono j) fun heq => hne ?_
    have h1 := hstick j heq.symm (t - j)
    have h2 := hstick j heq.symm (t + 1 - j)
    rw [show j + (t - j) = t by omega] at h1
    rw [show j + (t + 1 - j) = t + 1 by omega] at h2
    exact h2.trans h1.symm
  have hdim : ∀ j ≤ t + 1, j ≤ Module.finrank (ZMod 2) (H j) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ihj =>
      intro hj
      have hlt : Module.finrank (ZMod 2) (H j) < Module.finrank (ZMod 2) (H (j + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict j (by omega))
      have hprev := ihj (by omega)
      omega
  have htop : Module.finrank (ZMod 2) (H (t + 1)) ≤ t := by
    calc Module.finrank (ZMod 2) (H (t + 1))
        ≤ Module.finrank (ZMod 2) (Fin t → ZMod 2) := Submodule.finrank_le _
      _ = t := by simp
  have hge := hdim (t + 1) (le_refl _)
  omega

private theorem fiber_count_aux {g t : ℕ} (f : (Fin g → ZMod 2) → (Fin t → ZMod 2)) :
    let H := fun j : ℕ => ((growSub f)^[j]) (⊥ : Submodule (ZMod 2) (Fin t → ZMod 2))
    ∀ (j : ℕ) (x : Fin g → ZMod 2) (y : Fin t → ZMod 2),
      let num := Nat.card {v : Fin g → ZMod 2 // v ∈ (dirsSub f (H j) : Set (Fin g → ZMod 2)) ∧ f (x + v) = y}
      (y - f x ∈ H (j + 1) → num * Nat.card ↥(H (j + 1)) = Nat.card ↥(dirsSub f (H j))) ∧
      (y - f x ∉ H (j + 1) → num = 0) := by
  intro H j
  have hnot : ∀ (k : ℕ) (x : Fin g → ZMod 2) (y : Fin t → ZMod 2),
      y - f x ∉ H (k + 1) →
      Nat.card {v : Fin g → ZMod 2 // v ∈ (dirsSub f (H k) : Set (Fin g → ZMod 2)) ∧ f (x + v) = y} = 0 := by
    intro k x y hny
    classical
    have hempty : IsEmpty {v : Fin g → ZMod 2 // v ∈ (dirsSub f (H k) : Set (Fin g → ZMod 2)) ∧ f (x + v) = y} := by
      refine ⟨fun ⟨v, hv, hfv⟩ => hny ?_⟩
      have h1 : (f (x + v) - f x) - (f v - f 0) ∈ H k := hv x
      have h2 : f v - f 0 ∈ Submodule.span (ZMod 2)
          ((fun value => f value - f 0) '' (dirsSub f (H k) : Set (Fin g → ZMod 2))) :=
        Submodule.subset_span ⟨v, hv, rfl⟩
      have hsum : (f (x + v) - f x) ∈ growSub f (H k) := by
        have := Submodule.add_mem_sup h1 h2
        rwa [sub_add_cancel] at this
      have heq : H (k + 1) = growSub f (H k) := Function.iterate_succ_apply' (growSub f) k ⊥
      rw [heq, ← hfv]
      exact hsum
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_eq_zero
  induction j with
  | zero =>
    intro x y
    refine ⟨fun hy => ?_, hnot 0 x y⟩
    classical
    have hH0 : H 0 = ⊥ := rfl
    have hH1 : H 1 = growSub f ⊥ := rfl
    let D0 := dirsSub f ⊥
    let ψ : D0 →ₗ[ZMod 2] ((Fin t → ZMod 2) ⧸ (⊥ : Submodule (ZMod 2) (Fin t → ZMod 2))) :=
      quotShift f ⊥
    have hmem : Submodule.Quotient.mk (p := (⊥ : Submodule (ZMod 2) (Fin t → ZMod 2))) (y - f x) ∈
        LinearMap.range ψ := (mem_growSub_iff f ⊥ (y - f x)).1 hy
    have hfib := linearMap_fiber_card ψ (Submodule.Quotient.mk (y - f x)) hmem
    have hcg := card_growSub_eq f (⊥ : Submodule (ZMod 2) (Fin t → ZMod 2))
    have hbot : Nat.card ↥(⊥ : Submodule (ZMod 2) (Fin t → ZMod 2)) = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨0, fun ⟨z, hz⟩ => Subtype.ext ((Submodule.mem_bot (ZMod 2)).1 hz)⟩
    rw [hbot, one_mul] at hcg
    rw [hcg] at hfib
    have heqv : Nat.card {v : Fin g → ZMod 2 // v ∈ (dirsSub f (H 0) : Set (Fin g → ZMod 2)) ∧ f (x + v) = y} =
        Nat.card {v : D0 // ψ v = Submodule.Quotient.mk (y - f x)} := by
      refine Nat.card_congr
        { toFun := fun ⟨v, hv, hfv⟩ => ⟨⟨v, hv⟩, by
            apply (Submodule.Quotient.eq ⊥).2
            have h0 := hv x
            rw [hH0, Submodule.mem_bot] at h0
            rw [Submodule.mem_bot, ← hfv]
            have := congrArg (fun z => -z) h0
            simpa [sub_eq_add_neg] using this⟩
          invFun := fun ⟨⟨v, hv⟩, hψ⟩ => ⟨v, hv, by
            have h1 : (f v - f 0) - (y - f x) = 0 :=
              (Submodule.mem_bot (ZMod 2)).1 ((Submodule.Quotient.eq ⊥).1 hψ)
            have h0 : (f (x + v) - f x) - (f v - f 0) = 0 :=
              (Submodule.mem_bot (ZMod 2)).1 (hv x)
            have h2 := congrArg₂ (· + ·) h0 h1
            simp only [add_zero] at h2
            have h3 : f (x + v) - y = 0 := by
              calc f (x + v) - y = ((f (x + v) - f x) - (f v - f 0)) + ((f v - f 0) - (y - f x)) := by abel
                _ = 0 := h2
            exact sub_eq_zero.1 h3⟩
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [heqv, hH1, hH0]
    exact hfib
  | succ j ih =>
    intro x y
    refine ⟨fun hy => ?_, hnot (j + 1) x y⟩
    classical
    let K0 := H j
    let K1 := H (j + 1)
    let K2 := H (j + 2)
    have hK1 : K1 = growSub f K0 := Function.iterate_succ_apply' (growSub f) j ⊥
    have hK2 : K2 = growSub f K1 := Function.iterate_succ_apply' (growSub f) (j + 1) ⊥
    have hK01 : K0 ≤ K1 := by rw [hK1]; exact le_sup_left
    let D0 := dirsSub f K0
    let D1 := dirsSub f K1
    have hD01 : D0 ≤ D1 := fun v hv x0 => hK01 (hv x0)
    let ψ : D1 →ₗ[ZMod 2] ((Fin t → ZMod 2) ⧸ K1) := quotShift f K1
    have hmem : Submodule.Quotient.mk (p := K1) (y - f x) ∈ LinearMap.range ψ := by
      change y - f x ∈ K2 at hy
      rw [hK2] at hy
      exact (mem_growSub_iff f K1 (y - f x)).1 hy
    have hT_eq : Nat.card {v : D1 // ψ v = Submodule.Quotient.mk (y - f x)} *
        Nat.card (LinearMap.range ψ) = Nat.card ↥D1 :=
      linearMap_fiber_card ψ (Submodule.Quotient.mk (y - f x)) hmem
    have hcg : Nat.card ↥K1 * Nat.card (LinearMap.range ψ) = Nat.card ↥K2 := by
      rw [hK2]
      exact card_growSub_eq f K1
    let T := {v : D1 // ψ v = Submodule.Quotient.mk (y - f x)}
    let S := {w : Fin g → ZMod 2 // w ∈ (D1 : Set (Fin g → ZMod 2)) ∧ f (x + w) = y}
    let P := {p : T × D0 // f (x + p.1.1.1 + p.2.1) = y}
    have hT_mem : ∀ v : T, y - f (x + v.1.1) ∈ K1 := by
      intro v
      have h1 : (f (x + v.1.1) - f x) - (f v.1.1 - f 0) ∈ K1 := v.1.2 x
      have h2 : (f v.1.1 - f 0) - (y - f x) ∈ K1 := (Submodule.Quotient.eq K1).1 v.2
      have hsum := K1.add_mem h1 h2
      have heq : ((f (x + v.1.1) - f x) - (f v.1.1 - f 0)) + ((f v.1.1 - f 0) - (y - f x)) =
          f (x + v.1.1) - y := by abel
      rw [heq] at hsum
      have hneg := K1.neg_mem hsum
      rwa [neg_sub] at hneg
    have hP_count1 : Nat.card P * Nat.card ↥K1 = Nat.card T * Nat.card ↥D0 := by
      have hcardP : Nat.card P = ∑ v : T,
          Nat.card {u : Fin g → ZMod 2 // u ∈ (D0 : Set (Fin g → ZMod 2)) ∧ f (x + v.1.1 + u) = y} := by
        rw [Nat.card_eq_fintype_card]
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset P))
          (t := (Finset.univ : Finset T))
          (f := fun p : P => p.1.1)
          (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ] at hfib
        rw [hfib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Nat.card_eq_fintype_card]
        have heqv : {p : P // p.1.1 = v} ≃
            {u : Fin g → ZMod 2 // u ∈ (D0 : Set (Fin g → ZMod 2)) ∧ f (x + v.1.1 + u) = y} :=
          { toFun := fun ⟨⟨⟨v', ⟨u, hu⟩⟩, hfu⟩, hv'⟩ => ⟨u, hu, by rw [← hv']; exact hfu⟩
            invFun := fun ⟨u, hu, hfu⟩ => ⟨⟨⟨v, ⟨u, hu⟩⟩, hfu⟩, rfl⟩
            left_inv := fun ⟨⟨⟨v', ⟨u, hu⟩⟩, hfu⟩, hv'⟩ => by subst hv'; rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        rw [← Fintype.card_congr heqv, Fintype.card_subtype]
      rw [hcardP, Finset.sum_mul]
      have hterm : ∀ v : T,
          Nat.card {u : Fin g → ZMod 2 // u ∈ (D0 : Set (Fin g → ZMod 2)) ∧ f (x + v.1.1 + u) = y} *
            Nat.card ↥K1 = Nat.card ↥D0 := fun v => (ih (x + v.1.1) y).1 (hT_mem v)
      rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Nat.card_eq_fintype_card]
    have hP_count2 : Nat.card P = Nat.card S * Nat.card ↥D0 := by
      rw [← Nat.card_prod]
      refine Nat.card_congr
        { toFun := fun ⟨⟨⟨⟨v, hv⟩, _⟩, ⟨u, hu⟩⟩, hfu⟩ =>
            ⟨⟨v + u, D1.add_mem hv (hD01 hu), by rw [← add_assoc]; exact hfu⟩, ⟨u, hu⟩⟩
          invFun := fun ⟨⟨w, hw, hfw⟩, ⟨u, hu⟩⟩ =>
            ⟨⟨⟨⟨w - u, D1.sub_mem hw (hD01 hu)⟩, by
              apply (Submodule.Quotient.eq K1).2
              have h1 : (f (x + (w - u)) - f x) - (f (w - u) - f 0) ∈ K1 :=
                (D1.sub_mem hw (hD01 hu)) x
              have h2 : y - f (x + (w - u)) ∈ K1 := by
                have ha : (f ((x + (w - u)) + u) - f (x + (w - u))) - (f u - f 0) ∈ K0 :=
                  hu (x + (w - u))
                have hb : f u - f 0 ∈ Submodule.span (ZMod 2)
                    ((fun value => f value - f 0) '' (dirsSub f K0 : Set (Fin g → ZMod 2))) :=
                  Submodule.subset_span ⟨u, hu, rfl⟩
                have hc : f ((x + (w - u)) + u) - f (x + (w - u)) ∈ K1 := by
                  rw [hK1]
                  have := Submodule.add_mem_sup ha hb
                  rwa [sub_add_cancel] at this
                have hxw : (x + (w - u)) + u = x + w := by abel
                rwa [hxw, hfw] at hc
              have h3 := K1.sub_mem (K1.neg_mem h1) h2
              have heq : -((f (x + (w - u)) - f x) - (f (w - u) - f 0)) - (y - f (x + (w - u))) =
                  (f (w - u) - f 0) - (y - f x) := by abel
              rwa [heq] at h3⟩, ⟨u, hu⟩⟩, by
                have hxw : x + (w - u) + u = x + w := by abel
                rw [hxw]; exact hfw⟩
          left_inv := fun ⟨⟨⟨⟨v, hv⟩, hψ⟩, ⟨u, hu⟩⟩, hfu⟩ => by
            apply Subtype.ext
            apply Prod.ext
            · apply Subtype.ext; apply Subtype.ext; exact add_sub_cancel_right v u
            · rfl
          right_inv := fun ⟨⟨w, hw, hfw⟩, ⟨u, hu⟩⟩ => by
            apply Prod.ext
            · apply Subtype.ext; exact sub_add_cancel w u
            · rfl }
    have hD0_pos : 0 < Nat.card ↥D0 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos_iff.2 ⟨0⟩
    have hSK1 : Nat.card S * Nat.card ↥K1 = Nat.card T := by
      have hmul : (Nat.card S * Nat.card ↥K1) * Nat.card ↥D0 = Nat.card T * Nat.card ↥D0 := by
        calc (Nat.card S * Nat.card ↥K1) * Nat.card ↥D0
            = (Nat.card S * Nat.card ↥D0) * Nat.card ↥K1 := by ring
          _ = Nat.card P * Nat.card ↥K1 := by rw [← hP_count2]
          _ = Nat.card T * Nat.card ↥D0 := hP_count1
      exact Nat.eq_of_mul_eq_mul_right hD0_pos hmul
    calc Nat.card S * Nat.card ↥K2
        = Nat.card S * (Nat.card ↥K1 * Nat.card (LinearMap.range ψ)) := by rw [← hcg]
      _ = (Nat.card S * Nat.card ↥K1) * Nat.card (LinearMap.range ψ) := by ring
      _ = Nat.card T * Nat.card (LinearMap.range ψ) := by rw [hSK1]
      _ = Nat.card ↥D1 := hT_eq

theorem main_aux (g t : ℕ) (f : (Fin g → ZMod 2) → (Fin t → ZMod 2)) :
    let F := ZMod 2
    let X := Fin g → F
    let Y := Fin t → F
    let dirs := fun H : Submodule F Y =>
      {v : X | ∀ x : X, (f (x+v) - f x) - (f v - f 0) ∈ H}
    let grow := fun prior : Submodule F Y =>
      prior ⊔ Submodule.span F ((fun value : X => f value - f 0) '' dirs prior)
    let H := fun j : ℕ => (grow^[j]) (⊥ : Submodule F Y)
    H (t+1) = H t ∧
    ∀ (j : ℕ) (x : X) (y : Y),
      let num := Nat.card {v : X // v ∈ dirs (H j) ∧ f (x+v) = y}
      (y - f x ∈ H (j+1) → num * Nat.card ↥(H (j+1)) = Nat.card ↥(dirs (H j))) ∧
      (y - f x ∉ H (j+1) → num = 0) := by
  exact ⟨H_stabilize f, fiber_count_aux f⟩

end Fiber

-- Adapted from the merged low-weight translation extractor in L_lib_629.
namespace Extractor

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private abbrev F := ZMod 2
private abbrev Vec (n : ℕ) := Fin n → F
private abbrev Mat (n : ℕ) := Fin n → Fin n → F

private def b2z (b : Bool) : F := if b then 1 else 0

private theorem z2_cases (x : F) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private theorem z2_add_self (x : F) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> decide

private theorem z2_sub_eq_add (x y : F) : x - y = x + y := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> decide

private theorem z2_eq_iff_add_eq_zero (x y : F) : x = y ↔ x + y = 0 := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> decide

private theorem b2z_decide_ne_zero (x : F) : b2z (decide (x ≠ 0)) = x := by
  rcases z2_cases x with rfl | rfl <;> decide

private theorem b2z_not (b : Bool) : b2z (!b) = 1 + b2z b := by
  cases b <;> decide

private theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_xor_gate (a b : Bool) :
    b2z ((a || b) && !(a && b)) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private def lowSet (n d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)

private theorem empty_mem_lowSet (n d : ℕ) : (∅ : Finset (Fin n)) ∈ lowSet n d := by
  simp [lowSet]

private theorem lowSet_card_pos (n d : ℕ) : 0 < (lowSet n d).card :=
  Finset.card_pos.mpr ⟨∅, empty_mem_lowSet n d⟩

private theorem mem_lowSet_of_subset {n d : ℕ} {S T : Finset (Fin n)}
    (hS : S ∈ lowSet n d) (hTS : T ⊆ S) : T ∈ lowSet n d := by
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact le_trans (Finset.card_le_card hTS) hS

private def ind {n : ℕ} (S : Finset (Fin n)) : Vec n :=
  fun i => if i ∈ S then 1 else 0

private def monom {n : ℕ} (S : Finset (Fin n)) (x : Vec n) : F :=
  ∏ i ∈ S, x i

private def evalPoly {n : ℕ} (d : ℕ) (c : Finset (Fin n) → F) (x : Vec n) : F :=
  ∑ S ∈ lowSet n d, c S * monom S x

private theorem monom_ind {n : ℕ} (U T : Finset (Fin n)) :
    monom U (ind T) = if U ⊆ T then 1 else 0 := by
  unfold monom ind
  by_cases h : U ⊆ T
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro i hi
    rw [ite_eq_left (h hi)]
  · rw [ite_eq_right h]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiU, hiT⟩ := h
    apply Finset.prod_eq_zero hiU
    rw [ite_eq_right hiT]

private def mobiusStep {n : ℕ} (i : Fin n) (a : Finset (Fin n) → F) (S : Finset (Fin n)) : F :=
  if i ∈ S then a S + a (S.erase i) else a S

private def mobiusFold {n : ℕ} (l : List (Fin n)) (g : Finset (Fin n) → F) : Finset (Fin n) → F :=
  l.foldl (fun a i => mobiusStep i a) g

private def mobius {n : ℕ} (g : Finset (Fin n) → F) : Finset (Fin n) → F :=
  mobiusFold (List.finRange n) g

private theorem mobiusFold_spec {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (g : Finset (Fin n) → F) (S : Finset (Fin n)) :
    mobiusFold l g S = ∑ T ∈ S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ l), g T := by
  induction l generalizing g with
  | nil =>
    simp only [mobiusFold, List.foldl_nil]
    have hfilt : S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ([] : List (Fin n))) = {S} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, List.not_mem_nil,
        imp_false, Finset.mem_sdiff, not_and, not_not]
      constructor
      · intro ⟨hTS, hST⟩
        exact Finset.Subset.antisymm hTS (fun r hr => hST r hr)
      · intro h; subst h; exact ⟨Finset.Subset.rfl, fun _ h => h⟩
    rw [hfilt, Finset.sum_singleton]
  | cons i ls ih =>
    have hni : i ∉ ls := (List.nodup_cons.mp hl).1
    have hls : ls.Nodup := (List.nodup_cons.mp hl).2
    simp only [mobiusFold, List.foldl_cons]
    change mobiusFold ls (mobiusStep i g) S = _
    rw [ih hls (mobiusStep i g)]
    by_cases hiS : i ∈ S
    · have hA : ∀ T ∈ S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls), i ∈ T := by
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        by_contra hiT
        exact hni (hT.2 i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩))
      have hsum1 : ∑ T ∈ S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls), mobiusStep i g T =
          (∑ T ∈ S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls), g T) +
          (∑ T ∈ S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls), g (T.erase i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T hT => ?_
        simp only [mobiusStep, ite_eq_left (hA T hT)]
      rw [hsum1]
      let A := S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls)
      let B := S.powerset.filter (fun T => (∀ r, r ∈ S \ T → r ∈ i :: ls) ∧ i ∉ T)
      have hsum2 : ∑ T ∈ A, g (T.erase i) = ∑ T ∈ B, g T := by
        refine Finset.sum_bij (fun T _ => T.erase i) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [A, B, Finset.mem_filter, Finset.mem_powerset, List.mem_cons] at hT ⊢
          refine ⟨Finset.Subset.trans (Finset.erase_subset i T) hT.1, ⟨?_, Finset.notMem_erase i T⟩⟩
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_erase, not_and] at hr
          by_cases hri : r = i
          · exact Or.inl hri
          · exact Or.inr (hT.2 r (Finset.mem_sdiff.mpr ⟨hr.1, fun h => hr.2 hri h⟩))
        · intro T1 hT1 T2 hT2 heq
          have hi1 : i ∈ T1 := hA T1 hT1
          have hi2 : i ∈ T2 := hA T2 hT2
          rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
        · intro T hT
          simp only [B, Finset.mem_filter, Finset.mem_powerset, List.mem_cons] at hT
          refine ⟨insert i T, ?_, Finset.erase_insert hT.2.2⟩
          simp only [A, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset hiS hT.1, ?_⟩
          intro r hr
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hr
          rcases hT.2.1 r (Finset.mem_sdiff.mpr ⟨hr.1, hr.2.2⟩) with rfl | hls'
          · exact False.elim (hr.2.1 rfl)
          · exact hls'
        · intro _ _; rfl
      rw [hsum2, ← Finset.sum_union]
      · congr 1
        ext T
        simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset, List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · exact ⟨h1, fun r hr => Or.inr (h2 r hr)⟩
          · exact ⟨h1, h2⟩
        · intro ⟨h1, h2⟩
          by_cases hiT : i ∈ T
          · left
            refine ⟨h1, fun r hr => ?_⟩
            rcases h2 r hr with rfl | hls'
            · exact False.elim ((Finset.mem_sdiff.mp hr).2 hiT)
            · exact hls'
          · right
            exact ⟨h1, h2, hiT⟩
      · rw [Finset.disjoint_left]
        intro T hTA hTB
        have hiT : i ∈ T := hA T hTA
        simp only [B, Finset.mem_filter] at hTB
        exact hTB.2.2 hiT
    · have hfilt : S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ ls) =
          S.powerset.filter (fun T => ∀ r, r ∈ S \ T → r ∈ i :: ls) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, List.mem_cons]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨h1, fun r hr => Or.inr (h2 r hr)⟩
        · intro ⟨h1, h2⟩
          refine ⟨h1, fun r hr => ?_⟩
          rcases h2 r hr with rfl | hls'
          · exact False.elim (hiS (Finset.mem_sdiff.mp hr).1)
          · exact hls'
      rw [← hfilt]
      refine Finset.sum_congr rfl fun T hT => ?_
      simp only [Finset.mem_filter, Finset.mem_powerset] at hT
      have hiT : i ∉ T := fun h => hiS (hT.1 h)
      simp only [mobiusStep, ite_eq_right hiT]

private theorem mobius_eq_sum {n : ℕ} (g : Finset (Fin n) → F) (S : Finset (Fin n)) :
    mobius g S = ∑ T ∈ S.powerset, g T := by
  unfold mobius
  rw [mobiusFold_spec (List.finRange n) (List.nodup_finRange n) g S]
  congr 1
  ext T
  simp [List.mem_finRange]

private theorem mobius_recover {n d : ℕ} {f : Vec n → F} {c : Finset (Fin n) → F}
    (hf : ∀ x, f x = evalPoly d c x) {S : Finset (Fin n)} (hS : S ∈ lowSet n d) :
    mobius (fun T => f (ind T)) S = c S := by
  rw [mobius_eq_sum]
  have hterm : ∀ T ∈ S.powerset, f (ind T) = ∑ U ∈ T.powerset, c U := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [hf (ind T)]
    unfold evalPoly
    have hsub : T.powerset ⊆ lowSet n d := by
      intro U hU
      rw [Finset.mem_powerset] at hU
      exact mem_lowSet_of_subset hS (Finset.Subset.trans hU hT)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mem_powerset] at hU
      rw [monom_ind, ite_eq_left hU, mul_one]
    · intro U _ hUn
      rw [Finset.mem_powerset] at hUn
      rw [monom_ind, ite_eq_right hUn, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  have hswap : (∑ T ∈ S.powerset, ∑ U ∈ T.powerset, c U) =
      ∑ U ∈ S.powerset, ∑ T ∈ S.powerset.filter (fun T => U ⊆ T), c U := by
    have h1 : ∀ T ∈ S.powerset, (∑ U ∈ T.powerset, c U) =
        ∑ U ∈ S.powerset, if U ⊆ T then c U else 0 := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      congr 1
      ext U
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.Subset.trans h hT, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ U ∈ S.powerset,
      (∑ _T ∈ S.powerset.filter (fun T => U ⊆ T), c U) = if U = S then c S else 0 := by
    intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S.powerset.filter (fun T => U ⊆ T)).card = (S \ U).powerset.card := by
      refine Finset.card_bij (fun T _ => T \ U) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
      · intro T1 hT1 T2 hT2 heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT1 hT2
        rw [← Finset.union_sdiff_of_subset hT1.2, ← Finset.union_sdiff_of_subset hT2.2, heq]
      · intro V hV
        rw [Finset.mem_powerset] at hV
        refine ⟨U ∪ V, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hU (Finset.Subset.trans hV Finset.sdiff_subset), Finset.subset_union_left⟩
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxU | hxV, hnxU⟩
            · exact False.elim (hnxU hxU)
            · exact hxV
          · intro hxV
            exact ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hV hxV)).2⟩
    rw [hcard, Finset.card_powerset]
    by_cases hUS : U = S
    · subst hUS
      simp
    · rw [ite_eq_right hUS]
      have hne : (S \ U).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hUS (Finset.Subset.antisymm hU hemp)
      have hpos : 0 < (S \ U).card := Finset.card_pos.mpr hne
      have h2 : ((2 ^ (S \ U).card : ℕ) : F) = 0 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
        have hzero : (2 : F) = 0 := by decide
        rw [hzero, mul_zero]
      rw [h2, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  simp

private theorem evalPoly_eq_iff {n d : ℕ} {c1 c2 : Finset (Fin n) → F} :
    (∀ x, evalPoly d c1 x = evalPoly d c2 x) ↔ (∀ S ∈ lowSet n d, c1 S = c2 S) := by
  constructor
  · intro h S hS
    have h1 := mobius_recover (f := evalPoly d c1) (c := c1) (fun _ => rfl) hS
    have h2 := mobius_recover (f := evalPoly d c1) (c := c2) h hS
    rw [← h1, h2]
  · intro h x
    unfold evalPoly
    exact Finset.sum_congr rfl fun S hS => by rw [h S hS]

private def shiftCoord {n : ℕ} (d : ℕ) (r : Fin n) (b : F) (c : Finset (Fin n) → F)
    (S : Finset (Fin n)) : F :=
  c S + if r ∉ S ∧ insert r S ∈ lowSet n d then b * c (insert r S) else 0

private def shiftFold {n : ℕ} (d : ℕ) (l : List (Fin n)) (v : Vec n) (c : Finset (Fin n) → F) :
    Finset (Fin n) → F :=
  l.foldl (fun a r => shiftCoord d r (v r) a) c

private def shiftVec {n : ℕ} (d : ℕ) (v : Vec n) (c : Finset (Fin n) → F) : Finset (Fin n) → F :=
  shiftFold d (List.finRange n) v c

private theorem evalPoly_shiftCoord {n : ℕ} (d : ℕ) (r : Fin n) (b : F)
    (c : Finset (Fin n) → F) (x : Vec n) :
    evalPoly d (shiftCoord d r b c) x = evalPoly d c (fun i => x i + if i = r then b else 0) := by
  rcases z2_cases b with rfl | rfl
  · have hsc : ∀ S, shiftCoord d r 0 c S = c S := fun S => by simp [shiftCoord]
    unfold evalPoly
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hsc S]
    congr 1
    unfold monom
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ite_self, add_zero]
  · unfold evalPoly shiftCoord
    have hleft : (∑ S ∈ lowSet n d,
        (c S + if r ∉ S ∧ insert r S ∈ lowSet n d then (1 : F) * c (insert r S) else 0) * monom S x) =
        (∑ S ∈ lowSet n d, c S * monom S x) +
        (∑ S ∈ (lowSet n d).filter (fun S => r ∉ S ∧ insert r S ∈ lowSet n d),
          c (insert r S) * monom S x) := by
      simp only [one_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> simp
    rw [hleft]
    have hmonom_r : ∀ S : Finset (Fin n),
        monom S (fun i => x i + if i = r then (1 : F) else 0) =
          monom S x + if r ∈ S then monom (S.erase r) x else 0 := by
      intro S
      unfold monom
      by_cases hr : r ∈ S
      · rw [ite_eq_left hr, ← Finset.mul_prod_erase S _ hr, ite_eq_left rfl]
        have hrest : (∏ i ∈ S.erase r, (x i + if i = r then (1 : F) else 0)) =
            ∏ i ∈ S.erase r, x i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hi), add_zero]
        rw [hrest, add_mul, one_mul, Finset.mul_prod_erase S x hr]
      · rw [ite_eq_right hr, add_zero]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ r := fun h => hr (h ▸ hi)
        dsimp only
        rw [ite_eq_right hne, add_zero]
    have hright : (∑ S ∈ lowSet n d, c S * monom S (fun i => x i + if i = r then (1 : F) else 0)) =
        (∑ S ∈ lowSet n d, c S * monom S x) +
        (∑ S ∈ (lowSet n d).filter (fun S => r ∈ S), c S * monom (S.erase r) x) := by
      have h1 : ∀ S ∈ lowSet n d,
          c S * monom S (fun i => x i + if i = r then (1 : F) else 0) =
            c S * monom S x + if r ∈ S then c S * monom (S.erase r) x else 0 := by
        intro S _
        rw [hmonom_r S, mul_add]
        congr 1
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_filter]
    rw [hright]
    congr 1
    refine Finset.sum_bij (fun S _ => insert r S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter] at hS ⊢
      exact ⟨hS.2.2, Finset.mem_insert_self r S⟩
    · intro S1 hS1 S2 hS2 heq
      simp only [Finset.mem_filter] at hS1 hS2
      have := congrArg (fun T => T.erase r) heq
      simpa [Finset.erase_insert hS1.2.1, Finset.erase_insert hS2.2.1] using this
    · intro T hT
      simp only [Finset.mem_filter] at hT
      refine ⟨T.erase r, ?_, Finset.insert_erase hT.2⟩
      simp only [Finset.mem_filter]
      exact ⟨mem_lowSet_of_subset hT.1 (Finset.erase_subset r T),
        Finset.notMem_erase r T, by rw [Finset.insert_erase hT.2]; exact hT.1⟩
    · intro S hS
      simp only [Finset.mem_filter] at hS
      rw [Finset.erase_insert hS.2.1]

private theorem evalPoly_shiftFold {n : ℕ} (d : ℕ) (l : List (Fin n)) (hl : l.Nodup)
    (v : Vec n) (c : Finset (Fin n) → F) (x : Vec n) :
    evalPoly d (shiftFold d l v c) x =
      evalPoly d c (fun i => x i + if i ∈ l then v i else 0) := by
  induction l generalizing c x with
  | nil =>
    simp [shiftFold]
  | cons r ls ih =>
    have hnr : r ∉ ls := (List.nodup_cons.mp hl).1
    have hls : ls.Nodup := (List.nodup_cons.mp hl).2
    simp only [shiftFold, List.foldl_cons]
    change evalPoly d (shiftFold d ls v (shiftCoord d r (v r) c)) x = _
    rw [ih hls (shiftCoord d r (v r) c) x, evalPoly_shiftCoord]
    congr 1
    funext i
    simp only [List.mem_cons]
    by_cases hir : i = r
    · subst hir
      simp [hnr]
    · simp [hir]

private theorem evalPoly_shiftVec {n : ℕ} (d : ℕ) (v : Vec n) (c : Finset (Fin n) → F) (x : Vec n) :
    evalPoly d (shiftVec d v c) x = evalPoly d c (x + v) := by
  unfold shiftVec
  rw [evalPoly_shiftFold d (List.finRange n) (List.nodup_finRange n) v c x]
  congr 1
  funext i
  simp [List.mem_finRange]

private theorem shiftCoord_preserves_top {n : ℕ} (d k : ℕ) (r : Fin n) (b : F)
    {a : Finset (Fin n) → F} (ha : ∀ S ∈ lowSet n d, k < S.card → a S = 0) :
    (∀ S ∈ lowSet n d, k < S.card → shiftCoord d r b a S = 0) ∧
    (∀ S ∈ lowSet n d, S.card = k → shiftCoord d r b a S = a S) := by
  constructor
  · intro S hS hk
    unfold shiftCoord
    rw [ha S hS hk, zero_add]
    split_ifs with h
    · have hcard : k < (insert r S).card := by rw [Finset.card_insert_of_notMem h.1]; omega
      rw [ha (insert r S) h.2 hcard, mul_zero]
    · rfl
  · intro S hS hk
    unfold shiftCoord
    split_ifs with h
    · have hcard : k < (insert r S).card := by rw [Finset.card_insert_of_notMem h.1]; omega
      rw [ha (insert r S) h.2 hcard, mul_zero, add_zero]
    · simp

private theorem shiftFold_preserves_top {n : ℕ} (d k : ℕ) (l : List (Fin n)) (v : Vec n)
    {a : Finset (Fin n) → F} (ha : ∀ S ∈ lowSet n d, k < S.card → a S = 0) :
    (∀ S ∈ lowSet n d, k < S.card → shiftFold d l v a S = 0) ∧
    (∀ S ∈ lowSet n d, S.card = k → shiftFold d l v a S = a S) := by
  induction l generalizing a with
  | nil => exact ⟨ha, fun _ _ _ => rfl⟩
  | cons r ls ih =>
    have hstep := shiftCoord_preserves_top d k r (v r) ha
    have hrest := ih hstep.1
    refine ⟨fun S hS hk => ?_, fun S hS hk => ?_⟩
    · change shiftFold d ls v (shiftCoord d r (v r) a) S = 0
      exact hrest.1 S hS hk
    · change shiftFold d ls v (shiftCoord d r (v r) a) S = a S
      rw [hrest.2 S hS hk, hstep.2 S hS hk]

private theorem shiftVec_preserves_top {n : ℕ} (d k : ℕ) (v : Vec n)
    {a : Finset (Fin n) → F} (ha : ∀ S ∈ lowSet n d, k < S.card → a S = 0) :
    (∀ S ∈ lowSet n d, k < S.card → shiftVec d v a S = 0) ∧
    (∀ S ∈ lowSet n d, S.card = k → shiftVec d v a S = a S) :=
  shiftFold_preserves_top d k (List.finRange n) v ha

private def delta {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (v : Vec n)
    (j : Fin t) (S : Finset (Fin n)) : F :=
  shiftVec d v (c j) S + c j S

private theorem evalPoly_delta {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F)
    (v : Vec n) (j : Fin t) (x : Vec n) :
    evalPoly d (delta d c v j) x = evalPoly d (c j) (x + v) + evalPoly d (c j) x := by
  rw [← evalPoly_shiftVec]
  unfold evalPoly delta
  simp only [add_mul, Finset.sum_add_distrib]

private theorem delta_zero {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F)
    (j : Fin t) {S : Finset (Fin n)} (hS : S ∈ lowSet n d) :
    delta d c 0 j S = 0 := by
  have hev : ∀ x, evalPoly d (delta d c 0 j) x = evalPoly d (fun _ => 0) x := by
    intro x
    rw [evalPoly_delta, add_zero, z2_add_self]
    simp [evalPoly]
  exact (evalPoly_eq_iff.mp hev) S hS

private theorem delta_add_eq {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F)
    (v w : Vec n) (j : Fin t) {S : Finset (Fin n)} (hS : S ∈ lowSet n d) :
    delta d c (v + w) j S = shiftVec d v (delta d c w j) S + delta d c v j S := by
  have hev : ∀ x, evalPoly d (delta d c (v + w) j) x =
      evalPoly d (fun T => shiftVec d v (delta d c w j) T + delta d c v j T) x := by
    intro x
    have hrhs : evalPoly d (fun T => shiftVec d v (delta d c w j) T + delta d c v j T) x =
        evalPoly d (shiftVec d v (delta d c w j)) x + evalPoly d (delta d c v j) x := by
      unfold evalPoly
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hrhs, evalPoly_shiftVec, evalPoly_delta, evalPoly_delta, evalPoly_delta]
    have hassoc : x + (v + w) = (x + v) + w := (add_assoc x v w).symm
    rw [hassoc]
    have hcancel : evalPoly d (c j) (x + v) + evalPoly d (c j) (x + v) = 0 := z2_add_self _
    calc evalPoly d (c j) (x + v + w) + evalPoly d (c j) x
        = evalPoly d (c j) (x + v + w) + (evalPoly d (c j) (x + v) + evalPoly d (c j) (x + v)) +
            evalPoly d (c j) x := by rw [hcancel, add_zero]
      _ = (evalPoly d (c j) (x + v + w) + evalPoly d (c j) (x + v)) +
            (evalPoly d (c j) (x + v) + evalPoly d (c j) x) := by ring
  exact (evalPoly_eq_iff.mp hev) S hS

private def DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ) : Set (Vec n) :=
  {v | ∀ j : Fin t, ∀ S ∈ lowSet n d, k < S.card → delta d c v j S = 0}

private theorem zero_mem_DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ) :
    (0 : Vec n) ∈ DegSub d c k := by
  intro j S hS _
  exact delta_zero d c j hS

private theorem add_mem_DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ)
    {v w : Vec n} (hv : v ∈ DegSub d c k) (hw : w ∈ DegSub d c k) :
    v + w ∈ DegSub d c k := by
  intro j S hS hk
  rw [delta_add_eq d c v w j hS]
  have h1 := (shiftVec_preserves_top d k v (hw j)).1 S hS hk
  rw [h1, hv j S hS hk, zero_add]

private theorem smul_mem_DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ)
    (a : F) {v : Vec n} (hv : v ∈ DegSub d c k) : (fun i => a * v i) ∈ DegSub d c k := by
  rcases z2_cases a with rfl | rfl
  · have hfun : (fun i => (0 : F) * v i) = (0 : Vec n) := by funext i; exact zero_mul _
    rw [hfun]; exact zero_mem_DegSub d c k
  · have hfun : (fun i => (1 : F) * v i) = v := by funext i; exact one_mul _
    rw [hfun]; exact hv

private theorem delta_add_on_DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ)
    {v w : Vec n} (hw : w ∈ DegSub d c k) (j : Fin t) {S : Finset (Fin n)}
    (hS : S ∈ lowSet n d) (hk : S.card = k) :
    delta d c (v + w) j S = delta d c v j S + delta d c w j S := by
  rw [delta_add_eq d c v w j hS, (shiftVec_preserves_top d k v (hw j)).2 S hS hk, add_comm]

private theorem delta_sum_on_DegSub {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (k : ℕ)
    {ι : Type*} (s : Finset ι) (u : ι → F) (b : ι → Vec n) (hb : ∀ r ∈ s, b r ∈ DegSub d c k) :
    (fun i => ∑ r ∈ s, u r * b r i) ∈ DegSub d c k ∧
    ∀ j : Fin t, ∀ S ∈ lowSet n d, S.card = k →
      delta d c (fun i => ∑ r ∈ s, u r * b r i) j S = ∑ r ∈ s, u r * delta d c (b r) j S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hfun : (fun i : Fin n => ∑ r ∈ (∅ : Finset ι), u r * b r i) = (0 : Vec n) := by
      funext i; simp
    rw [hfun]
    refine ⟨zero_mem_DegSub d c k, fun j S hS _ => ?_⟩
    rw [Finset.sum_empty]
    exact delta_zero d c j hS
  | @insert a s has ih =>
    have hba : b a ∈ DegSub d c k := hb a (Finset.mem_insert_self a s)
    have hrest := ih (fun r hr => hb r (Finset.mem_insert_of_mem hr))
    have hsplit : (fun i => ∑ r ∈ insert a s, u r * b r i) =
        (fun i => u a * b a i) + (fun i => ∑ r ∈ s, u r * b r i) := by
      funext i; simp [Finset.sum_insert has]
    rw [hsplit]
    have hua : (fun i => u a * b a i) ∈ DegSub d c k := smul_mem_DegSub d c k (u a) hba
    refine ⟨add_mem_DegSub d c k hua hrest.1, fun j S hS hk => ?_⟩
    rw [delta_add_on_DegSub d c k hrest.1 j hS hk, hrest.2 j S hS hk, Finset.sum_insert has]
    congr 1
    have hsc : delta d c (fun i => u a * b a i) j S = u a * delta d c (b a) j S := by
      rcases z2_cases (u a) with h0 | h1
      · rw [h0]
        have hfun : (fun i => (0 : F) * b a i) = (0 : Vec n) := by funext i; simp
        rw [hfun, zero_mul]
        exact delta_zero d c j hS
      · rw [h1]
        have hfun : (fun i => (1 : F) * b a i) = b a := by funext i; simp
        rw [hfun, one_mul]
    exact hsc

private theorem mem_DegSub_top {n t : ℕ} (d : ℕ) (c : Fin t → Finset (Fin n) → F) (v : Vec n) :
    v ∈ DegSub d c (min d n) := by
  intro j S hS hk
  simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  have hle : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  omega

private theorem mem_DegSub_zero_iff {n t : ℕ} (d : ℕ) {f : Vec n → (Fin t → F)}
    {c : Fin t → Finset (Fin n) → F} (hf : ∀ j x, f x j = evalPoly d (c j) x)
    (v : Vec n) (a : Fin t → F) :
    (∀ x, f (x + v) = f x + a) ↔ (v ∈ DegSub d c 0 ∧ ∀ j, delta d c v j ∅ = a j) := by
  constructor
  · intro h
    have hconst : ∀ j x, evalPoly d (delta d c v j) x = evalPoly d (fun S => if S = ∅ then a j else 0) x := by
      intro j x
      rw [evalPoly_delta, ← hf j (x + v), ← hf j x]
      have hx := congrFun (h x) j
      simp only [Pi.add_apply] at hx
      rw [hx]
      have hleft : f x j + a j + f x j = a j := by
        calc f x j + a j + f x j = (f x j + f x j) + a j := by ring
          _ = a j := by rw [z2_add_self, zero_add]
      rw [hleft]
      unfold evalPoly
      rw [Finset.sum_eq_single ∅]
      · simp [monom]
      · intro S _ hne; simp [hne]
      · intro hno; exact False.elim (hno (empty_mem_lowSet n d))
    have hcoeff : ∀ j, ∀ S ∈ lowSet n d, delta d c v j S = if S = ∅ then a j else 0 :=
      fun j => evalPoly_eq_iff.mp (hconst j)
    refine ⟨?_, ?_⟩
    · intro j S hS hpos
      have hne : S ≠ ∅ := Finset.card_pos.mp hpos |>.ne_empty
      rw [hcoeff j S hS, ite_eq_right hne]
    · intro j
      simpa using hcoeff j ∅ (empty_mem_lowSet n d)
  · rintro ⟨hv, ha⟩ x
    funext j
    simp only [Pi.add_apply]
    have hdiff : f (x + v) j + f x j = a j := by
      rw [hf j (x + v), hf j x, ← evalPoly_delta]
      unfold evalPoly
      rw [Finset.sum_eq_single ∅]
      · simp [monom, ha j]
      · intro S hS hne
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hv j S hS hpos, zero_mul]
      · intro hno; exact False.elim (hno (empty_mem_lowSet n d))
    calc f (x + v) j = (f (x + v) j + f x j) + f x j := by
          calc f (x + v) j = f (x + v) j + (f x j + f x j) := by rw [z2_add_self, add_zero]
            _ = (f (x + v) j + f x j) + f x j := by ring
      _ = a j + f x j := by rw [hdiff]
      _ = f x j + a j := by ring

private def dot {n : ℕ} (a b : Vec n) : F := ∑ i : Fin n, a i * b i

private def matVec {n : ℕ} (M : Mat n) (v : Vec n) : Vec n :=
  fun i => ∑ j : Fin n, M i j * v j

private def matMul {n : ℕ} (A B : Mat n) : Mat n :=
  fun i j => ∑ k : Fin n, A i k * B k j

private def matId (n : ℕ) : Mat n :=
  fun i j => if i = j then 1 else 0

private def matTrans {n : ℕ} (A : Mat n) : Mat n :=
  fun i j => A j i

private theorem matVec_matMul {n : ℕ} (A B : Mat n) (v : Vec n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem matVec_id {n : ℕ} (v : Vec n) : matVec (matId n) v = v := by
  funext i
  unfold matVec matId
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ i))

private theorem matMul_trans {n : ℕ} (A B : Mat n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  refine Finset.sum_congr rfl fun k _ => by ring

private def IsUpperEchelon {n : ℕ} (E : Mat n) : Prop :=
  (∀ p q : Fin n, q.val < p.val → E p q = 0) ∧
  (∀ p : Fin n, E p p = 0 → ∀ q : Fin n, E p q = 0)

private def IsRREF {n : ℕ} (R : Mat n) : Prop :=
  IsUpperEchelon R ∧ ∀ i p : Fin n, i ≠ p → R p p = 1 → R i p = 0

private def InRowSpan {n : ℕ} (E : Mat n) (v : Vec n) : Prop :=
  ∃ α : Vec n, v = fun q => ∑ i : Fin n, α i * E i q

private theorem zero_inRowSpan {n : ℕ} (E : Mat n) : InRowSpan E 0 :=
  ⟨0, by funext q; simp⟩

private theorem row_inRowSpan {n : ℕ} (E : Mat n) (i : Fin n) : InRowSpan E (E i) := by
  refine ⟨fun k => if k = i then 1 else 0, ?_⟩
  funext q
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hne; simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ i))

private theorem sum_inRowSpan {n : ℕ} {E : Mat n} {u v : Vec n}
    (hu : InRowSpan E u) (hv : InRowSpan E v) : InRowSpan E (u + v) := by
  obtain ⟨α, rfl⟩ := hu
  obtain ⟨β, rfl⟩ := hv
  refine ⟨α + β, ?_⟩
  funext q
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem smul_inRowSpan {n : ℕ} {E : Mat n} (a : F) {u : Vec n}
    (hu : InRowSpan E u) : InRowSpan E (fun q => a * u q) := by
  obtain ⟨α, rfl⟩ := hu
  refine ⟨fun i => a * α i, ?_⟩
  funext q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem dot_eq_zero_of_inRowSpan {n : ℕ} {E : Mat n} {v u : Vec n}
    (hv : InRowSpan E v) (hE : ∀ i : Fin n, dot (E i) u = 0) : dot v u = 0 := by
  obtain ⟨α, rfl⟩ := hv
  unfold dot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : (∑ q : Fin n, α i * E i q * u q) = α i * dot (E i) u := by
    unfold dot
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  rw [h1, hE i, mul_zero]

private def eStep {n : ℕ} (p : Fin n) (Ew : Mat n × Vec n) : Mat n × Vec n :=
  let E := Ew.1
  let w := Ew.2
  let hit := w p
  let place := hit * (1 + E p p)
  let notPlace := 1 + place
  (fun i q => if i = p then E p q + place * w q else E i q,
   fun q => notPlace * (w q + hit * E p q))

private def insertRowFold {n : ℕ} (k : ℕ) (hk : k ≤ n) (Ew : Mat n × Vec n) : Mat n × Vec n :=
  match k with
  | 0 => Ew
  | k' + 1 => eStep ⟨k', by omega⟩ (insertRowFold k' (by omega) Ew)

private def insertRow {n : ℕ} (E : Mat n) (w : Vec n) : Mat n :=
  (insertRowFold n le_rfl (E, w)).1

private def insertRows {n : ℕ} (rows : List (Vec n)) : Mat n :=
  rows.foldl insertRow (fun _ _ => 0)

private def backStep {n : ℕ} (p : Fin n) (R : Mat n) : Mat n :=
  fun i q => if i.val < p.val then R i q + R i p * R p q else R i q

private def backFold {n : ℕ} (k : ℕ) (hk : k ≤ n) (R : Mat n) : Mat n :=
  match k with
  | 0 => R
  | k' + 1 => backFold k' (by omega) (backStep ⟨k', by omega⟩ R)

private def rref {n : ℕ} (rows : List (Vec n)) : Mat n :=
  backFold n le_rfl (insertRows rows)

private def InRowSpanPlus {n : ℕ} (E : Mat n) (w : Vec n) (v : Vec n) : Prop :=
  ∃ (a : F) (u : Vec n), InRowSpan E u ∧ v = fun q => a * w q + u q

private theorem eStep_spec {n : ℕ} (p : Fin n) (E : Mat n) (w : Vec n)
    (hE : IsUpperEchelon E) (hw : ∀ q : Fin n, q.val < p.val → w q = 0) :
    let res := eStep p (E, w)
    IsUpperEchelon res.1 ∧
    (∀ q : Fin n, q.val < p.val + 1 → res.2 q = 0) ∧
    (∀ v : Vec n, InRowSpanPlus res.1 res.2 v ↔ InRowSpanPlus E w v) := by
  dsimp only [eStep]
  generalize hwp : w p = hit
  generalize hEpp : E p p = epp
  rcases z2_cases hit with rfl | rfl <;> rcases z2_cases epp with rfl | rfl
  ·
    have hE' : (fun i q => if i = p then E p q + (0 : F) * (1 + 0) * w q else E i q) = E := by
      funext i q; split_ifs with h <;> simp [h]
    have hw'_pt : ∀ q, (1 + (0 : F) * (1 + 0)) * (w q + 0 * E p q) = w q := fun q => by simp
    have hw' : (fun q => (1 + (0 : F) * (1 + 0)) * (w q + 0 * E p q)) = w := funext hw'_pt
    rw [hE', hw']
    refine ⟨hE, fun q hq => ?_, fun _ => Iff.rfl⟩
    rw [hw'_pt q]
    by_cases hlt : q.val < p.val
    · exact hw q hlt
    · have hqp : q = p := Fin.ext (by omega)
      subst hqp; exact hwp
  ·
    have hE' : (fun i q => if i = p then E p q + (0 : F) * (1 + 1) * w q else E i q) = E := by
      funext i q; split_ifs with h <;> simp [h]
    have hw'_pt : ∀ q, (1 + (0 : F) * (1 + 1)) * (w q + 0 * E p q) = w q := fun q => by simp
    have hw' : (fun q => (1 + (0 : F) * (1 + 1)) * (w q + 0 * E p q)) = w := funext hw'_pt
    rw [hE', hw']
    refine ⟨hE, fun q hq => ?_, fun _ => Iff.rfl⟩
    rw [hw'_pt q]
    by_cases hlt : q.val < p.val
    · exact hw q hlt
    · have hqp : q = p := Fin.ext (by omega)
      subst hqp; exact hwp
  ·
    have hEp0 : ∀ q : Fin n, E p q = 0 := hE.2 p hEpp
    have hE' : (fun i q => if i = p then E p q + (1 : F) * (1 + 0) * w q else E i q) =
        fun i q => if i = p then w q else E i q := by
      funext i q; split_ifs with h
      · subst h; rw [hEp0 q]; ring
      · rfl
    have hw'_pt : ∀ q, (1 + (1 : F) * (1 + 0)) * (w q + 1 * E p q) = 0 := fun q => by
      have h2 : (1 : F) + 1 * (1 + 0) = 0 := by decide
      rw [h2, zero_mul]
    have hw' : (fun q => (1 + (1 : F) * (1 + 0)) * (w q + 1 * E p q)) = 0 := funext hw'_pt
    rw [hE', hw']
    refine ⟨?_, fun q _ => hw'_pt q, ?_⟩
    · constructor
      · intro i q hqi
        by_cases hip : i = p
        · subst hip; simpa using hw q hqi
        · simp [hip, hE.1 i q hqi]
      · intro i hii q
        by_cases hip : i = p
        · subst hip
          simp only [↓reduceIte] at hii
          rw [hwp] at hii
          exact absurd hii (by decide)
        · simp only [hip, ↓reduceIte] at hii ⊢
          exact hE.2 i hii q
    · intro v
      constructor
      · rintro ⟨a, u, ⟨α, rfl⟩, rfl⟩
        refine ⟨α p, fun q => ∑ i : Fin n, (if i = p then 0 else α i) * E i q, ⟨fun i => if i = p then 0 else α i, rfl⟩, ?_⟩
        funext q
        simp only [Pi.zero_apply, mul_zero, zero_add]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        simp only [↓reduceIte, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ p := Finset.ne_of_mem_erase hi
        simp [hne]
      · rintro ⟨a, u, ⟨α, rfl⟩, rfl⟩
        refine ⟨0, fun q => a * w q + ∑ i : Fin n, α i * E i q, ?_, by funext q; simp⟩
        refine ⟨fun i => if i = p then a else α i, ?_⟩
        funext q
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        simp only [↓reduceIte]
        rw [hEp0 q, mul_zero, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ p := Finset.ne_of_mem_erase hi
        simp [hne]
  ·
    have h11 : (1 : F) + 1 = 0 := by decide
    have hE' : (fun i q => if i = p then E p q + (1 : F) * (1 + 1) * w q else E i q) = E := by
      funext i q; split_ifs with h
      · subst h; rw [h11, mul_zero, zero_mul, add_zero]
      · rfl
    have hw'_pt : ∀ q, (1 + (1 : F) * (1 + 1)) * (w q + 1 * E p q) = w q + E p q := fun q => by
      rw [h11, mul_zero, add_zero, one_mul, one_mul]
    have hw' : (fun q => (1 + (1 : F) * (1 + 1)) * (w q + 1 * E p q)) = fun q => w q + E p q := funext hw'_pt
    rw [hE', hw']
    refine ⟨hE, ?_, ?_⟩
    · intro q hq
      rw [hw'_pt q]
      by_cases hlt : q.val < p.val
      · rw [hw q hlt, hE.1 p q hlt, add_zero]
      · have hqp : q = p := Fin.ext (by omega)
        subst hqp; rw [hwp, hEpp]; decide
    · intro v
      constructor
      · rintro ⟨a, u, hu, rfl⟩
        refine ⟨a, fun q => a * E p q + u q,
          sum_inRowSpan (smul_inRowSpan a (row_inRowSpan E p)) hu, ?_⟩
        funext q; ring
      · rintro ⟨a, u, hu, rfl⟩
        refine ⟨a, fun q => a * E p q + u q,
          sum_inRowSpan (smul_inRowSpan a (row_inRowSpan E p)) hu, ?_⟩
        funext q
        have hcancel : a * E p q + a * E p q = 0 := z2_add_self _
        calc a * w q + u q = a * w q + (a * E p q + a * E p q) + u q := by rw [hcancel, add_zero]
          _ = a * (w q + E p q) + (a * E p q + u q) := by ring

private theorem insertRowFold_spec {n : ℕ} (k : ℕ) (hk : k ≤ n) (E : Mat n) (w : Vec n)
    (hE : IsUpperEchelon E) :
    let res := insertRowFold k hk (E, w)
    IsUpperEchelon res.1 ∧
    (∀ q : Fin n, q.val < k → res.2 q = 0) ∧
    (∀ v : Vec n, InRowSpanPlus res.1 res.2 v ↔ InRowSpanPlus E w v) := by
  induction k with
  | zero =>
    exact ⟨hE, fun _ hq => absurd hq (by omega), fun _ => Iff.rfl⟩
  | succ k' ih =>
    have hprev := ih (by omega)
    have hstep := eStep_spec ⟨k', by omega⟩ (insertRowFold k' (by omega) (E, w)).1
      (insertRowFold k' (by omega) (E, w)).2 hprev.1 hprev.2.1
    refine ⟨hstep.1, hstep.2.1, fun v => (hstep.2.2 v).trans (hprev.2.2 v)⟩

private theorem insertRow_spec {n : ℕ} (E : Mat n) (w : Vec n) (hE : IsUpperEchelon E) :
    IsUpperEchelon (insertRow E w) ∧
    (∀ v : Vec n, InRowSpan (insertRow E w) v ↔ InRowSpanPlus E w v) := by
  have h := insertRowFold_spec n le_rfl E w hE
  have hw0 : (insertRowFold n le_rfl (E, w)).2 = 0 := by
    funext q; exact h.2.1 q q.isLt
  refine ⟨h.1, fun v => ?_⟩
  rw [← h.2.2 v, hw0]
  unfold InRowSpanPlus insertRow
  constructor
  · intro hv; exact ⟨0, v, hv, by funext q; simp⟩
  · rintro ⟨a, u, hu, rfl⟩
    have hfun : (fun q => a * (0 : Vec n) q + u q) = u := by funext q; simp
    simpa [hfun] using hu

private theorem isUpperEchelon_zero (n : ℕ) : IsUpperEchelon (fun _ _ : Fin n => (0 : F)) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private def InListSpan {n : ℕ} : List (Vec n) → Vec n → Prop
  | [], v => v = 0
  | r :: rs, v => ∃ (a : F) (u : Vec n), InListSpan rs u ∧ v = fun q => a * r q + u q

private theorem zero_inListSpan {n : ℕ} (rows : List (Vec n)) : InListSpan rows 0 := by
  induction rows with
  | nil => rfl
  | cons r rs ih => exact ⟨0, 0, ih, by funext q; simp⟩

private theorem mem_inListSpan {n : ℕ} {rows : List (Vec n)} {r : Vec n} (hr : r ∈ rows) :
    InListSpan rows r := by
  induction rows with
  | nil => cases hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact ⟨1, 0, zero_inListSpan xs, by funext q; simp⟩
    · exact ⟨0, r, ih hmem, by funext q; simp⟩

private theorem inListSpan_append_singleton {n : ℕ} (rows : List (Vec n)) (w v : Vec n) :
    InListSpan (rows ++ [w]) v ↔ ∃ (a : F) (u : Vec n), InListSpan rows u ∧ v = fun q => a * w q + u q := by
  induction rows generalizing v with
  | nil =>
    simp only [List.nil_append, InListSpan]
  | cons r rs ih =>
    simp only [List.cons_append, InListSpan]
    constructor
    · rintro ⟨b, u, hu, rfl⟩
      obtain ⟨a, u', hu', rfl⟩ := (ih u).mp hu
      refine ⟨a, fun q => b * r q + u' q, ⟨b, u', hu', rfl⟩, ?_⟩
      funext q; ring
    · rintro ⟨a, u, ⟨b, u', hu', rfl⟩, rfl⟩
      refine ⟨b, fun q => a * w q + u' q, (ih _).mpr ⟨a, u', hu', rfl⟩, ?_⟩
      funext q; ring

private theorem dot_eq_zero_of_inListSpan {n : ℕ} {rows : List (Vec n)} {v u : Vec n}
    (hv : InListSpan rows v) (hrows : ∀ r ∈ rows, dot r u = 0) : dot v u = 0 := by
  induction rows generalizing v with
  | nil =>
    subst hv; simp [dot]
  | cons r rs ih =>
    obtain ⟨a, w, hw, rfl⟩ := hv
    have h1 : dot (fun q => a * r q + w q) u = a * dot r u + dot w u := by
      unfold dot
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h1, hrows r (List.mem_cons_self ..), mul_zero, zero_add]
    exact ih hw (fun x hx => hrows x (List.mem_cons_of_mem _ hx))

private theorem insertRows_spec {n : ℕ} (rows : List (Vec n)) :
    IsUpperEchelon (insertRows rows) ∧
    (∀ v : Vec n, InRowSpan (insertRows rows) v ↔ InListSpan rows v) := by
  induction rows using List.reverseRecOn with
  | nil =>
    refine ⟨isUpperEchelon_zero n, fun v => ?_⟩
    simp only [insertRows, List.foldl_nil, InRowSpan, InListSpan]
    constructor
    · rintro ⟨_, rfl⟩; funext q; simp
    · intro hv; subst hv; exact ⟨0, by funext q; simp⟩
  | append_singleton rs w ih =>
    have hfold : insertRows (rs ++ [w]) = insertRow (insertRows rs) w := by
      simp [insertRows, List.foldl_append]
    rw [hfold]
    have hstep := insertRow_spec (insertRows rs) w ih.1
    refine ⟨hstep.1, fun v => ?_⟩
    rw [hstep.2 v, inListSpan_append_singleton]
    unfold InRowSpanPlus
    constructor
    · rintro ⟨a, u, hu, rfl⟩; exact ⟨a, u, (ih.2 u).mp hu, rfl⟩
    · rintro ⟨a, u, hu, rfl⟩; exact ⟨a, u, (ih.2 u).mpr hu, rfl⟩

private theorem backStep_spec {n : ℕ} (p : Fin n) (R : Mat n)
    (hE : IsUpperEchelon R)
    (hhi : ∀ i j : Fin n, p.val < j.val → i ≠ j → R j j = 1 → R i j = 0) :
    IsUpperEchelon (backStep p R) ∧
    (∀ i j : Fin n, p.val ≤ j.val → i ≠ j → (backStep p R) j j = 1 → (backStep p R) i j = 0) ∧
    (∀ v : Vec n, InRowSpan (backStep p R) v ↔ InRowSpan R v) := by
  have hdiag : ∀ j : Fin n, backStep p R j j = R j j := by
    intro j
    unfold backStep
    split_ifs with hlt
    · rw [hE.1 p j hlt, mul_zero, add_zero]
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro i q hqi
      unfold backStep
      split_ifs with hlt
      · rw [hE.1 i q hqi, hE.1 p q (by omega), mul_zero, add_zero]
      · exact hE.1 i q hqi
    · intro i hii q
      rw [hdiag i] at hii
      unfold backStep
      split_ifs with hlt
      · rw [hE.2 i hii q, hE.2 i hii p, zero_mul, add_zero]
      · exact hE.2 i hii q
  · intro i j hj hij hjj
    rw [hdiag j] at hjj
    unfold backStep
    split_ifs with hlt
    · by_cases hjp : j = p
      · subst hjp
        rw [hjj, mul_one, z2_add_self]
      · have hgt : p.val < j.val := by omega
        rw [hhi i j hgt hij hjj, hhi p j hgt (Ne.symm hjp) hjj, mul_zero, add_zero]
    · by_cases hjp : j = p
      · subst j
        have hne_val : i.val ≠ p.val := fun h => hij (Fin.ext h)
        have hlt2 : p.val < i.val := by omega
        exact hE.1 i p hlt2
      · exact hhi i j (by omega) hij hjj
  · intro v
    constructor
    · rintro ⟨α, rfl⟩
      refine ⟨fun k => α k + if k = p then ∑ i : Fin n, if i.val < p.val then α i * R i p else 0 else 0, ?_⟩
      funext q
      have hsplit : ∀ k : Fin n,
          (α k + if k = p then ∑ i : Fin n, if i.val < p.val then α i * R i p else 0 else 0) * R k q =
          α k * R k q + if k = p then (∑ i : Fin n, if i.val < p.val then α i * R i p * R p q else 0) else 0 := by
        intro k
        rw [add_mul]
        congr 1
        split_ifs with hkp
        · subst hkp
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        · simp
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold backStep
      split_ifs <;> ring
    · rintro ⟨α, rfl⟩
      refine ⟨fun k => α k + if k = p then ∑ i : Fin n, if i.val < p.val then α i * R i p else 0 else 0, ?_⟩
      funext q
      have hRp : backStep p R p q = R p q := by
        unfold backStep; simp
      have hsplit : ∀ k : Fin n,
          (α k + if k = p then ∑ i : Fin n, if i.val < p.val then α i * R i p else 0 else 0) * backStep p R k q =
          α k * backStep p R k q + if k = p then (∑ i : Fin n, if i.val < p.val then α i * R i p * R p q else 0) else 0 := by
        intro k
        rw [add_mul]
        congr 1
        split_ifs with hkp
        · subst hkp
          rw [hRp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        · simp
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold backStep
      split_ifs with hlt
      · have hcancel : α i * R i p * R p q + α i * R i p * R p q = 0 := z2_add_self _
        calc α i * R i q = α i * R i q + (α i * R i p * R p q + α i * R i p * R p q) := by
              rw [hcancel, add_zero]
          _ = α i * (R i q + R i p * R p q) + α i * R i p * R p q := by ring
      · ring

private theorem backFold_spec {n : ℕ} (k : ℕ) (hk : k ≤ n) (R : Mat n)
    (hE : IsUpperEchelon R)
    (hhi : ∀ i j : Fin n, k ≤ j.val → i ≠ j → R j j = 1 → R i j = 0) :
    IsRREF (backFold k hk R) ∧
    (∀ v : Vec n, InRowSpan (backFold k hk R) v ↔ InRowSpan R v) := by
  induction k generalizing R with
  | zero =>
    exact ⟨⟨hE, fun i j hij hjj => hhi i j (Nat.zero_le _) hij hjj⟩, fun _ => Iff.rfl⟩
  | succ k' ih =>
    have hhi' : ∀ i j : Fin n, k' < j.val → i ≠ j → R j j = 1 → R i j = 0 :=
      fun i j hj => hhi i j (by omega)
    have hstep := backStep_spec ⟨k', by omega⟩ R hE hhi'
    have hrest := ih (by omega) (backStep ⟨k', by omega⟩ R) hstep.1 hstep.2.1
    exact ⟨hrest.1, fun v => (hrest.2 v).trans (hstep.2.2 v)⟩

private theorem rref_spec {n : ℕ} (rows : List (Vec n)) :
    IsRREF (rref rows) ∧ (∀ v : Vec n, InRowSpan (rref rows) v ↔ InListSpan rows v) := by
  have hins := insertRows_spec rows
  have hback := backFold_spec n le_rfl (insertRows rows) hins.1 (fun _ j hj => absurd hj (by omega))
  exact ⟨hback.1, fun v => (hback.2 v).trans (hins.2 v)⟩

private theorem rref_idem {n : ℕ} {R : Mat n} (hR : IsRREF R) : matMul R R = R := by
  funext i j
  unfold matMul
  rw [Finset.sum_eq_single i]
  · rcases z2_cases (R i i) with hRii | hRii
    · rw [hRii, zero_mul, hR.1.2 i hRii j]
    · rw [hRii, one_mul]
  · intro k _ hki
    rcases z2_cases (R k k) with hRkk | hRkk
    · rw [hR.1.2 k hRkk j, mul_zero]
    · rw [hR.2 i k (Ne.symm hki) hRkk, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ i))

private def kerProj {n : ℕ} (R : Mat n) : Mat n :=
  fun i j => (if i = j then 1 else 0) + R i j

private theorem kerProj_mul_right {n : ℕ} {R : Mat n} (hR : IsRREF R) :
    matMul R (kerProj R) = 0 := by
  funext i j
  have h1 : matMul R (kerProj R) i j = R i j + matMul R R i j := by
    unfold matMul kerProj
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [h1, rref_idem hR, z2_add_self]
  rfl

private theorem kerProj_spec {n : ℕ} (rows : List (Vec n)) :
    let K := kerProj (rref rows)
    (∀ u : Vec n, (∀ r ∈ rows, dot r u = 0) ↔ matVec K u = u) ∧
    (∀ u : Vec n, ∀ r ∈ rows, dot r (matVec K u) = 0) := by
  dsimp only
  have hR := rref_spec rows
  set R := rref rows
  have hKu : ∀ u : Vec n, matVec (kerProj R) u = u + matVec R u := by
    intro u
    funext i
    simp only [Pi.add_apply, matVec, kerProj]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro h; exact False.elim (h (Finset.mem_univ i))
  have hker_eq : ∀ u : Vec n, (∀ r ∈ rows, dot r u = 0) ↔ matVec R u = 0 := by
    intro u
    constructor
    · intro hu
      funext i
      exact dot_eq_zero_of_inListSpan ((hR.2 (R i)).mp (row_inRowSpan R i)) hu
    · intro hRu r hr
      have hdot : ∀ i : Fin n, dot (R i) u = 0 := fun i => congrFun hRu i
      exact dot_eq_zero_of_inRowSpan ((hR.2 r).mpr (mem_inListSpan hr)) hdot
  constructor
  · intro u
    rw [hker_eq u, hKu u]
    constructor
    · intro h0; rw [h0, add_zero]
    · intro heq
      funext i
      have hi := congrFun heq i
      simp only [Pi.add_apply] at hi
      have hsub := congrArg (fun z => u i + z) hi
      have h1 : u i + (u i + matVec R u i) = matVec R u i := by
        rw [← add_assoc, z2_add_self, zero_add]
      rw [h1, z2_add_self] at hsub
      exact hsub
  · intro u
    rw [hker_eq (matVec (kerProj R) u)]
    rw [← matVec_matMul, kerProj_mul_right hR.1]
    funext i; simp [matVec]

private theorem inListSpan_ofFn {n : ℕ} (M : Mat n) (v : Vec n) :
    InListSpan (List.ofFn M) v ↔ InRowSpan M v := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      ∀ v : Vec n, InListSpan (l.map M) v ↔
        ∃ α : Vec n, (∀ i, i ∉ l → α i = 0) ∧ v = fun q => ∑ i : Fin n, α i * M i q := by
    intro l hl
    induction l with
    | nil =>
      intro v
      simp only [List.map_nil, InListSpan, List.not_mem_nil, not_false_eq_true, forall_const]
      constructor
      · intro hv; subst hv; exact ⟨0, fun _ => rfl, by funext q; simp⟩
      · rintro ⟨α, hα, rfl⟩; funext q; simp [hα]
    | cons a ls ih =>
      have hna : a ∉ ls := (List.nodup_cons.mp hl).1
      have hls : ls.Nodup := (List.nodup_cons.mp hl).2
      intro v
      simp only [List.map_cons, InListSpan]
      constructor
      · rintro ⟨c, u, hu, rfl⟩
        obtain ⟨α, hα, rfl⟩ := (ih hls u).mp hu
        refine ⟨fun i => if i = a then c else α i, ?_, ?_⟩
        · intro i hi
          rw [List.mem_cons, not_or] at hi
          simp [hi.1, hα i hi.2]
        · funext q
          dsimp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, hα a hna, zero_mul, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Finset.ne_of_mem_erase hi]
      · rintro ⟨α, hα, rfl⟩
        refine ⟨α a, fun q => ∑ i : Fin n, (if i = a then 0 else α i) * M i q, ?_, ?_⟩
        · refine (ih hls _).mpr ⟨fun i => if i = a then 0 else α i, ?_, rfl⟩
          intro i hi
          by_cases hia : i = a
          · simp [hia]
          · simp [hia, hα i (by simp [hia, hi])]
        · funext q
          dsimp only
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, zero_mul, zero_add]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [Finset.ne_of_mem_erase hi]
  have hofFn : List.ofFn M = (List.finRange n).map M := List.ext_getElem (by simp) (by intro i h1 h2; simp)
  rw [hofFn]
  rw [haux (List.finRange n) (List.nodup_finRange n) v]
  unfold InRowSpan
  constructor
  · rintro ⟨α, _, h⟩; exact ⟨α, h⟩
  · rintro ⟨α, h⟩; exact ⟨α, fun i hi => False.elim (hi (List.mem_finRange i)), h⟩

private theorem colProj_spec {n : ℕ} (B : Mat n) :
    let Q := rref (List.ofFn (matTrans B))
    let P := matTrans Q
    (∀ z : Vec n, matVec P (matVec P z) = matVec P z) ∧
    (∀ v : Vec n, matVec P v = v ↔ ∃ u : Vec n, v = matVec B u) := by
  dsimp only
  have hQ := rref_spec (List.ofFn (matTrans B))
  set Q := rref (List.ofFn (matTrans B))
  set P := matTrans Q
  have hPidem : matMul P P = P := by
    change matMul (matTrans Q) (matTrans Q) = matTrans Q
    rw [← matMul_trans, rref_idem hQ.1]
  have hPvec : ∀ z : Vec n, matVec P (matVec P z) = matVec P z := by
    intro z; rw [← matVec_matMul, hPidem]
  have himg : ∀ v : Vec n, (∃ w : Vec n, v = matVec P w) ↔ (∃ u : Vec n, v = matVec B u) := by
    intro v
    have h1 : (∃ w : Vec n, v = matVec P w) ↔ InRowSpan Q v := by
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        funext q
        unfold matVec P matTrans
        refine Finset.sum_congr rfl fun i _ => by ring
      · rintro ⟨w, rfl⟩
        refine ⟨w, ?_⟩
        funext q
        unfold matVec P matTrans
        refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∃ u : Vec n, v = matVec B u) ↔ InRowSpan (matTrans B) v := by
      constructor
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        funext q
        unfold matVec matTrans
        refine Finset.sum_congr rfl fun i _ => by ring
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        funext q
        unfold matVec matTrans
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, hQ.2 v, inListSpan_ofFn]
  refine ⟨hPvec, fun v => ?_⟩
  rw [← himg v]
  constructor
  · intro hv; exact ⟨v, hv.symm⟩
  · rintro ⟨w, rfl⟩; exact hPvec w

private def descentStep {n t : ℕ} (d k : ℕ) (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (c : Fin t → Finset (Fin n) → F) (B : Mat n) : Mat n :=
  let rows : List (Vec n) :=
    (List.finRange t).flatMap fun j =>
      ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
        fun r : Fin n => delta d c (fun i => B i r) j (enumerate a).val
  matMul B (kerProj (rref rows))

private def descent {n t : ℕ} (d : ℕ) (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (c : Fin t → Finset (Fin n) → F) : ℕ → Mat n
  | 0 => matId n
  | k + 1 => descentStep d (k + 1) enumerate c (descent d enumerate c k)

private def descentDown {n t : ℕ} (d : ℕ) (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (c : Fin t → Finset (Fin n) → F) : ℕ → Mat n → Mat n
  | 0, B => B
  | k + 1, B => descentDown d enumerate c k (descentStep d (k + 1) enumerate c B)

private theorem descentStep_spec {n t : ℕ} (d k : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (c : Fin t → Finset (Fin n) → F) (B : Mat n)
    (hB : ∀ v : Vec n, (∃ u : Vec n, v = matVec B u) ↔ v ∈ DegSub d c (k + 1)) :
    ∀ v : Vec n, (∃ u : Vec n, v = matVec (descentStep d (k + 1) enumerate c B) u) ↔
      v ∈ DegSub d c k := by
  let rows : List (Vec n) :=
    (List.finRange t).flatMap fun j =>
      ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k + 1).map fun a =>
        fun r : Fin n => delta d c (fun i => B i r) j (enumerate a).val
  have hcol : ∀ r : Fin n, (fun i => B i r) ∈ DegSub d c (k + 1) := by
    intro r
    rw [← hB]
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    funext i
    unfold matVec
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hjr; simp [hjr]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  have hker_iff : ∀ u : Vec n,
      (∀ row ∈ rows, dot row u = 0) ↔ matVec B u ∈ DegSub d c k := by
    intro u
    have hBu_eq : matVec B u = fun i => ∑ r ∈ (Finset.univ : Finset (Fin n)), u r * B i r := by
      funext i; unfold matVec
      refine Finset.sum_congr rfl fun r _ => by ring
    have hsum := delta_sum_on_DegSub d c (k + 1) Finset.univ u (fun r i => B i r) (fun r _ => hcol r)
    rw [← hBu_eq] at hsum
    have hdot_eq : ∀ (j : Fin t) (a : Fin (lowSet n d).card), (enumerate a).val.card = k + 1 →
        dot (fun r => delta d c (fun i => B i r) j (enumerate a).val) u =
          delta d c (matVec B u) j (enumerate a).val := by
      intro j a ha
      rw [hsum.2 j (enumerate a).val (enumerate a).property ha]
      unfold dot
      refine Finset.sum_congr rfl fun r _ => by ring
    constructor
    · intro hrow j S hS hk
      by_cases hgt : k + 1 < S.card
      · exact hsum.1 j S hS hgt
      · have heq : S.card = k + 1 := by omega
        let a := enumerate.symm ⟨S, hS⟩
        have haS : (enumerate a).val = S := by simp [a]
        have ha_card : (enumerate a).val.card = k + 1 := by rw [haS]; exact heq
        have hmem : (fun r => delta d c (fun i => B i r) j (enumerate a).val) ∈ rows := by
          simp only [rows, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          exact ⟨j, a, ha_card, rfl⟩
        have h0 := hrow _ hmem
        rw [hdot_eq j a ha_card, haS] at h0
        exact h0
    · intro hmem row hrow
      simp only [rows, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hrow
      obtain ⟨j, a, ha_card, rfl⟩ := hrow
      rw [hdot_eq j a ha_card]
      exact hmem j (enumerate a).val (enumerate a).property (by omega)
  have hK := kerProj_spec rows
  intro v
  unfold descentStep
  change (∃ u : Vec n, v = matVec (matMul B (kerProj (rref rows))) u) ↔ _
  constructor
  · rintro ⟨u, rfl⟩
    rw [matVec_matMul]
    exact (hker_iff (matVec (kerProj (rref rows)) u)).mp (hK.2 u)
  · intro hv
    have hv_hi : v ∈ DegSub d c (k + 1) := fun j S hS hk => hv j S hS (by omega)
    obtain ⟨u, rfl⟩ := (hB v).mpr hv_hi
    have hu_ker : ∀ row ∈ rows, dot row u = 0 := (hker_iff u).mpr hv
    have hKu : matVec (kerProj (rref rows)) u = u := (hK.1 u).mp hu_ker
    refine ⟨u, ?_⟩
    rw [matVec_matMul, hKu]

private theorem descentDown_spec {n t : ℕ} (d : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (c : Fin t → Finset (Fin n) → F) :
    ∀ (k : ℕ) (B : Mat n),
      (∀ v : Vec n, (∃ u : Vec n, v = matVec B u) ↔ v ∈ DegSub d c k) →
      ∀ v : Vec n, (∃ u : Vec n, v = matVec (descentDown d enumerate c k B) u) ↔
        v ∈ DegSub d c 0 := by
  intro k
  induction k with
  | zero => intro B hB; exact hB
  | succ k' ih =>
    intro B hB
    exact ih (descentStep d (k' + 1) enumerate c B) (descentStep_spec d k' enumerate c B hB)

private theorem pure_algo_spec {n t d : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (f : Vec n → (Fin t → F))
    (hf_poly : ∀ j : Fin t, ∃ c : Finset (Fin n) → F, ∀ x : Vec n, f x j = evalPoly d c x) :
    let c : Fin t → Finset (Fin n) → F := fun j => mobius (fun T => f (ind T) j)
    let B0 : Mat n := descentDown d enumerate c (min d n) (matId n)
    let P : Mat n := matTrans (rref (List.ofFn (matTrans B0)))
    let L : Fin t → Fin n → F := fun j i => delta d c (fun row => P row i) j ∅
    (∀ z : Vec n, matVec P (matVec P z) = matVec P z) ∧
    (∀ (v : Vec n) (a : Fin t → F),
      (∀ x : Vec n, f (x + v) = f x + a) ↔
        matVec P v = v ∧ (fun j => ∑ i : Fin n, L j i * v i) = a) := by
  dsimp only
  set c : Fin t → Finset (Fin n) → F := fun j => mobius (fun T => f (ind T) j)
  have hf_c : ∀ j x, f x j = evalPoly d (c j) x := by
    intro j x
    obtain ⟨c0, hc0⟩ := hf_poly j
    rw [hc0 x]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [← mobius_recover hc0 hS]
  set B0 : Mat n := descentDown d enumerate c (min d n) (matId n)
  have hB0 : ∀ v : Vec n, (∃ u : Vec n, v = matVec B0 u) ↔ v ∈ DegSub d c 0 := by
    apply descentDown_spec d enumerate c (min d n) (matId n)
    intro v
    constructor
    · intro _; exact mem_DegSub_top d c v
    · intro _; exact ⟨v, (matVec_id v).symm⟩
  have hcolP := colProj_spec B0
  set P : Mat n := matTrans (rref (List.ofFn (matTrans B0)))
  have hPv_iff : ∀ v : Vec n, matVec P v = v ↔ v ∈ DegSub d c 0 :=
    fun v => (hcolP.2 v).trans (hB0 v)
  have hPcol_mem : ∀ i : Fin n, (fun row => P row i) ∈ DegSub d c 0 := by
    intro i
    rw [← hPv_iff]
    have hPi : (fun row => P row i) = matVec P (fun k => if k = i then 1 else 0) := by
      funext row
      unfold matVec
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    rw [hPi, hcolP.1]
  refine ⟨hcolP.1, fun v a => ?_⟩
  rw [mem_DegSub_zero_iff d hf_c v a, ← hPv_iff v]
  constructor
  · rintro ⟨hPv, hdel⟩
    refine ⟨hPv, ?_⟩
    funext j
    have hsum := (delta_sum_on_DegSub d c 0 Finset.univ v (fun i row => P row i)
      (fun i _ => hPcol_mem i)).2 j ∅ (empty_mem_lowSet n d) rfl
    have hvec : (fun row => ∑ i ∈ (Finset.univ : Finset (Fin n)), v i * P row i) = v := by
      conv_rhs => rw [← hPv]
      funext row
      unfold matVec
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hvec] at hsum
    calc ∑ i : Fin n, delta d c (fun row => P row i) j ∅ * v i
        = ∑ i : Fin n, v i * delta d c (fun row => P row i) j ∅ :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = delta d c v j ∅ := hsum.symm
      _ = a j := hdel j
  · rintro ⟨hPv, hL⟩
    refine ⟨hPv, fun j => ?_⟩
    have hsum := (delta_sum_on_DegSub d c 0 Finset.univ v (fun i row => P row i)
      (fun i _ => hPcol_mem i)).2 j ∅ (empty_mem_lowSet n d) rfl
    have hvec : (fun row => ∑ i ∈ (Finset.univ : Finset (Fin n)), v i * P row i) = v := by
      conv_rhs => rw [← hPv]
      funext row
      unfold matVec
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hvec] at hsum
    rw [hsum, ← congrFun hL j]
    exact Finset.sum_congr rfl fun i _ => by ring

private def ValidG (inputs : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < inputs + j)

private def Extends (gs1 gs2 : List Gate) : Prop :=
  ∃ extra, gs2 = gs1 ++ extra

private theorem extends_refl (gs : List Gate) : Extends gs gs :=
  ⟨[], by simp⟩

private theorem extends_trans {gs1 gs2 gs3 : List Gate}
    (h12 : Extends gs1 gs2) (h23 : Extends gs2 gs3) : Extends gs1 gs3 := by
  obtain ⟨e1, rfl⟩ := h12
  obtain ⟨e2, rfl⟩ := h23
  exact ⟨e1 ++ e2, by simp [List.append_assoc]⟩

private theorem extends_len {gs1 gs2 : List Gate} (h : Extends gs1 gs2) :
    gs1.length ≤ gs2.length := by
  obtain ⟨e, rfl⟩ := h; simp

private def wiresG (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private def evalW (gs : List Gate) (x : List Bool) (w : ℕ) : F :=
  b2z ((wiresG gs x).getD w false)

private theorem wiresG_len (gs : List Gate) (x : List Bool) :
    (wiresG gs x).length = x.length + gs.length := by
  unfold wiresG
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

private theorem getD_append_left' {α : Type} (l1 l2 : List α) (d : α) {i : ℕ} (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_snoc' {α : Type} (l : List α) (v d : α) (i : ℕ) :
    (l ++ [v]).getD i d = if i < l.length then l.getD i d else if i = l.length then v else d := by
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

private theorem wiresG_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresG (gs1 ++ gs2) x = wiresG gs2 (wiresG gs1 x) := by
  unfold wiresG; exact List.foldl_append

private theorem wiresG_prefix (gs : List Gate) (x : List Bool) :
    ∃ extra, wiresG gs x = x ++ extra := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [wiresG]⟩
  | cons g gs ih =>
    simp only [wiresG, List.foldl_cons]
    obtain ⟨extra, hex⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ extra, ?_⟩
    rw [← List.append_assoc]
    exact hex

private theorem evalW_extends {inputs : ℕ} {gs1 gs2 : List Gate} (h : Extends gs1 gs2)
    {x : List Bool} (hx : x.length = inputs) {w : ℕ} (hw : w < inputs + gs1.length) :
    evalW gs2 x w = evalW gs1 x w := by
  obtain ⟨extra, rfl⟩ := h
  unfold evalW
  rw [wiresG_append]
  obtain ⟨ex, hex⟩ := wiresG_prefix extra (wiresG gs1 x)
  rw [hex, getD_append_left']
  rw [wiresG_len, hx]
  exact hw

private theorem validG_append_one {inputs : ℕ} {gs : List Gate} (hV : ValidG inputs gs)
    (g : Gate)
    (hg_fan : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hg_back : ∀ i ∈ g.inputs, i < inputs + gs.length) :
    ValidG inputs (gs ++ [g]) := by
  constructor
  · intro g' hg'
    rcases List.mem_append.mp hg' with h1 | h2
    · exact hV.1 g' h1
    · rw [List.mem_singleton.mp h2]; exact hg_fan
  · intro j hj i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hj
    rw [getD_snoc'] at hi
    by_cases hlt : j < gs.length
    · rw [ite_eq_left hlt] at hi
      exact hV.2 j hlt i hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      simp only [lt_self_iff_false, ↓reduceIte] at hi
      exact hg_back i hi

private theorem evalW_append_one {inputs : ℕ} (gs : List Gate) (g : Gate)
    {x : List Bool} (hx : x.length = inputs) :
    evalW (gs ++ [g]) x (inputs + gs.length) =
      b2z (g.op.eval (g.inputs.map fun i => (wiresG gs x).getD i false)) := by
  unfold evalW
  rw [wiresG_append]
  change b2z ((wiresG gs x ++ [g.op.eval (g.inputs.map fun i => (wiresG gs x).getD i false)]).getD (inputs + gs.length) false) = _
  rw [getD_snoc']
  have hlen : (wiresG gs x).length = inputs + gs.length := by rw [wiresG_len, hx]
  rw [hlen, ite_eq_right (lt_irrefl _), ite_eq_left rfl]

private def mkNot (inputs : ℕ) (gs : List Gate) (a : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.not, [a]⟩], inputs + gs.length)

private def mkAnd (inputs : ℕ) (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.and, [a, b]⟩], inputs + gs.length)

private def mkOr (inputs : ℕ) (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  (gs ++ [⟨GateOp.or, [a, b]⟩], inputs + gs.length)

private def mkXor (inputs : ℕ) (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  let r1 := mkAnd inputs gs a b
  let r2 := mkNot inputs r1.1 r1.2
  let r3 := mkOr inputs r2.1 a b
  mkAnd inputs r3.1 r3.2 r2.2

private theorem mkNot_spec {inputs : ℕ} {gs : List Gate} (hV : ValidG inputs gs)
    {a : ℕ} (ha : a < inputs + gs.length) :
    let res := mkNot inputs gs a
    ValidG inputs res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs → evalW res.1 x res.2 = 1 + evalW gs x a := by
  dsimp only [mkNot]
  refine ⟨validG_append_one hV _ ⟨by simp, by simp⟩ (by simpa), ⟨[_], rfl⟩, by simp, by simp, ?_⟩
  intro x hx
  rw [evalW_append_one gs _ hx]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.headD_cons]
  exact b2z_not _

private theorem mkAnd_spec {inputs : ℕ} {gs : List Gate} (hV : ValidG inputs gs)
    {a b : ℕ} (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let res := mkAnd inputs gs a b
    ValidG inputs res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs → evalW res.1 x res.2 = evalW gs x a * evalW gs x b := by
  dsimp only [mkAnd]
  refine ⟨validG_append_one hV _ ⟨by simp, by simp⟩ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption),
    ⟨[_], rfl⟩, by simp, by simp, ?_⟩
  intro x hx
  rw [evalW_append_one gs _ hx]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
  exact b2z_and _ _

private theorem mkOr_spec {inputs : ℕ} {gs : List Gate} (hV : ValidG inputs gs)
    {a b : ℕ} (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let res := mkOr inputs gs a b
    ValidG inputs res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 1 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs →
      (wiresG res.1 x).getD res.2 false = ((wiresG gs x).getD a false || (wiresG gs x).getD b false) := by
  dsimp only [mkOr]
  refine ⟨validG_append_one hV _ ⟨by simp, by simp⟩ (by intro i hi; simp at hi; rcases hi with rfl | rfl <;> assumption),
    ⟨[_], rfl⟩, by simp, by simp, ?_⟩
  intro x hx
  rw [wiresG_append]
  change (wiresG gs x ++ [GateOp.eval GateOp.or ([a, b].map fun i => (wiresG gs x).getD i false)]).getD (inputs + gs.length) false = _
  rw [getD_snoc']
  have hlen : (wiresG gs x).length = inputs + gs.length := by rw [wiresG_len, hx]
  rw [hlen, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  simp [GateOp.eval]

private theorem mkXor_spec {inputs : ℕ} {gs : List Gate} (hV : ValidG inputs gs)
    {a b : ℕ} (ha : a < inputs + gs.length) (hb : b < inputs + gs.length) :
    let res := mkXor inputs gs a b
    ValidG inputs res.1 ∧ Extends gs res.1 ∧ res.1.length = gs.length + 4 ∧
    res.2 < inputs + res.1.length ∧
    ∀ x : List Bool, x.length = inputs → evalW res.1 x res.2 = evalW gs x a + evalW gs x b := by
  unfold mkXor
  have h1 := mkAnd_spec hV ha hb
  set gs1 := (mkAnd inputs gs a b).1
  set wAnd := (mkAnd inputs gs a b).2
  have h2 := mkNot_spec h1.1 h1.2.2.2.1
  set gs2 := (mkNot inputs gs1 wAnd).1
  set wNand := (mkNot inputs gs1 wAnd).2
  have hl1 : gs1.length = gs.length + 1 := h1.2.2.1
  have hl2 : gs2.length = gs1.length + 1 := h2.2.2.1
  have ha2 : a < inputs + gs2.length := by omega
  have hb2 : b < inputs + gs2.length := by omega
  have h3 := mkOr_spec h2.1 ha2 hb2
  set gs3 := (mkOr inputs gs2 a b).1
  set wOr := (mkOr inputs gs2 a b).2
  have hl3 : gs3.length = gs2.length + 1 := h3.2.2.1
  have hwN2 : wNand < inputs + gs2.length := h2.2.2.2.1
  have hwN3 : wNand < inputs + gs3.length := by omega
  have h4 := mkAnd_spec h3.1 h3.2.2.2.1 hwN3
  set gs4 := (mkAnd inputs gs3 wOr wNand).1
  set wOut := (mkAnd inputs gs3 wOr wNand).2
  have hl4 : gs4.length = gs3.length + 1 := h4.2.2.1
  have hext12 : Extends gs gs2 := extends_trans h1.2.1 h2.2.1
  have hext13 : Extends gs gs3 := extends_trans hext12 h3.2.1
  have hext14 : Extends gs gs4 := extends_trans hext13 h4.2.1
  refine ⟨h4.1, hext14, by change gs4.length = gs.length + 4; omega, h4.2.2.2.1, ?_⟩
  intro x hx
  have h4e := h4.2.2.2.2 x hx
  have h3e := h3.2.2.2.2 x hx
  have h2e := h2.2.2.2.2 x hx
  have h1e := h1.2.2.2.2 x hx
  have hNand3 : evalW gs3 x wNand = evalW gs2 x wNand := evalW_extends h3.2.1 hx h2.2.2.2.1
  have hwa2 : (wiresG gs2 x).getD a false = (wiresG gs x).getD a false := by
    have := evalW_extends hext12 hx ha
    unfold evalW at this
    revert this
    cases (wiresG gs2 x).getD a false <;> cases (wiresG gs x).getD a false <;> decide
  have hwb2 : (wiresG gs2 x).getD b false = (wiresG gs x).getD b false := by
    have := evalW_extends hext12 hx hb
    unfold evalW at this
    revert this
    cases (wiresG gs2 x).getD b false <;> cases (wiresG gs x).getD b false <;> decide
  rw [h4e, hNand3, h2e, h1e]
  unfold evalW at h3e ⊢
  rw [h3e, hwa2, hwb2]
  generalize (wiresG gs x).getD a false = ba
  generalize (wiresG gs x).getD b false = bb
  cases ba <;> cases bb <;> decide

private def foldFin {α : Type} (n : ℕ) (step : Fin n → α → α) (init : α) : α :=
  (List.finRange n).foldl (fun s i => step i s) init

private def cMobiusStep {n d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (coord : Fin n) (st : List Gate × (Fin (lowSet n d).card → ℕ)) :
    List Gate × (Fin (lowSet n d).card → ℕ) :=
  let oldArr := st.2
  foldFin (lowSet n d).card (fun a cur =>
    let S := (enumerate a).val
    if _h : coord ∈ S then
      let S' : ↥(lowSet n d) := ⟨S.erase coord, mem_lowSet_of_subset (enumerate a).property (Finset.erase_subset coord S)⟩
      let a' := enumerate.symm S'
      let (gs', w) := mkXor inputs cur.1 (oldArr a) (oldArr a')
      (gs', fun b => if b = a then w else cur.2 b)
    else cur) (st.1, oldArr)

private theorem cMobiusStep_spec {n d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (coord : Fin n) (gs : List Gate) (arr : Fin (lowSet n d).card → ℕ)
    (hV : ValidG inputs gs) (harr : ∀ a, arr a < inputs + gs.length) :
    let res := cMobiusStep inputs enumerate coord (gs, arr)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 4 * (lowSet n d).card ∧
    (∀ a, res.2 a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (g : Finset (Fin n) → F),
      (∀ a, evalW gs x (arr a) = g (enumerate a).val) →
      ∀ a, evalW res.1 x (res.2 a) = mobiusStep coord g (enumerate a).val := by
  have haux : ∀ (l : List (Fin (lowSet n d).card)), l.Nodup →
      let res := l.foldl (fun cur a =>
        let S := (enumerate a).val
        if h : coord ∈ S then
          let S' : ↥(lowSet n d) := ⟨S.erase coord, mem_lowSet_of_subset (enumerate a).property (Finset.erase_subset coord S)⟩
          let a' := enumerate.symm S'
          let (gs', w) := mkXor inputs cur.1 (arr a) (arr a')
          (gs', fun b => if b = a then w else cur.2 b)
        else cur) (gs, arr)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 4 * l.length ∧
      (∀ a, res.2 a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (g : Finset (Fin n) → F),
        (∀ a, evalW gs x (arr a) = g (enumerate a).val) →
        ∀ a, evalW res.1 x (res.2 a) = if a ∈ l then mobiusStep coord g (enumerate a).val else g (enumerate a).val := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, harr, fun x _ g hg a => by simp [hg a]⟩
    | append_singleton ls a ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hna : a ∉ ls := by
        intro hmem
        exact (List.nodup_append.mp hl).2.2 a hmem a (List.mem_singleton_self a) rfl
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur a =>
        let S := (enumerate a).val
        if h : coord ∈ S then
          let S' : ↥(lowSet n d) := ⟨S.erase coord, mem_lowSet_of_subset (enumerate a).property (Finset.erase_subset coord S)⟩
          let a' := enumerate.symm S'
          let (gs', w) := mkXor inputs cur.1 (arr a) (arr a')
          (gs', fun b => if b = a then w else cur.2 b)
        else cur) (gs, arr)
      by_cases hcoord : coord ∈ (enumerate a).val
      · simp only [hcoord, ↓reduceDIte]
        set S' : ↥(lowSet n d) := ⟨(enumerate a).val.erase coord,
          mem_lowSet_of_subset (enumerate a).property (Finset.erase_subset coord _)⟩
        set a' := enumerate.symm S'
        have ha_cur : arr a < inputs + cur.1.length := lt_of_lt_of_le (harr a) (Nat.add_le_add_left (extends_len hprev.2.1) _)
        have ha'_cur : arr a' < inputs + cur.1.length := lt_of_lt_of_le (harr a') (Nat.add_le_add_left (extends_len hprev.2.1) _)
        have hxor := mkXor_spec hprev.1 ha_cur ha'_cur
        set gs' := (mkXor inputs cur.1 (arr a) (arr a')).1
        set w := (mkXor inputs cur.1 (arr a) (arr a')).2
        have hl_prev : cur.1.length ≤ gs.length + 4 * ls.length := hprev.2.2.1
        have hl_xor : gs'.length = cur.1.length + 4 := hxor.2.2.1
        refine ⟨hxor.1, extends_trans hprev.2.1 hxor.2.1, by omega, ?_, ?_⟩
        · intro b
          by_cases hba : b = a
          · subst hba; simpa using hxor.2.2.2.1
          · simp only [hba, ↓reduceIte]
            exact lt_of_lt_of_le (hprev.2.2.2.1 b) (Nat.add_le_add_left (extends_len hxor.2.1) _)
        · intro x hx g hg b
          by_cases hba : b = a
          · subst hba
            simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hxor.2.2.2.2 x hx, evalW_extends hprev.2.1 hx (harr b),
              evalW_extends hprev.2.1 hx (harr a'), hg b, hg a']
            have hS' : (enumerate a').val = (enumerate b).val.erase coord := by simp [a', S']
            rw [hS']
            simp [mobiusStep, hcoord]
          · simp only [hba, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
            rw [evalW_extends hxor.2.1 hx (hprev.2.2.2.1 b)]
            exact hprev.2.2.2.2 x hx g hg b
      · simp only [hcoord, ↓reduceDIte]
        refine ⟨hprev.1, hprev.2.1, by omega, hprev.2.2.2.1, ?_⟩
        intro x hx g hg b
        by_cases hba : b = a
        · subst hba
          simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          rw [hprev.2.2.2.2 x hx g hg b, ite_eq_right hna]
          simp [mobiusStep, hcoord]
        · simp only [List.mem_append, List.mem_singleton, hba, or_false]
          exact hprev.2.2.2.2 x hx g hg b
  have h := haux (List.finRange (lowSet n d).card) (List.nodup_finRange _)
  simpa [cMobiusStep, foldFin, List.mem_finRange] using h

private def cMobiusOne {n d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (init : Fin (lowSet n d).card → ℕ) :
    List Gate × (Fin (lowSet n d).card → ℕ) :=
  foldFin n (fun coord cur => cMobiusStep inputs enumerate coord cur) (gs, init)

private theorem cMobiusOne_spec {n d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (init : Fin (lowSet n d).card → ℕ)
    (hV : ValidG inputs gs) (hinit : ∀ a, init a < inputs + gs.length) :
    let res := cMobiusOne inputs enumerate gs init
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 4 * n * (lowSet n d).card ∧
    (∀ a, res.2 a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (g : Finset (Fin n) → F),
      (∀ a, evalW gs x (init a) = g (enumerate a).val) →
      ∀ a, evalW res.1 x (res.2 a) = mobius g (enumerate a).val := by
  have haux : ∀ (l : List (Fin n)),
      let res := l.foldl (fun cur coord => cMobiusStep inputs enumerate coord cur) (gs, init)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 4 * l.length * (lowSet n d).card ∧
      (∀ a, res.2 a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (g : Finset (Fin n) → F),
        (∀ a, evalW gs x (init a) = g (enumerate a).val) →
        ∀ a, evalW res.1 x (res.2 a) = mobiusFold l g (enumerate a).val := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hinit, fun x _ g hg a => by simpa [mobiusFold] using hg a⟩
    | append_singleton ls coord ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur coord => cMobiusStep inputs enumerate coord cur) (gs, init)
      have hstep := cMobiusStep_spec enumerate coord cur.1 cur.2 ih.1 ih.2.2.2.1
      refine ⟨hstep.1, extends_trans ih.2.1 hstep.2.1, ?_, hstep.2.2.2.1, ?_⟩
      · have h1 := ih.2.2.1
        have h2 := hstep.2.2.1
        nlinarith
      · intro x hx g hg a
        have hfold : mobiusFold (ls ++ [coord]) g = mobiusStep coord (mobiusFold ls g) := by
          simp [mobiusFold, List.foldl_append]
        rw [hfold]
        exact hstep.2.2.2.2 x hx (mobiusFold ls g) (ih.2.2.2.2 x hx g hg) a
  have h := haux (List.finRange n)
  simpa [cMobiusOne, foldFin, mobius] using h

private def cMobiusAll {n t d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (inW : Fin t → Fin (lowSet n d).card → ℕ) :
    List Gate × (Fin t → Fin (lowSet n d).card → ℕ) :=
  foldFin t (fun j cur =>
    let (gs', arr') := cMobiusOne inputs enumerate cur.1 (inW j)
    (gs', fun k => if k = j then arr' else cur.2 k)) (gs, inW)

private theorem cMobiusAll_spec {n t d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (inW : Fin t → Fin (lowSet n d).card → ℕ)
    (hV : ValidG inputs gs) (hin : ∀ j a, inW j a < inputs + gs.length) :
    let res := cMobiusAll inputs enumerate gs inW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 4 * t * n * (lowSet n d).card ∧
    (∀ j a, res.2 j a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (g : Fin t → Finset (Fin n) → F),
      (∀ j a, evalW gs x (inW j a) = g j (enumerate a).val) →
      ∀ j a, evalW res.1 x (res.2 j a) = mobius (g j) (enumerate a).val := by
  have haux : ∀ (l : List (Fin t)), l.Nodup →
      let res := l.foldl (fun cur j =>
        let (gs', arr') := cMobiusOne inputs enumerate cur.1 (inW j)
        (gs', fun k => if k = j then arr' else cur.2 k)) (gs, inW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 4 * l.length * n * (lowSet n d).card ∧
      (∀ j a, res.2 j a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (g : Fin t → Finset (Fin n) → F),
        (∀ j a, evalW gs x (inW j a) = g j (enumerate a).val) →
        ∀ j ∈ l, ∀ a, evalW res.1 x (res.2 j a) = mobius (g j) (enumerate a).val := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hin, fun _ _ _ _ _ hj => by cases hj⟩
    | append_singleton ls j ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur j =>
        let (gs', arr') := cMobiusOne inputs enumerate cur.1 (inW j)
        (gs', fun k => if k = j then arr' else cur.2 k)) (gs, inW)
      have hinj : ∀ a, inW j a < inputs + cur.1.length :=
        fun a => lt_of_lt_of_le (hin j a) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hstep := cMobiusOne_spec enumerate cur.1 (inW j) hprev.1 hinj
      refine ⟨hstep.1, extends_trans hprev.2.1 hstep.2.1, ?_, ?_, ?_⟩
      · have h1 := hprev.2.2.1
        have h2 := hstep.2.2.1
        nlinarith
      · intro k a
        by_cases hkj : k = j
        · subst hkj; simpa using hstep.2.2.2.1 a
        · simp only [hkj, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 k a) (Nat.add_le_add_left (extends_len hstep.2.1) _)
      · intro x hx g hg k hk a
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          exact hstep.2.2.2.2 x hx (g k) (fun b => by rw [evalW_extends hprev.2.1 hx (hin k b), hg k b]) a
        · simp only [hkj, ↓reduceIte]
          rw [evalW_extends hstep.2.1 hx (hprev.2.2.2.1 k a)]
          have hkls : k ∈ ls := by
            rcases List.mem_append.mp hk with h1 | h2
            · exact h1
            · exact False.elim (hkj (List.mem_singleton.mp h2))
          exact hprev.2.2.2.2 x hx g hg k hkls a
  have h := haux (List.finRange t) (List.nodup_finRange t)
  refine ⟨h.1, h.2.1, by simpa [cMobiusAll, foldFin] using h.2.2.1,
    by simpa [cMobiusAll, foldFin] using h.2.2.2.1,
    fun x hx g hg j a => h.2.2.2.2 x hx g hg j (List.mem_finRange j) a⟩

private def cShiftCoord {n d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (r : Fin n) (vBit : ℕ) (st : List Gate × (Fin (lowSet n d).card → ℕ)) :
    List Gate × (Fin (lowSet n d).card → ℕ) :=
  let oldArr := st.2
  foldFin (lowSet n d).card (fun a cur =>
    let S := (enumerate a).val
    if h : r ∉ S ∧ insert r S ∈ lowSet n d then
      let a' := enumerate.symm ⟨insert r S, h.2⟩
      let (gs1, wProd) := mkAnd inputs cur.1 vBit (oldArr a')
      let (gs2, wNew) := mkXor inputs gs1 (oldArr a) wProd
      (gs2, fun b => if b = a then wNew else cur.2 b)
    else cur) (st.1, oldArr)

private theorem cShiftCoord_spec {n d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (r : Fin n) (vBit : ℕ) (gs : List Gate) (arr : Fin (lowSet n d).card → ℕ)
    (hV : ValidG inputs gs) (hv : vBit < inputs + gs.length)
    (harr : ∀ a, arr a < inputs + gs.length) :
    let res := cShiftCoord inputs enumerate r vBit (gs, arr)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 5 * (lowSet n d).card ∧
    (∀ a, res.2 a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (b : F) (c : Finset (Fin n) → F),
      evalW gs x vBit = b →
      (∀ a, evalW gs x (arr a) = c (enumerate a).val) →
      ∀ a, evalW res.1 x (res.2 a) = shiftCoord d r b c (enumerate a).val := by
  have haux : ∀ (l : List (Fin (lowSet n d).card)), l.Nodup →
      let res := l.foldl (fun cur a =>
        let S := (enumerate a).val
        if h : r ∉ S ∧ insert r S ∈ lowSet n d then
          let a' := enumerate.symm ⟨insert r S, h.2⟩
          let (gs1, wProd) := mkAnd inputs cur.1 vBit (arr a')
          let (gs2, wNew) := mkXor inputs gs1 (arr a) wProd
          (gs2, fun b => if b = a then wNew else cur.2 b)
        else cur) (gs, arr)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 5 * l.length ∧
      (∀ a, res.2 a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (bv : F) (c : Finset (Fin n) → F),
        evalW gs x vBit = bv →
        (∀ a, evalW gs x (arr a) = c (enumerate a).val) →
        ∀ a, evalW res.1 x (res.2 a) = if a ∈ l then shiftCoord d r bv c (enumerate a).val else c (enumerate a).val := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, harr, fun x _ bv c _ hc a => by simp [hc a]⟩
    | append_singleton ls a ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hna : a ∉ ls := by
        intro hmem
        exact (List.nodup_append.mp hl).2.2 a hmem a (List.mem_singleton_self a) rfl
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur a =>
        let S := (enumerate a).val
        if h : r ∉ S ∧ insert r S ∈ lowSet n d then
          let a' := enumerate.symm ⟨insert r S, h.2⟩
          let (gs1, wProd) := mkAnd inputs cur.1 vBit (arr a')
          let (gs2, wNew) := mkXor inputs gs1 (arr a) wProd
          (gs2, fun b => if b = a then wNew else cur.2 b)
        else cur) (gs, arr)
      by_cases hcond : r ∉ (enumerate a).val ∧ insert r (enumerate a).val ∈ lowSet n d
      · rw [dite_eq_left hcond]
        set a' := enumerate.symm ⟨insert r (enumerate a).val, hcond.2⟩
        have hv_cur : vBit < inputs + cur.1.length := lt_of_lt_of_le hv (Nat.add_le_add_left (extends_len hprev.2.1) _)
        have ha'_cur : arr a' < inputs + cur.1.length := lt_of_lt_of_le (harr a') (Nat.add_le_add_left (extends_len hprev.2.1) _)
        have hand := mkAnd_spec hprev.1 hv_cur ha'_cur
        set gs1 := (mkAnd inputs cur.1 vBit (arr a')).1
        set wProd := (mkAnd inputs cur.1 vBit (arr a')).2
        have ha_1 : arr a < inputs + gs1.length := lt_of_lt_of_le (harr a) (Nat.add_le_add_left (extends_len (extends_trans hprev.2.1 hand.2.1)) _)
        have hxor := mkXor_spec hand.1 ha_1 hand.2.2.2.1
        set gs2 := (mkXor inputs gs1 (arr a) wProd).1
        set wNew := (mkXor inputs gs1 (arr a) wProd).2
        have hext12 : Extends cur.1 gs2 := extends_trans hand.2.1 hxor.2.1
        have hl_prev : cur.1.length ≤ gs.length + 5 * ls.length := hprev.2.2.1
        have hl_and : gs1.length = cur.1.length + 1 := hand.2.2.1
        have hl_xor : gs2.length = gs1.length + 4 := hxor.2.2.1
        refine ⟨hxor.1, extends_trans hprev.2.1 hext12, by omega, ?_, ?_⟩
        · intro b
          by_cases hba : b = a
          · subst hba; simpa using hxor.2.2.2.1
          · simp only [hba, ↓reduceIte]
            exact lt_of_lt_of_le (hprev.2.2.2.1 b) (Nat.add_le_add_left (extends_len hext12) _)
        · intro x hx bv c hbv hc b
          by_cases hba : b = a
          · subst hba
            simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hxor.2.2.2.2 x hx, evalW_extends (extends_trans hprev.2.1 hand.2.1) hx (harr b),
              hand.2.2.2.2 x hx, evalW_extends hprev.2.1 hx hv, evalW_extends hprev.2.1 hx (harr a'),
              hbv, hc b, hc a']
            have hS' : (enumerate a').val = insert r (enumerate b).val := by simp [a']
            rw [hS']
            simp [shiftCoord, hcond]
          · simp only [hba, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
            rw [evalW_extends hext12 hx (hprev.2.2.2.1 b)]
            exact hprev.2.2.2.2 x hx bv c hbv hc b
      · rw [dite_eq_right hcond]
        have hl_prev := hprev.2.2.1
        refine ⟨hprev.1, hprev.2.1, by omega, hprev.2.2.2.1, ?_⟩
        intro x hx bv c hbv hc b
        by_cases hba : b = a
        · subst hba
          simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          rw [hprev.2.2.2.2 x hx bv c hbv hc b, ite_eq_right hna]
          simp [shiftCoord, hcond]
        · simp only [List.mem_append, List.mem_singleton, hba, or_false]
          exact hprev.2.2.2.2 x hx bv c hbv hc b
  have h := haux (List.finRange (lowSet n d).card) (List.nodup_finRange _)
  simpa [cShiftCoord, foldFin, List.mem_finRange] using h

private def cShiftOne {n d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (vW : Fin n → ℕ) (cW : Fin (lowSet n d).card → ℕ) :
    List Gate × (Fin (lowSet n d).card → ℕ) :=
  foldFin n (fun r cur => cShiftCoord inputs enumerate r (vW r) cur) (gs, cW)

private theorem cShiftOne_spec {n d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (vW : Fin n → ℕ) (cW : Fin (lowSet n d).card → ℕ)
    (hV : ValidG inputs gs) (hv : ∀ r, vW r < inputs + gs.length)
    (hc : ∀ a, cW a < inputs + gs.length) :
    let res := cShiftOne inputs enumerate gs vW cW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 5 * n * (lowSet n d).card ∧
    (∀ a, res.2 a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (v : Vec n) (c : Finset (Fin n) → F),
      (∀ r, evalW gs x (vW r) = v r) →
      (∀ a, evalW gs x (cW a) = c (enumerate a).val) →
      ∀ a, evalW res.1 x (res.2 a) = shiftVec d v c (enumerate a).val := by
  have haux : ∀ (l : List (Fin n)),
      let res := l.foldl (fun cur r => cShiftCoord inputs enumerate r (vW r) cur) (gs, cW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 5 * l.length * (lowSet n d).card ∧
      (∀ a, res.2 a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (v : Vec n) (c : Finset (Fin n) → F),
        (∀ r, evalW gs x (vW r) = v r) →
        (∀ a, evalW gs x (cW a) = c (enumerate a).val) →
        ∀ a, evalW res.1 x (res.2 a) = shiftFold d l v c (enumerate a).val := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hc, fun x _ v c _ hce a => by simpa [shiftFold] using hce a⟩
    | append_singleton ls r ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur r => cShiftCoord inputs enumerate r (vW r) cur) (gs, cW)
      have hvr : vW r < inputs + cur.1.length := lt_of_lt_of_le (hv r) (Nat.add_le_add_left (extends_len ih.2.1) _)
      have hstep := cShiftCoord_spec enumerate r (vW r) cur.1 cur.2 ih.1 hvr ih.2.2.2.1
      refine ⟨hstep.1, extends_trans ih.2.1 hstep.2.1, ?_, hstep.2.2.2.1, ?_⟩
      · have h1 := ih.2.2.1
        have h2 := hstep.2.2.1
        nlinarith
      · intro x hx v c hve hce a
        have hfold : shiftFold d (ls ++ [r]) v c = shiftCoord d r (v r) (shiftFold d ls v c) := by
          simp [shiftFold, List.foldl_append]
        rw [hfold]
        exact hstep.2.2.2.2 x hx (v r) (shiftFold d ls v c)
          (by rw [evalW_extends ih.2.1 hx (hv r), hve r])
          (ih.2.2.2.2 x hx v c hve hce) a
  have h := haux (List.finRange n)
  simpa [cShiftOne, foldFin, shiftVec] using h

private def cXorArr {m : ℕ} (inputs : ℕ) (gs : List Gate) (aW bW : Fin m → ℕ) :
    List Gate × (Fin m → ℕ) :=
  foldFin m (fun i cur =>
    let (gs', w) := mkXor inputs cur.1 (aW i) (bW i)
    (gs', fun k => if k = i then w else cur.2 k)) (gs, aW)

private theorem cXorArr_spec {m : ℕ} {inputs : ℕ} (gs : List Gate) (aW bW : Fin m → ℕ)
    (hV : ValidG inputs gs) (ha : ∀ i, aW i < inputs + gs.length) (hb : ∀ i, bW i < inputs + gs.length) :
    let res := cXorArr inputs gs aW bW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + 4 * m ∧
    (∀ i, res.2 i < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (i : Fin m),
      evalW res.1 x (res.2 i) = evalW gs x (aW i) + evalW gs x (bW i) := by
  have haux : ∀ (l : List (Fin m)), l.Nodup →
      let res := l.foldl (fun cur i =>
        let (gs', w) := mkXor inputs cur.1 (aW i) (bW i)
        (gs', fun k => if k = i then w else cur.2 k)) (gs, aW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length = gs.length + 4 * l.length ∧
      (∀ i, res.2 i < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (i : Fin m), i ∈ l →
        evalW res.1 x (res.2 i) = evalW gs x (aW i) + evalW gs x (bW i) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, ha, fun _ _ _ hi => by cases hi⟩
    | append_singleton ls i ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur i =>
        let (gs', w) := mkXor inputs cur.1 (aW i) (bW i)
        (gs', fun k => if k = i then w else cur.2 k)) (gs, aW)
      have hai : aW i < inputs + cur.1.length := lt_of_lt_of_le (ha i) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hbi : bW i < inputs + cur.1.length := lt_of_lt_of_le (hb i) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hxor := mkXor_spec hprev.1 hai hbi
      refine ⟨hxor.1, extends_trans hprev.2.1 hxor.2.1, by omega, ?_, ?_⟩
      · intro k
        by_cases hki : k = i
        · subst hki; simpa using hxor.2.2.2.1
        · simp only [hki, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 k) (Nat.add_le_add_left (extends_len hxor.2.1) _)
      · intro x hx k hk
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          rw [hxor.2.2.2.2 x hx, evalW_extends hprev.2.1 hx (ha k), evalW_extends hprev.2.1 hx (hb k)]
        · simp only [hki, ↓reduceIte]
          rw [evalW_extends hxor.2.1 hx (hprev.2.2.2.1 k)]
          have hkls : k ∈ ls := by
            rcases List.mem_append.mp hk with h1 | h2
            · exact h1
            · exact False.elim (hki (List.mem_singleton.mp h2))
          exact hprev.2.2.2.2 x hx k hkls
  have h := haux (List.finRange m) (List.nodup_finRange m)
  refine ⟨h.1, h.2.1, by simpa [cXorArr, foldFin] using h.2.2.1,
    by simpa [cXorArr, foldFin] using h.2.2.2.1,
    fun x hx i => h.2.2.2.2 x hx i (List.mem_finRange i)⟩

private def cDeltaAll {n t d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (vW : Fin n → ℕ) :
    List Gate × (Fin t → Fin (lowSet n d).card → ℕ) :=
  foldFin t (fun j cur =>
    let (gs1, sW) := cShiftOne inputs enumerate cur.1 vW (cW j)
    let (gs2, dW) := cXorArr inputs gs1 sW (cW j)
    (gs2, fun k => if k = j then dW else cur.2 k)) (gs, cW)

private theorem cDeltaAll_spec {n t d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (vW : Fin n → ℕ)
    (hV : ValidG inputs gs) (hc : ∀ j a, cW j a < inputs + gs.length) (hv : ∀ r, vW r < inputs + gs.length) :
    let res := cDeltaAll inputs enumerate gs cW vW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + t * (5 * n + 4) * (lowSet n d).card ∧
    (∀ j a, res.2 j a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (c : Fin t → Finset (Fin n) → F) (v : Vec n),
      (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
      (∀ r, evalW gs x (vW r) = v r) →
      ∀ j a, evalW res.1 x (res.2 j a) = delta d c v j (enumerate a).val := by
  have haux : ∀ (l : List (Fin t)), l.Nodup →
      let res := l.foldl (fun cur j =>
        let (gs1, sW) := cShiftOne inputs enumerate cur.1 vW (cW j)
        let (gs2, dW) := cXorArr inputs gs1 sW (cW j)
        (gs2, fun k => if k = j then dW else cur.2 k)) (gs, cW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + l.length * (5 * n + 4) * (lowSet n d).card ∧
      (∀ j a, res.2 j a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (c : Fin t → Finset (Fin n) → F) (v : Vec n),
        (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
        (∀ r, evalW gs x (vW r) = v r) →
        ∀ j ∈ l, ∀ a, evalW res.1 x (res.2 j a) = delta d c v j (enumerate a).val := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hc, fun _ _ _ _ _ _ _ hj => by cases hj⟩
    | append_singleton ls j ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur j =>
        let (gs1, sW) := cShiftOne inputs enumerate cur.1 vW (cW j)
        let (gs2, dW) := cXorArr inputs gs1 sW (cW j)
        (gs2, fun k => if k = j then dW else cur.2 k)) (gs, cW)
      have hv_c : ∀ r, vW r < inputs + cur.1.length :=
        fun r => lt_of_lt_of_le (hv r) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hc_c : ∀ a, cW j a < inputs + cur.1.length :=
        fun a => lt_of_lt_of_le (hc j a) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hsh := cShiftOne_spec enumerate cur.1 vW (cW j) hprev.1 hv_c hc_c
      set gs1 := (cShiftOne inputs enumerate cur.1 vW (cW j)).1
      set sW := (cShiftOne inputs enumerate cur.1 vW (cW j)).2
      have hc_1 : ∀ a, cW j a < inputs + gs1.length :=
        fun a => lt_of_lt_of_le (hc_c a) (Nat.add_le_add_left (extends_len hsh.2.1) _)
      have hxo := cXorArr_spec gs1 sW (cW j) hsh.1 hsh.2.2.2.1 hc_1
      set gs2 := (cXorArr inputs gs1 sW (cW j)).1
      set dW := (cXorArr inputs gs1 sW (cW j)).2
      have hext12 : Extends cur.1 gs2 := extends_trans hsh.2.1 hxo.2.1
      refine ⟨hxo.1, extends_trans hprev.2.1 hext12, ?_, ?_, ?_⟩
      · have h1 := hprev.2.2.1
        have h2 := hsh.2.2.1
        have h3 := hxo.2.2.1
        nlinarith
      · intro k a
        by_cases hkj : k = j
        · subst hkj; simpa using hxo.2.2.2.1 a
        · simp only [hkj, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 k a) (Nat.add_le_add_left (extends_len hext12) _)
      · intro x hx c v hce hve k hk a
        by_cases hkj : k = j
        · subst hkj
          simp only [↓reduceIte]
          rw [hxo.2.2.2.2 x hx a,
            hsh.2.2.2.2 x hx v (c k)
              (fun r => by rw [evalW_extends hprev.2.1 hx (hv r), hve r])
              (fun b => by rw [evalW_extends hprev.2.1 hx (hc k b), hce k b]) a,
            evalW_extends (extends_trans hprev.2.1 hsh.2.1) hx (hc k a), hce k a]
          rfl
        · simp only [hkj, ↓reduceIte]
          rw [evalW_extends hext12 hx (hprev.2.2.2.1 k a)]
          have hkls : k ∈ ls := by
            rcases List.mem_append.mp hk with h1 | h2
            · exact h1
            · exact False.elim (hkj (List.mem_singleton.mp h2))
          exact hprev.2.2.2.2 x hx c v hce hve k hkls a
  have h := haux (List.finRange t) (List.nodup_finRange t)
  refine ⟨h.1, h.2.1, by simpa [cDeltaAll, foldFin] using h.2.2.1,
    by simpa [cDeltaAll, foldFin] using h.2.2.2.1,
    fun x hx c v hce hve j a => h.2.2.2.2 x hx c v hce hve j (List.mem_finRange j) a⟩

private def cEStep {n : ℕ} (inputs : ℕ) (p : Fin n)
    (st : List Gate × (Fin n → Fin n → ℕ) × (Fin n → ℕ)) :
    List Gate × (Fin n → Fin n → ℕ) × (Fin n → ℕ) :=
  let gs0 := st.1
  let EW := st.2.1
  let wW := st.2.2
  let hit := wW p
  let (gs1, empty) := mkNot inputs gs0 (EW p p)
  let (gs2, place) := mkAnd inputs gs1 hit empty
  let (gs3, notPlace) := mkNot inputs gs2 place
  foldFin n (fun q cur =>
    let (g1, pw) := mkAnd inputs cur.1 place (wW q)
    let (g2, newE) := mkXor inputs g1 (EW p q) pw
    let (g3, hE) := mkAnd inputs g2 hit (EW p q)
    let (g4, xw) := mkXor inputs g3 (wW q) hE
    let (g5, newW) := mkAnd inputs g4 notPlace xw
    (g5,
      fun i j => if i = p ∧ j = q then newE else cur.2.1 i j,
      fun j => if j = q then newW else cur.2.2 j)) (gs3, EW, wW)

private theorem cEStep_spec {n : ℕ} {inputs : ℕ} (p : Fin n)
    (gs : List Gate) (EW : Fin n → Fin n → ℕ) (wW : Fin n → ℕ)
    (hV : ValidG inputs gs)
    (hEW : ∀ i j, EW i j < inputs + gs.length) (hwW : ∀ j, wW j < inputs + gs.length) :
    let res := cEStep inputs p (gs, EW, wW)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + 3 + 11 * n ∧
    (∀ i j, res.2.1 i j < inputs + res.1.length) ∧
    (∀ j, res.2.2 j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (E : Mat n) (w : Vec n),
      (∀ i j, evalW gs x (EW i j) = E i j) →
      (∀ j, evalW gs x (wW j) = w j) →
      (∀ i j, evalW res.1 x (res.2.1 i j) = (eStep p (E, w)).1 i j) ∧
      (∀ j, evalW res.1 x (res.2.2 j) = (eStep p (E, w)).2 j) := by
  unfold cEStep
  have h1 := mkNot_spec hV (hEW p p)
  set gs1 := (mkNot inputs gs (EW p p)).1
  set empty := (mkNot inputs gs (EW p p)).2
  have hhit1 : wW p < inputs + gs1.length := lt_of_lt_of_le (hwW p) (Nat.add_le_add_left (extends_len h1.2.1) _)
  have h2 := mkAnd_spec h1.1 hhit1 h1.2.2.2.1
  set gs2 := (mkAnd inputs gs1 (wW p) empty).1
  set place := (mkAnd inputs gs1 (wW p) empty).2
  have h3 := mkNot_spec h2.1 h2.2.2.2.1
  set gs3 := (mkNot inputs gs2 place).1
  set notPlace := (mkNot inputs gs2 place).2
  have hext03 : Extends gs gs3 := extends_trans (extends_trans h1.2.1 h2.2.1) h3.2.1
  have hl1 : gs1.length = gs.length + 1 := h1.2.2.1
  have hl2 : gs2.length = gs1.length + 1 := h2.2.2.1
  have hl3 : gs3.length = gs2.length + 1 := h3.2.2.1
  have hlen3 : gs3.length = gs.length + 3 := by omega
  have hplace3 : place < inputs + gs3.length := lt_of_lt_of_le h2.2.2.2.1 (Nat.add_le_add_left (extends_len h3.2.1) _)
  have hhit3 : wW p < inputs + gs3.length := lt_of_lt_of_le (hwW p) (Nat.add_le_add_left (extends_len hext03) _)
  have hEW3 : ∀ i j, EW i j < inputs + gs3.length := fun i j => lt_of_lt_of_le (hEW i j) (Nat.add_le_add_left (extends_len hext03) _)
  have hwW3 : ∀ j, wW j < inputs + gs3.length := fun j => lt_of_lt_of_le (hwW j) (Nat.add_le_add_left (extends_len hext03) _)
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      let res := l.foldl (fun cur q =>
        let (g1, pw) := mkAnd inputs cur.1 place (wW q)
        let (g2, newE) := mkXor inputs g1 (EW p q) pw
        let (g3, hE) := mkAnd inputs g2 (wW p) (EW p q)
        let (g4, xw) := mkXor inputs g3 (wW q) hE
        let (g5, newW) := mkAnd inputs g4 notPlace xw
        (g5,
          fun i j => if i = p ∧ j = q then newE else cur.2.1 i j,
          fun j => if j = q then newW else cur.2.2 j)) (gs3, EW, wW)
      ValidG inputs res.1 ∧ Extends gs3 res.1 ∧
      res.1.length = gs3.length + 11 * l.length ∧
      (∀ i j, res.2.1 i j < inputs + res.1.length) ∧
      (∀ j, res.2.2 j < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (E : Mat n) (w : Vec n),
        (∀ i j, evalW gs x (EW i j) = E i j) →
        (∀ j, evalW gs x (wW j) = w j) →
        (∀ i j, evalW res.1 x (res.2.1 i j) = if i = p ∧ j ∈ l then (eStep p (E, w)).1 i j else E i j) ∧
        (∀ j, evalW res.1 x (res.2.2 j) = if j ∈ l then (eStep p (E, w)).2 j else w j) := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨h3.1, extends_refl gs3, by simp, hEW3, hwW3, fun x hx E w hEe hwe => ⟨?_, ?_⟩⟩
      · intro i j; simp only [List.foldl_nil, List.not_mem_nil, and_false, ↓reduceIte]
        rw [evalW_extends hext03 hx (hEW i j), hEe i j]
      · intro j; simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte]
        rw [evalW_extends hext03 hx (hwW j), hwe j]
    | append_singleton ls q ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur q =>
        let (g1, pw) := mkAnd inputs cur.1 place (wW q)
        let (g2, newE) := mkXor inputs g1 (EW p q) pw
        let (g3, hE) := mkAnd inputs g2 (wW p) (EW p q)
        let (g4, xw) := mkXor inputs g3 (wW q) hE
        let (g5, newW) := mkAnd inputs g4 notPlace xw
        (g5,
          fun i j => if i = p ∧ j = q then newE else cur.2.1 i j,
          fun j => if j = q then newW else cur.2.2 j)) (gs3, EW, wW)
      have hext0c : Extends gs cur.1 := extends_trans hext03 hprev.2.1
      have hp_c : place < inputs + cur.1.length := lt_of_lt_of_le hplace3 (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hnp_c : notPlace < inputs + cur.1.length := lt_of_lt_of_le h3.2.2.2.1 (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hwq_c : wW q < inputs + cur.1.length := lt_of_lt_of_le (hwW q) (Nat.add_le_add_left (extends_len hext0c) _)
      have hEpq_c : EW p q < inputs + cur.1.length := lt_of_lt_of_le (hEW p q) (Nat.add_le_add_left (extends_len hext0c) _)
      have hhit_c : wW p < inputs + cur.1.length := lt_of_lt_of_le (hwW p) (Nat.add_le_add_left (extends_len hext0c) _)
      have hg1 := mkAnd_spec hprev.1 hp_c hwq_c
      set g1 := (mkAnd inputs cur.1 place (wW q)).1
      set pw := (mkAnd inputs cur.1 place (wW q)).2
      have hEpq_1 : EW p q < inputs + g1.length := lt_of_lt_of_le hEpq_c (Nat.add_le_add_left (extends_len hg1.2.1) _)
      have hg2 := mkXor_spec hg1.1 hEpq_1 hg1.2.2.2.1
      set g2 := (mkXor inputs g1 (EW p q) pw).1
      set newE := (mkXor inputs g1 (EW p q) pw).2
      have hextc2 : Extends cur.1 g2 := extends_trans hg1.2.1 hg2.2.1
      have hhit_2 : wW p < inputs + g2.length := lt_of_lt_of_le hhit_c (Nat.add_le_add_left (extends_len hextc2) _)
      have hEpq_2 : EW p q < inputs + g2.length := lt_of_lt_of_le hEpq_c (Nat.add_le_add_left (extends_len hextc2) _)
      have hg3 := mkAnd_spec hg2.1 hhit_2 hEpq_2
      set g3 := (mkAnd inputs g2 (wW p) (EW p q)).1
      set hE := (mkAnd inputs g2 (wW p) (EW p q)).2
      have hextc3 : Extends cur.1 g3 := extends_trans hextc2 hg3.2.1
      have hwq_3 : wW q < inputs + g3.length := lt_of_lt_of_le hwq_c (Nat.add_le_add_left (extends_len hextc3) _)
      have hg4 := mkXor_spec hg3.1 hwq_3 hg3.2.2.2.1
      set g4 := (mkXor inputs g3 (wW q) hE).1
      set xw := (mkXor inputs g3 (wW q) hE).2
      have hextc4 : Extends cur.1 g4 := extends_trans hextc3 hg4.2.1
      have hnp_4 : notPlace < inputs + g4.length := lt_of_lt_of_le hnp_c (Nat.add_le_add_left (extends_len hextc4) _)
      have hg5 := mkAnd_spec hg4.1 hnp_4 hg4.2.2.2.1
      set g5 := (mkAnd inputs g4 notPlace xw).1
      set newW := (mkAnd inputs g4 notPlace xw).2
      have hextc5 : Extends cur.1 g5 := extends_trans hextc4 hg5.2.1
      have hext25 : Extends g2 g5 := extends_trans (extends_trans hg3.2.1 hg4.2.1) hg5.2.1
      have hlp : cur.1.length = gs3.length + 11 * ls.length := hprev.2.2.1
      have hlg1 : g1.length = cur.1.length + 1 := hg1.2.2.1
      have hlg2 : g2.length = g1.length + 4 := hg2.2.2.1
      have hlg3 : g3.length = g2.length + 1 := hg3.2.2.1
      have hlg4 : g4.length = g3.length + 4 := hg4.2.2.1
      have hlg5 : g5.length = g4.length + 1 := hg5.2.2.1
      refine ⟨hg5.1, extends_trans hprev.2.1 hextc5, by omega, ?_, ?_, ?_⟩
      · intro i j
        by_cases hij : i = p ∧ j = q
        · simp only [hij, and_self, ↓reduceIte]
          exact lt_of_lt_of_le hg2.2.2.2.1 (Nat.add_le_add_left (extends_len hext25) _)
        · simp only [hij, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 i j) (Nat.add_le_add_left (extends_len hextc5) _)
      · intro j
        by_cases hjq : j = q
        · subst hjq; simpa using hg5.2.2.2.1
        · simp only [hjq, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.2.1 j) (Nat.add_le_add_left (extends_len hextc5) _)
      · intro x hx E w hEe hwe
        have hv_place : evalW cur.1 x place = w p * (1 + E p p) := by
          rw [evalW_extends hprev.2.1 hx hplace3, evalW_extends h3.2.1 hx h2.2.2.2.1,
            h2.2.2.2.2 x hx, evalW_extends h1.2.1 hx (hwW p), h1.2.2.2.2 x hx, hwe p, hEe p p]
        have hv_nplace : evalW g4 x notPlace = 1 + w p * (1 + E p p) := by
          rw [evalW_extends hextc4 hx hnp_c, evalW_extends hprev.2.1 hx h3.2.2.2.1,
            h3.2.2.2.2 x hx, h2.2.2.2.2 x hx, evalW_extends h1.2.1 hx (hwW p),
            h1.2.2.2.2 x hx, hwe p, hEe p p]
        have hv_newE : evalW g5 x newE = E p q + w p * (1 + E p p) * w q := by
          rw [evalW_extends hext25 hx hg2.2.2.2.1, hg2.2.2.2.2 x hx,
            evalW_extends (extends_trans hext0c hg1.2.1) hx (hEW p q),
            hg1.2.2.2.2 x hx, hv_place, evalW_extends hext0c hx (hwW q), hEe p q, hwe q]
        have hv_newW : evalW g5 x newW = (1 + w p * (1 + E p p)) * (w q + w p * E p q) := by
          rw [hg5.2.2.2.2 x hx, hv_nplace, hg4.2.2.2.2 x hx,
            evalW_extends (extends_trans hext0c hextc3) hx (hwW q),
            hg3.2.2.2.2 x hx, evalW_extends (extends_trans hext0c hextc2) hx (hwW p),
            evalW_extends (extends_trans hext0c hextc2) hx (hEW p q), hwe q, hwe p, hEe p q]
        constructor
        · intro i j
          by_cases hij : i = p ∧ j = q
          · rcases hij with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hv_newE]; simp [eStep]
          · simp only [hij, ↓reduceIte]
            rw [evalW_extends hextc5 hx (hprev.2.2.2.1 i j),
              (hprev.2.2.2.2.2 x hx E w hEe hwe).1 i j]
            by_cases hip : i = p
            · subst hip
              have hjne : j ≠ q := fun h => hij ⟨rfl, h⟩
              simp [hjne]
            · simp [hip]
        · intro j
          by_cases hjq : j = q
          · subst hjq
            simp only [↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hv_newW]; rfl
          · simp only [hjq, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
            rw [evalW_extends hextc5 hx (hprev.2.2.2.2.1 j),
              (hprev.2.2.2.2.2 x hx E w hEe hwe).2 j]
  have h := haux (List.finRange n) (List.nodup_finRange n)
  dsimp only [foldFin]
  refine ⟨h.1, extends_trans hext03 h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, fun x hx E w hEe hwe => ?_⟩
  · have hlen := h.2.2.1; rw [List.length_finRange] at hlen; rw [hlen, hlen3]
  · have he := h.2.2.2.2.2 x hx E w hEe hwe
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · have h1 := he.1 i j
      simp only [List.mem_finRange, and_true] at h1
      rw [h1]
      by_cases hip : i = p
      · simp [hip]
      · simp [hip, eStep]
    · simpa [List.mem_finRange] using he.2 j

private def cInsertRowFold {n : ℕ} (inputs : ℕ) (k : ℕ) (hk : k ≤ n)
    (st : List Gate × (Fin n → Fin n → ℕ) × (Fin n → ℕ)) :
    List Gate × (Fin n → Fin n → ℕ) × (Fin n → ℕ) :=
  match k with
  | 0 => st
  | k' + 1 => cEStep inputs ⟨k', by omega⟩ (cInsertRowFold inputs k' (by omega) st)

private def cInsertRow {n : ℕ} (inputs : ℕ)
    (gs : List Gate) (EW : Fin n → Fin n → ℕ) (wW : Fin n → ℕ) :
    List Gate × (Fin n → Fin n → ℕ) :=
  let res := cInsertRowFold inputs n le_rfl (gs, EW, wW)
  (res.1, res.2.1)

private theorem cInsertRowFold_spec {n : ℕ} {inputs : ℕ} (k : ℕ) (hk : k ≤ n)
    (gs : List Gate) (EW : Fin n → Fin n → ℕ) (wW : Fin n → ℕ)
    (hV : ValidG inputs gs)
    (hEW : ∀ i j, EW i j < inputs + gs.length) (hwW : ∀ j, wW j < inputs + gs.length) :
    let res := cInsertRowFold inputs k hk (gs, EW, wW)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + k * (3 + 11 * n) ∧
    (∀ i j, res.2.1 i j < inputs + res.1.length) ∧
    (∀ j, res.2.2 j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (E : Mat n) (w : Vec n),
      (∀ i j, evalW gs x (EW i j) = E i j) →
      (∀ j, evalW gs x (wW j) = w j) →
      (∀ i j, evalW res.1 x (res.2.1 i j) = (insertRowFold k hk (E, w)).1 i j) ∧
      (∀ j, evalW res.1 x (res.2.2 j) = (insertRowFold k hk (E, w)).2 j) := by
  induction k with
  | zero =>
    exact ⟨hV, extends_refl gs, by simp [cInsertRowFold], hEW, hwW, fun x _ E w hEe hwe => ⟨hEe, hwe⟩⟩
  | succ k' ih =>
    have hprev := ih (by omega)
    set cur := cInsertRowFold inputs k' (by omega) (gs, EW, wW)
    have hstep := cEStep_spec ⟨k', by omega⟩ cur.1 cur.2.1 cur.2.2 hprev.1 hprev.2.2.2.1 hprev.2.2.2.2.1
    dsimp only [cInsertRowFold]
    refine ⟨hstep.1, extends_trans hprev.2.1 hstep.2.1, ?_, hstep.2.2.2.1, hstep.2.2.2.2.1, ?_⟩
    · have h1 := hprev.2.2.1
      have h2 := hstep.2.2.1
      nlinarith
    · intro x hx E w hEe hwe
      have hp := hprev.2.2.2.2.2 x hx E w hEe hwe
      exact hstep.2.2.2.2.2 x hx _ _ hp.1 hp.2

private def cInsertRows {n : ℕ} (inputs : ℕ) (gs : List Gate) (rowsW : List (Fin n → ℕ)) :
    List Gate × (Fin n → Fin n → ℕ) :=
  rowsW.foldl (fun cur wW => cInsertRow inputs cur.1 cur.2 wW) (gs, fun _ _ => 0)

private theorem forall2_append' {α β : Type*} {R : α → β → Prop}
    {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private theorem forall2_append_singleton_left {α β : Type*} {R : α → β → Prop}
    {rs : List α} {w : α} {rows : List β}
    (h : List.Forall₂ R (rs ++ [w]) rows) :
    ∃ rs' r', List.Forall₂ R rs rs' ∧ R w r' ∧ rows = rs' ++ [r'] := by
  induction rs generalizing rows with
  | nil =>
    cases h with
    | cons hr hnil =>
      cases hnil
      exact ⟨[], _, List.Forall₂.nil, hr, rfl⟩
  | cons a as ih =>
    cases h with
    | cons ha hrest =>
      obtain ⟨rs', r', h1, h2, rfl⟩ := ih hrest
      exact ⟨_ :: rs', r', List.Forall₂.cons ha h1, h2, rfl⟩

private theorem cInsertRows_spec {n : ℕ} {inputs : ℕ} (h0 : 0 < inputs)
    (gs : List Gate) (rowsW : List (Fin n → ℕ))
    (hV : ValidG inputs gs) (hrows : ∀ wW ∈ rowsW, ∀ j, wW j < inputs + gs.length) :
    let res := cInsertRows inputs gs rowsW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + rowsW.length * (n * (3 + 11 * n)) ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false)
      (rows : List (Vec n)),
      List.Forall₂ (fun wW r => ∀ j, evalW gs x (wW j) = r j) rowsW rows →
      ∀ i j, evalW res.1 x (res.2 i j) = insertRows rows i j := by
  induction rowsW using List.reverseRecOn with
  | nil =>
    dsimp only [cInsertRows, List.foldl_nil]
    refine ⟨hV, extends_refl gs, by simp, fun _ _ => by omega, ?_⟩
    intro x hx hx0 rows hrel i j
    cases hrel
    simp only [insertRows, List.foldl_nil]
    have hzero : evalW gs x 0 = 0 := by
      unfold evalW
      obtain ⟨ex, hex⟩ := wiresG_prefix gs x
      rw [hex, getD_append_left' x ex false (by omega), hx0]
      rfl
    exact hzero
  | append_singleton rs wW ih =>
    have hrs : ∀ w ∈ rs, ∀ j, w j < inputs + gs.length :=
      fun w hw => hrows w (List.mem_append_left _ hw)
    have hprev := ih hrs
    simp only [cInsertRows, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_cons, List.length_nil]
    change let res := cInsertRow inputs (cInsertRows inputs gs rs).1 (cInsertRows inputs gs rs).2 wW; _
    set cur := cInsertRows inputs gs rs
    have hwW_c : ∀ j, wW j < inputs + cur.1.length :=
      fun j => lt_of_lt_of_le (hrows wW (List.mem_append_right _ (List.mem_singleton_self _)) j)
        (Nat.add_le_add_left (extends_len hprev.2.1) _)
    have hstep := cInsertRowFold_spec n le_rfl cur.1 cur.2 wW hprev.1 hprev.2.2.2.1 hwW_c
    dsimp only [cInsertRow]
    refine ⟨hstep.1, extends_trans hprev.2.1 hstep.2.1, ?_, hstep.2.2.2.1, ?_⟩
    · have h1 : cur.1.length = gs.length + rs.length * (n * (3 + 11 * n)) := hprev.2.2.1
      have h2 : (cInsertRowFold inputs n le_rfl (cur.1, cur.2, wW)).1.length = cur.1.length + n * (3 + 11 * n) := hstep.2.2.1
      change (cInsertRowFold inputs n le_rfl (cur.1, cur.2, wW)).1.length = _
      nlinarith
    · intro x hx hx0 rows hrel i j
      obtain ⟨rs', r', hrel1, hrel2, rfl⟩ := forall2_append_singleton_left hrel
      have hfold : insertRows (rs' ++ [r']) = insertRow (insertRows rs') r' := by
        simp [insertRows, List.foldl_append]
      rw [hfold]
      exact (hstep.2.2.2.2.2 x hx (insertRows rs') r'
        (hprev.2.2.2.2 x hx hx0 rs' hrel1)
        (fun k => by
          rw [evalW_extends hprev.2.1 hx (hrows wW (List.mem_append_right _ (List.mem_singleton_self _)) k)]
          exact hrel2 k)).1 i j

private def cBackStep {n : ℕ} (inputs : ℕ) (p : Fin n)
    (st : List Gate × (Fin n → Fin n → ℕ)) : List Gate × (Fin n → Fin n → ℕ) :=
  let RW := st.2
  foldFin n (fun i cur =>
    if i.val < p.val then
      foldFin n (fun q cur2 =>
        let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
        let (g2, sum) := mkXor inputs g1 (RW i q) prod
        (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) cur
    else cur) (st.1, RW)

private theorem cBackStep_spec {n : ℕ} {inputs : ℕ} (p : Fin n)
    (gs : List Gate) (RW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs) (hRW : ∀ i j, RW i j < inputs + gs.length) :
    let res := cBackStep inputs p (gs, RW)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 5 * n * n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
      (∀ i j, evalW gs x (RW i j) = R i j) →
      ∀ i j, evalW res.1 x (res.2 i j) = backStep p R i j := by
  have hinner : ∀ (i : Fin n) (gs0 : List Gate) (M0 : Fin n → Fin n → ℕ),
      ValidG inputs gs0 → Extends gs gs0 →
      (∀ r c, M0 r c < inputs + gs0.length) →
      let res := foldFin n (fun q cur2 =>
        let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
        let (g2, sum) := mkXor inputs g1 (RW i q) prod
        (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) (gs0, M0)
      ValidG inputs res.1 ∧ Extends gs0 res.1 ∧
      res.1.length = gs0.length + 5 * n ∧
      (∀ r c, res.2 r c < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
        (∀ r c, evalW gs x (RW r c) = R r c) →
        ∀ r c, evalW res.1 x (res.2 r c) =
          if r = i then R i c + R i p * R p c else evalW gs0 x (M0 r c) := by
    intro i gs0 M0 hV0 hext0 hM0
    have hl_aux : ∀ (l : List (Fin n)), l.Nodup →
        let res := l.foldl (fun cur2 q =>
          let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
          let (g2, sum) := mkXor inputs g1 (RW i q) prod
          (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) (gs0, M0)
        ValidG inputs res.1 ∧ Extends gs0 res.1 ∧
        res.1.length = gs0.length + 5 * l.length ∧
        (∀ r c, res.2 r c < inputs + res.1.length) ∧
        ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
          (∀ r c, evalW gs x (RW r c) = R r c) →
          ∀ r c, evalW res.1 x (res.2 r c) =
            if r = i ∧ c ∈ l then R i c + R i p * R p c else evalW gs0 x (M0 r c) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil =>
        refine ⟨hV0, extends_refl gs0, by simp, hM0, fun x _ R _ r c => by simp⟩
      | append_singleton ls q ih =>
        have hls : ls.Nodup := (List.nodup_append.mp hl).1
        have hprev := ih hls
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_cons, List.length_nil]
        set cur2 := ls.foldl (fun cur2 q =>
          let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
          let (g2, sum) := mkXor inputs g1 (RW i q) prod
          (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) (gs0, M0)
        have hext_gc : Extends gs cur2.1 := extends_trans hext0 hprev.2.1
        have h1w : RW i p < inputs + cur2.1.length := lt_of_lt_of_le (hRW i p) (Nat.add_le_add_left (extends_len hext_gc) _)
        have h2w : RW p q < inputs + cur2.1.length := lt_of_lt_of_le (hRW p q) (Nat.add_le_add_left (extends_len hext_gc) _)
        have hg1 := mkAnd_spec hprev.1 h1w h2w
        set g1 := (mkAnd inputs cur2.1 (RW i p) (RW p q)).1
        set prod := (mkAnd inputs cur2.1 (RW i p) (RW p q)).2
        have h3w : RW i q < inputs + g1.length := lt_of_lt_of_le (hRW i q) (Nat.add_le_add_left (extends_len (extends_trans hext_gc hg1.2.1)) _)
        have hg2 := mkXor_spec hg1.1 h3w hg1.2.2.2.1
        set g2 := (mkXor inputs g1 (RW i q) prod).1
        set sum := (mkXor inputs g1 (RW i q) prod).2
        have hextc2 : Extends cur2.1 g2 := extends_trans hg1.2.1 hg2.2.1
        have hlp : cur2.1.length = gs0.length + 5 * ls.length := hprev.2.2.1
        have hlg1 : g1.length = cur2.1.length + 1 := hg1.2.2.1
        have hlg2 : g2.length = g1.length + 4 := hg2.2.2.1
        refine ⟨hg2.1, extends_trans hprev.2.1 hextc2, by omega, ?_, ?_⟩
        · intro r c
          by_cases hrc : r = i ∧ c = q
          · simp only [hrc, and_self, ↓reduceIte]; exact hg2.2.2.2.1
          · simp only [hrc, ↓reduceIte]
            exact lt_of_lt_of_le (hprev.2.2.2.1 r c) (Nat.add_le_add_left (extends_len hextc2) _)
        · intro x hx R hRe r c
          by_cases hrc : r = i ∧ c = q
          · rcases hrc with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hg2.2.2.2.2 x hx, evalW_extends (extends_trans hext_gc hg1.2.1) hx (hRW r c),
              hg1.2.2.2.2 x hx, evalW_extends hext_gc hx (hRW r p),
              evalW_extends hext_gc hx (hRW p c), hRe r c, hRe r p, hRe p c]
          · simp only [hrc, ↓reduceIte]
            rw [evalW_extends hextc2 hx (hprev.2.2.2.1 r c),
              hprev.2.2.2.2 x hx R hRe r c]
            by_cases hri : r = i
            · subst hri
              have hcq : c ≠ q := fun h => hrc ⟨rfl, h⟩
              simp [hcq]
            · simp [hri]
    have h := hl_aux (List.finRange n) (List.nodup_finRange n)
    simpa [foldFin, List.mem_finRange] using h
  have houter : ∀ (l : List (Fin n)), l.Nodup →
      let res := l.foldl (fun cur i =>
        if i.val < p.val then
          foldFin n (fun q cur2 =>
            let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
            let (g2, sum) := mkXor inputs g1 (RW i q) prod
            (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) cur
        else cur) (gs, RW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + 5 * l.length * n ∧
      (∀ r c, res.2 r c < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
        (∀ r c, evalW gs x (RW r c) = R r c) →
        ∀ r c, evalW res.1 x (res.2 r c) =
          if r ∈ l ∧ r.val < p.val then R r c + R r p * R p c else R r c := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hRW, fun x _ R hRe r c => by simp [hRe r c]⟩
    | append_singleton ls i ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hni : i ∉ ls := by
        intro hmem
        exact (List.nodup_append.mp hl).2.2 i hmem i (List.mem_singleton_self i) rfl
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur i =>
        if i.val < p.val then
          foldFin n (fun q cur2 =>
            let (g1, prod) := mkAnd inputs cur2.1 (RW i p) (RW p q)
            let (g2, sum) := mkXor inputs g1 (RW i q) prod
            (g2, fun r c => if r = i ∧ c = q then sum else cur2.2 r c)) cur
        else cur) (gs, RW)
      by_cases hlt : i.val < p.val
      · simp only [hlt, ↓reduceIte]
        have hin := hinner i cur.1 cur.2 hprev.1 hprev.2.1 hprev.2.2.2.1
        refine ⟨hin.1, extends_trans hprev.2.1 hin.2.1, ?_, hin.2.2.2.1, ?_⟩
        · have h1 := hprev.2.2.1
          have h2 := hin.2.2.1
          nlinarith
        · intro x hx R hRe r c
          rw [hin.2.2.2.2 x hx R hRe r c]
          by_cases hri : r = i
          · subst hri; simp [hlt]
          · simp only [hri, ↓reduceIte]
            rw [hprev.2.2.2.2 x hx R hRe r c]
            simp [hri]
      · simp only [hlt, ↓reduceIte]
        refine ⟨hprev.1, hprev.2.1, ?_, hprev.2.2.2.1, ?_⟩
        · have h1 := hprev.2.2.1; nlinarith
        · intro x hx R hRe r c
          rw [hprev.2.2.2.2 x hx R hRe r c]
          by_cases hri : r = i
          · subst hri; simp [hni, hlt]
          · simp [hri]
  have h := houter (List.finRange n) (List.nodup_finRange n)
  refine ⟨h.1, h.2.1, by simpa [cBackStep, foldFin] using h.2.2.1,
    by simpa [cBackStep, foldFin] using h.2.2.2.1, fun x hx R hRe r c => ?_⟩
  simpa [cBackStep, foldFin, backStep, List.mem_finRange] using h.2.2.2.2 x hx R hRe r c

private def cBackFold {n : ℕ} (inputs : ℕ) (k : ℕ) (hk : k ≤ n)
    (st : List Gate × (Fin n → Fin n → ℕ)) : List Gate × (Fin n → Fin n → ℕ) :=
  match k with
  | 0 => st
  | k' + 1 => cBackFold inputs k' (by omega) (cBackStep inputs ⟨k', by omega⟩ st)

private theorem cBackFold_spec {n : ℕ} {inputs : ℕ} (k : ℕ) (hk : k ≤ n)
    (gs : List Gate) (RW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs) (hRW : ∀ i j, RW i j < inputs + gs.length) :
    let res := cBackFold inputs k hk (gs, RW)
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + 5 * k * n * n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
      (∀ i j, evalW gs x (RW i j) = R i j) →
      ∀ i j, evalW res.1 x (res.2 i j) = backFold k hk R i j := by
  induction k generalizing gs RW with
  | zero =>
    dsimp only [cBackFold]
    exact ⟨hV, extends_refl gs, by simp, hRW, fun x _ R hRe i j => hRe i j⟩
  | succ k' ih =>
    have hstep := cBackStep_spec ⟨k', by omega⟩ gs RW hV hRW
    set st1 := cBackStep inputs ⟨k', by omega⟩ (gs, RW)
    have hrest := ih (by omega) st1.1 st1.2 hstep.1 hstep.2.2.2.1
    dsimp only [cBackFold]
    refine ⟨hrest.1, extends_trans hstep.2.1 hrest.2.1, ?_, hrest.2.2.2.1, ?_⟩
    · have h1 := hstep.2.2.1
      have h2 := hrest.2.2.1
      nlinarith
    · intro x hx R hRe i j
      exact hrest.2.2.2.2 x hx (backStep ⟨k', by omega⟩ R) (hstep.2.2.2.2 x hx R hRe) i j

private def cRREF {n : ℕ} (inputs : ℕ) (gs : List Gate) (rowsW : List (Fin n → ℕ)) :
    List Gate × (Fin n → Fin n → ℕ) :=
  let st := cInsertRows inputs gs rowsW
  cBackFold inputs n le_rfl st

private theorem cRREF_spec {n : ℕ} {inputs : ℕ} (h0 : 0 < inputs)
    (gs : List Gate) (rowsW : List (Fin n → ℕ))
    (hV : ValidG inputs gs) (hrows : ∀ wW ∈ rowsW, ∀ j, wW j < inputs + gs.length) :
    let res := cRREF inputs gs rowsW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + rowsW.length * (n * (3 + 11 * n)) + 5 * n * n * n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false)
      (rows : List (Vec n)),
      List.Forall₂ (fun wW r => ∀ j, evalW gs x (wW j) = r j) rowsW rows →
      ∀ i j, evalW res.1 x (res.2 i j) = rref rows i j := by
  unfold cRREF
  have h1 := cInsertRows_spec h0 gs rowsW hV hrows
  set st := cInsertRows inputs gs rowsW
  have h2 := cBackFold_spec n le_rfl st.1 st.2 h1.1 h1.2.2.2.1
  refine ⟨h2.1, extends_trans h1.2.1 h2.2.1, ?_, h2.2.2.2.1, ?_⟩
  · have ha := h1.2.2.1
    have hb := h2.2.2.1
    nlinarith
  · intro x hx hx0 rows hrel i j
    exact h2.2.2.2.2 x hx (insertRows rows) (h1.2.2.2.2 x hx hx0 rows hrel) i j

private def cKerProj {n : ℕ} (inputs : ℕ) (gs : List Gate) (RW : Fin n → Fin n → ℕ) :
    List Gate × (Fin n → Fin n → ℕ) :=
  foldFin n (fun i cur =>
    let (gs', w) := mkNot inputs cur.1 (RW i i)
    (gs', fun r c => if r = i ∧ c = i then w else cur.2 r c)) (gs, RW)

private theorem cKerProj_spec {n : ℕ} {inputs : ℕ} (gs : List Gate) (RW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs) (hRW : ∀ i j, RW i j < inputs + gs.length) :
    let res := cKerProj inputs gs RW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
      (∀ i j, evalW gs x (RW i j) = R i j) →
      ∀ i j, evalW res.1 x (res.2 i j) = kerProj R i j := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      let res := l.foldl (fun cur i =>
        let (gs', w) := mkNot inputs cur.1 (RW i i)
        (gs', fun r c => if r = i ∧ c = i then w else cur.2 r c)) (gs, RW)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length = gs.length + l.length ∧
      (∀ r c, res.2 r c < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (R : Mat n),
        (∀ r c, evalW gs x (RW r c) = R r c) →
        ∀ r c, evalW res.1 x (res.2 r c) = if r = c ∧ r ∈ l then 1 + R r c else R r c := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, hRW, fun x _ R hRe r c => by simp [hRe r c]⟩
    | append_singleton ls i ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur i =>
        let (gs', w) := mkNot inputs cur.1 (RW i i)
        (gs', fun r c => if r = i ∧ c = i then w else cur.2 r c)) (gs, RW)
      have hii : RW i i < inputs + cur.1.length := lt_of_lt_of_le (hRW i i) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hnot := mkNot_spec hprev.1 hii
      have hlp := hprev.2.2.1; have hln := hnot.2.2.1
      refine ⟨hnot.1, extends_trans hprev.2.1 hnot.2.1, by omega, ?_, ?_⟩
      · intro r c
        by_cases hrc : r = i ∧ c = i
        · simp only [hrc, and_self, ↓reduceIte]; exact hnot.2.2.2.1
        · simp only [hrc, ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 r c) (Nat.add_le_add_left (extends_len hnot.2.1) _)
      · intro x hx R hRe r c
        by_cases hrc : r = i ∧ c = i
        · rcases hrc with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
          rw [hnot.2.2.2.2 x hx, evalW_extends hprev.2.1 hx (hRW c c), hRe c c]
        · simp only [hrc, ↓reduceIte]
          rw [evalW_extends hnot.2.1 hx (hprev.2.2.2.1 r c), hprev.2.2.2.2 x hx R hRe r c]
          by_cases hrc' : r = c
          · subst hrc'
            have hri : r ≠ i := fun h => hrc ⟨h, h⟩
            simp [hri]
          · simp [hrc']
  have h := haux (List.finRange n) (List.nodup_finRange n)
  refine ⟨h.1, h.2.1, by simpa [cKerProj, foldFin] using h.2.2.1,
    by simpa [cKerProj, foldFin] using h.2.2.2.1, fun x hx R hRe r c => ?_⟩
  dsimp only [cKerProj, foldFin]
  have he := h.2.2.2.2 x hx R hRe r c
  simp only [List.mem_finRange, and_true] at he
  rw [he]
  unfold kerProj
  split_ifs <;> simp

private def cDot {n : ℕ} (inputs : ℕ) (gs : List Gate) (aW bW : Fin n → ℕ) : List Gate × ℕ :=
  foldFin n (fun k cur =>
    let (g1, p) := mkAnd inputs cur.1 (aW k) (bW k)
    mkXor inputs g1 cur.2 p) (gs, 0)

private theorem cDot_spec {n : ℕ} {inputs : ℕ} (h0 : 0 < inputs) (gs : List Gate)
    (aW bW : Fin n → ℕ) (hV : ValidG inputs gs)
    (ha : ∀ k, aW k < inputs + gs.length) (hb : ∀ k, bW k < inputs + gs.length) :
    let res := cDot inputs gs aW bW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + 5 * n ∧
    res.2 < inputs + res.1.length ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false),
      evalW res.1 x res.2 = ∑ k : Fin n, evalW gs x (aW k) * evalW gs x (bW k) := by
  have haux : ∀ (l : List (Fin n)),
      let res := l.foldl (fun cur k =>
        let (g1, p) := mkAnd inputs cur.1 (aW k) (bW k)
        mkXor inputs g1 cur.2 p) (gs, 0)
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length = gs.length + 5 * l.length ∧
      res.2 < inputs + res.1.length ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false),
        evalW res.1 x res.2 = (l.map fun k => evalW gs x (aW k) * evalW gs x (bW k)).sum := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      dsimp only [List.foldl_nil]
      refine ⟨hV, extends_refl gs, by simp, by omega, fun x hx hx0 => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      unfold evalW
      obtain ⟨ex, hex⟩ := wiresG_prefix gs x
      rw [hex, getD_append_left' x ex false (by omega), hx0]; rfl
    | append_singleton ls k ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil, List.map_append, List.map_cons, List.map_nil,
        List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      set cur := ls.foldl (fun cur k =>
        let (g1, p) := mkAnd inputs cur.1 (aW k) (bW k)
        mkXor inputs g1 cur.2 p) (gs, 0)
      have hak : aW k < inputs + cur.1.length := lt_of_lt_of_le (ha k) (Nat.add_le_add_left (extends_len ih.2.1) _)
      have hbk : bW k < inputs + cur.1.length := lt_of_lt_of_le (hb k) (Nat.add_le_add_left (extends_len ih.2.1) _)
      have hg1 := mkAnd_spec ih.1 hak hbk
      set g1 := (mkAnd inputs cur.1 (aW k) (bW k)).1
      set p := (mkAnd inputs cur.1 (aW k) (bW k)).2
      have hacc1 : cur.2 < inputs + g1.length := lt_of_lt_of_le ih.2.2.2.1 (Nat.add_le_add_left (extends_len hg1.2.1) _)
      have hg2 := mkXor_spec hg1.1 hacc1 hg1.2.2.2.1
      have hli : cur.1.length = gs.length + 5 * ls.length := ih.2.2.1
      have hlg1 : g1.length = cur.1.length + 1 := hg1.2.2.1
      have hlg2 : (mkXor inputs g1 cur.2 p).1.length = g1.length + 4 := hg2.2.2.1
      refine ⟨hg2.1, extends_trans ih.2.1 (extends_trans hg1.2.1 hg2.2.1), by omega, hg2.2.2.2.1, ?_⟩
      intro x hx hx0
      rw [hg2.2.2.2.2 x hx, evalW_extends hg1.2.1 hx ih.2.2.2.1, ih.2.2.2.2 x hx hx0,
        hg1.2.2.2.2 x hx, evalW_extends ih.2.1 hx (ha k), evalW_extends ih.2.1 hx (hb k)]
  have h := haux (List.finRange n)
  refine ⟨h.1, h.2.1, by simpa [cDot, foldFin] using h.2.2.1,
    by simpa [cDot, foldFin] using h.2.2.2.1, fun x hx hx0 => ?_⟩
  change evalW (List.foldl _ (gs, 0) (List.finRange n)).1 x
    (List.foldl _ (gs, 0) (List.finRange n)).2 = _
  rw [h.2.2.2.2 x hx hx0, ← Fin.sum_univ_def]

private def cMatMul {n : ℕ} (inputs : ℕ) (gs : List Gate) (AW BW : Fin n → Fin n → ℕ) :
    List Gate × (Fin n → Fin n → ℕ) :=
  foldFin n (fun i cur =>
    foldFin n (fun j cur2 =>
      let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
      (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) cur) (gs, fun _ _ => 0)

private theorem cMatMul_spec {n : ℕ} {inputs : ℕ} (h0 : 0 < inputs)
    (gs : List Gate) (AW BW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs)
    (hA : ∀ i j, AW i j < inputs + gs.length) (hB : ∀ i j, BW i j < inputs + gs.length) :
    let res := cMatMul inputs gs AW BW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length = gs.length + 5 * n * n * n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false) (A B : Mat n),
      (∀ i j, evalW gs x (AW i j) = A i j) →
      (∀ i j, evalW gs x (BW i j) = B i j) →
      ∀ i j, evalW res.1 x (res.2 i j) = matMul A B i j := by
  have hrow : ∀ (i : Fin n) (gs0 : List Gate) (M0 : Fin n → Fin n → ℕ),
      ValidG inputs gs0 → Extends gs gs0 → (∀ r c, M0 r c < inputs + gs0.length) →
      let res := foldFin n (fun j cur2 =>
        let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
        (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) (gs0, M0)
      ValidG inputs res.1 ∧ Extends gs0 res.1 ∧
      res.1.length = gs0.length + 5 * n * n ∧
      (∀ r c, res.2 r c < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false) (A B : Mat n),
        (∀ r c, evalW gs x (AW r c) = A r c) →
        (∀ r c, evalW gs x (BW r c) = B r c) →
        ∀ r c, evalW res.1 x (res.2 r c) = if r = i then matMul A B i c else evalW gs0 x (M0 r c) := by
    intro i gs0 M0 hV0 hext0 hM0
    have hl_aux : ∀ (l : List (Fin n)), l.Nodup →
        let res := l.foldl (fun cur2 j =>
          let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
          (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) (gs0, M0)
        ValidG inputs res.1 ∧ Extends gs0 res.1 ∧
        res.1.length = gs0.length + 5 * n * l.length ∧
        (∀ r c, res.2 r c < inputs + res.1.length) ∧
        ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false) (A B : Mat n),
          (∀ r c, evalW gs x (AW r c) = A r c) →
          (∀ r c, evalW gs x (BW r c) = B r c) →
          ∀ r c, evalW res.1 x (res.2 r c) = if r = i ∧ c ∈ l then matMul A B i c else evalW gs0 x (M0 r c) := by
      intro l hl
      induction l using List.reverseRecOn with
      | nil =>
        refine ⟨hV0, extends_refl gs0, by simp, hM0, fun x _ _ A B _ _ r c => by simp⟩
      | append_singleton ls j ih =>
        have hls : ls.Nodup := (List.nodup_append.mp hl).1
        have hprev := ih hls
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
          List.length_cons, List.length_nil]
        set cur2 := ls.foldl (fun cur2 j =>
          let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
          (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) (gs0, M0)
        have hext_gc : Extends gs cur2.1 := extends_trans hext0 hprev.2.1
        have hAk : ∀ k, AW i k < inputs + cur2.1.length := fun k => lt_of_lt_of_le (hA i k) (Nat.add_le_add_left (extends_len hext_gc) _)
        have hBk : ∀ k, BW k j < inputs + cur2.1.length := fun k => lt_of_lt_of_le (hB k j) (Nat.add_le_add_left (extends_len hext_gc) _)
        have hd := cDot_spec h0 cur2.1 (fun k => AW i k) (fun k => BW k j) hprev.1 hAk hBk
        refine ⟨hd.1, extends_trans hprev.2.1 hd.2.1, ?_, ?_, ?_⟩
        · have h1 := hprev.2.2.1; have h2 := hd.2.2.1; nlinarith
        · intro r c
          by_cases hrc : r = i ∧ c = j
          · simp only [hrc, and_self, ↓reduceIte]; exact hd.2.2.2.1
          · simp only [hrc, ↓reduceIte]
            exact lt_of_lt_of_le (hprev.2.2.2.1 r c) (Nat.add_le_add_left (extends_len hd.2.1) _)
        · intro x hx hx0 A B hAe hBe r c
          by_cases hrc : r = i ∧ c = j
          · rcases hrc with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
            rw [hd.2.2.2.2 x hx hx0]
            unfold matMul
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [evalW_extends hext_gc hx (hA r k), evalW_extends hext_gc hx (hB k c), hAe r k, hBe k c]
          · simp only [hrc, ↓reduceIte]
            rw [evalW_extends hd.2.1 hx (hprev.2.2.2.1 r c), hprev.2.2.2.2 x hx hx0 A B hAe hBe r c]
            by_cases hri : r = i
            · subst hri
              have hcj : c ≠ j := fun h => hrc ⟨rfl, h⟩
              simp [hcj]
            · simp [hri]
    have h := hl_aux (List.finRange n) (List.nodup_finRange n)
    simpa [foldFin, List.mem_finRange] using h
  have houter : ∀ (l : List (Fin n)), l.Nodup →
      let res := l.foldl (fun cur i =>
        foldFin n (fun j cur2 =>
          let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
          (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) cur) (gs, (fun _ _ : Fin n => (0 : ℕ)))
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length = gs.length + 5 * n * n * l.length ∧
      (∀ r c, res.2 r c < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false) (A B : Mat n),
        (∀ r c, evalW gs x (AW r c) = A r c) →
        (∀ r c, evalW gs x (BW r c) = B r c) →
        ∀ r ∈ l, ∀ c, evalW res.1 x (res.2 r c) = matMul A B r c := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      dsimp only [List.foldl_nil]
      refine ⟨hV, extends_refl gs, by simp, fun _ _ => by omega, fun _ _ _ _ _ _ _ _ hr => by cases hr⟩
    | append_singleton ls i ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur i =>
        foldFin n (fun j cur2 =>
          let (gs', w) := cDot inputs cur2.1 (fun k => AW i k) (fun k => BW k j)
          (gs', fun r c => if r = i ∧ c = j then w else cur2.2 r c)) cur) (gs, (fun _ _ : Fin n => (0 : ℕ)))
      have hr := hrow i cur.1 cur.2 hprev.1 hprev.2.1 hprev.2.2.2.1
      refine ⟨hr.1, extends_trans hprev.2.1 hr.2.1, ?_, hr.2.2.2.1, ?_⟩
      · have h1 := hprev.2.2.1; have h2 := hr.2.2.1; nlinarith
      · intro x hx hx0 A B hAe hBe r hrm c
        rw [hr.2.2.2.2 x hx hx0 A B hAe hBe r c]
        by_cases hri : r = i
        · subst hri; simp
        · simp only [hri, ↓reduceIte]
          have hrls : r ∈ ls := by
            rcases List.mem_append.mp hrm with h1 | h2
            · exact h1
            · exact False.elim (hri (List.mem_singleton.mp h2))
          exact hprev.2.2.2.2 x hx hx0 A B hAe hBe r hrls c
  have h := houter (List.finRange n) (List.nodup_finRange n)
  refine ⟨h.1, h.2.1, by simpa [cMatMul, foldFin] using h.2.2.1,
    by simpa [cMatMul, foldFin] using h.2.2.2.1,
    fun x hx hx0 A B hAe hBe r c => h.2.2.2.2 x hx hx0 A B hAe hBe r (List.mem_finRange r) c⟩

private def cDeltaCols {n t d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (BW : Fin n → Fin n → ℕ) :
    List Gate × (Fin n → Fin t → Fin (lowSet n d).card → ℕ) :=
  foldFin n (fun r cur =>
    let (gs', dW) := cDeltaAll inputs enumerate cur.1 cW (fun i => BW i r)
    (gs', fun r' => if r' = r then dW else cur.2 r')) (gs, fun _ => cW)

private theorem cDeltaCols_spec {n t d : ℕ} {inputs : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (BW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs)
    (hc : ∀ j a, cW j a < inputs + gs.length)
    (hB : ∀ i j, BW i j < inputs + gs.length) :
    let res := cDeltaCols inputs enumerate gs cW BW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length + n * t * (5 * n + 4) * (lowSet n d).card ∧
    (∀ r j a, res.2 r j a < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (c : Fin t → Finset (Fin n) → F) (B : Mat n),
      (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
      (∀ i j, evalW gs x (BW i j) = B i j) →
      ∀ r j a, evalW res.1 x (res.2 r j a) = delta d c (fun i => B i r) j (enumerate a).val := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      let res := l.foldl (fun cur r =>
        let (gs', dW) := cDeltaAll inputs enumerate cur.1 cW (fun i => BW i r)
        (gs', fun r' => if r' = r then dW else cur.2 r')) (gs, (fun _ : Fin n => cW))
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + l.length * t * (5 * n + 4) * (lowSet n d).card ∧
      (∀ r j a, res.2 r j a < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (c : Fin t → Finset (Fin n) → F) (B : Mat n),
        (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
        (∀ i j, evalW gs x (BW i j) = B i j) →
        ∀ r ∈ l, ∀ j a, evalW res.1 x (res.2 r j a) = delta d c (fun i => B i r) j (enumerate a).val := by
    intro l hl
    induction l using List.reverseRecOn with
    | nil =>
      refine ⟨hV, extends_refl gs, by simp, fun _ => hc, fun _ _ _ _ _ _ _ hr => by cases hr⟩
    | append_singleton ls r ih =>
      have hls : ls.Nodup := (List.nodup_append.mp hl).1
      have hprev := ih hls
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      set cur := ls.foldl (fun cur r =>
        let (gs', dW) := cDeltaAll inputs enumerate cur.1 cW (fun i => BW i r)
        (gs', fun r' => if r' = r then dW else cur.2 r')) (gs, (fun _ : Fin n => cW))
      have hc_c : ∀ j a, cW j a < inputs + cur.1.length :=
        fun j a => lt_of_lt_of_le (hc j a) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hB_c : ∀ i, BW i r < inputs + cur.1.length :=
        fun i => lt_of_lt_of_le (hB i r) (Nat.add_le_add_left (extends_len hprev.2.1) _)
      have hd := cDeltaAll_spec enumerate cur.1 cW (fun i => BW i r) hprev.1 hc_c hB_c
      refine ⟨hd.1, extends_trans hprev.2.1 hd.2.1, ?_, ?_, ?_⟩
      · have h1 := hprev.2.2.1; have h2 := hd.2.2.1; nlinarith
      · intro r' j a
        by_cases hr' : r' = r
        · subst hr'; simpa using hd.2.2.2.1 j a
        · simp only [hr', ↓reduceIte]
          exact lt_of_lt_of_le (hprev.2.2.2.1 r' j a) (Nat.add_le_add_left (extends_len hd.2.1) _)
      · intro x hx c B hce hBe r' hr' j a
        by_cases heq : r' = r
        · subst heq
          simp only [↓reduceIte]
          exact hd.2.2.2.2 x hx c (fun i => B i r')
            (fun j' a' => by rw [evalW_extends hprev.2.1 hx (hc j' a'), hce j' a'])
            (fun i => by rw [evalW_extends hprev.2.1 hx (hB i r'), hBe i r']) j a
        · simp only [heq, ↓reduceIte]
          rw [evalW_extends hd.2.1 hx (hprev.2.2.2.1 r' j a)]
          have hrls : r' ∈ ls := by
            rcases List.mem_append.mp hr' with h1 | h2
            · exact h1
            · exact False.elim (heq (List.mem_singleton.mp h2))
          exact hprev.2.2.2.2 x hx c B hce hBe r' hrls j a
  have h := haux (List.finRange n) (List.nodup_finRange n)
  refine ⟨h.1, h.2.1, by simpa [cDeltaCols, foldFin] using h.2.2.1,
    by simpa [cDeltaCols, foldFin] using h.2.2.2.1,
    fun x hx c B hce hBe r j a => h.2.2.2.2 x hx c B hce hBe r (List.mem_finRange r) j a⟩

private def cDescentStep {n t d : ℕ} (inputs : ℕ) (k : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (BW : Fin n → Fin n → ℕ) :
    List Gate × (Fin n → Fin n → ℕ) :=
  let (gs1, D) := cDeltaCols inputs enumerate gs cW BW
  let rowsW : List (Fin n → ℕ) :=
    (List.finRange t).flatMap fun j =>
      ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
        fun r : Fin n => D r j a
  let (gs2, RW) := cRREF inputs gs1 rowsW
  let (gs3, KW) := cKerProj inputs gs2 RW
  cMatMul inputs gs3 BW KW

private theorem flatMap_filter_len_le {n t d : ℕ} (k : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d)) {α : Type}
    (f : Fin t → Fin (lowSet n d).card → α) :
    ((List.finRange t).flatMap fun j =>
      ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
        f j a).length ≤ t * (lowSet n d).card := by
  have haux : ∀ (l : List (Fin t)),
      (l.flatMap fun j =>
        ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
          f j a).length ≤ l.length * (lowSet n d).card := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have hfilt : ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).length ≤
          (lowSet n d).card := by
        calc _ ≤ (List.finRange (lowSet n d).card).length := List.length_filter_le _ _
          _ = (lowSet n d).card := List.length_finRange
      nlinarith
  have h := haux (List.finRange t)
  simpa using h

private theorem cDescentStep_spec {n t d : ℕ} {inputs : ℕ} (h0 : 0 < inputs) (k : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (gs : List Gate) (cW : Fin t → Fin (lowSet n d).card → ℕ) (BW : Fin n → Fin n → ℕ)
    (hV : ValidG inputs gs)
    (hc : ∀ j a, cW j a < inputs + gs.length)
    (hB : ∀ i j, BW i j < inputs + gs.length) :
    let res := cDescentStep inputs k enumerate gs cW BW
    ValidG inputs res.1 ∧ Extends gs res.1 ∧
    res.1.length ≤ gs.length +
      n * t * (5 * n + 4) * (lowSet n d).card +
      (t * (lowSet n d).card) * (n * (3 + 11 * n)) +
      5 * n * n * n + n + 5 * n * n * n ∧
    (∀ i j, res.2 i j < inputs + res.1.length) ∧
    ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false)
      (c : Fin t → Finset (Fin n) → F) (B : Mat n),
      (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
      (∀ i j, evalW gs x (BW i j) = B i j) →
      ∀ i j, evalW res.1 x (res.2 i j) = descentStep d k enumerate c B i j := by
  unfold cDescentStep
  have h1 := cDeltaCols_spec enumerate gs cW BW hV hc hB
  set gs1 := (cDeltaCols inputs enumerate gs cW BW).1
  set D := (cDeltaCols inputs enumerate gs cW BW).2
  set rowsW : List (Fin n → ℕ) :=
    (List.finRange t).flatMap fun j =>
      ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
        fun r : Fin n => D r j a
  have hrows_wf : ∀ wW ∈ rowsW, ∀ r, wW r < inputs + gs1.length := by
    intro wW hw r
    simp only [rowsW, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hw
    obtain ⟨j, a, _, rfl⟩ := hw
    exact h1.2.2.2.1 r j a
  have h2 := cRREF_spec h0 gs1 rowsW h1.1 hrows_wf
  set gs2 := (cRREF inputs gs1 rowsW).1
  set RW := (cRREF inputs gs1 rowsW).2
  have h3 := cKerProj_spec gs2 RW h2.1 h2.2.2.2.1
  set gs3 := (cKerProj inputs gs2 RW).1
  set KW := (cKerProj inputs gs2 RW).2
  have hext03 : Extends gs gs3 := extends_trans (extends_trans h1.2.1 h2.2.1) h3.2.1
  have hB3 : ∀ i j, BW i j < inputs + gs3.length :=
    fun i j => lt_of_lt_of_le (hB i j) (Nat.add_le_add_left (extends_len hext03) _)
  have h4 := cMatMul_spec h0 gs3 BW KW h3.1 hB3 h3.2.2.2.1
  refine ⟨h4.1, extends_trans hext03 h4.2.1, ?_, h4.2.2.2.1, ?_⟩
  · have hlen_rows : rowsW.length ≤ t * (lowSet n d).card :=
      flatMap_filter_len_le k enumerate (fun j a r => D r j a)
    have ha : gs1.length ≤ gs.length + n * t * (5 * n + 4) * (lowSet n d).card := h1.2.2.1
    have hb : gs2.length ≤ gs1.length + rowsW.length * (n * (3 + 11 * n)) + 5 * n * n * n := h2.2.2.1
    have hc' : gs3.length = gs2.length + n := h3.2.2.1
    have hd' : (cMatMul inputs gs3 BW KW).1.length = gs3.length + 5 * n * n * n := h4.2.2.1
    have hmul : rowsW.length * (n * (3 + 11 * n)) ≤ (t * (lowSet n d).card) * (n * (3 + 11 * n)) :=
      Nat.mul_le_mul_right _ hlen_rows
    change (cMatMul inputs gs3 BW KW).1.length ≤ _
    linarith
  · intro x hx hx0 c B hce hBe i j
    set rows : List (Vec n) :=
      (List.finRange t).flatMap fun j =>
        ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
          fun r : Fin n => delta d c (fun i => B i r) j (enumerate a).val
    have hrel : List.Forall₂ (fun wW row => ∀ r, evalW gs1 x (wW r) = row r) rowsW rows := by
      have hflat : ∀ (lt : List (Fin t)),
          List.Forall₂ (fun wW row => ∀ r, evalW gs1 x (wW r) = row r)
            (lt.flatMap fun j =>
              ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
                fun r : Fin n => D r j a)
            (lt.flatMap fun j =>
              ((List.finRange (lowSet n d).card).filter fun a => (enumerate a).val.card = k).map fun a =>
                fun r : Fin n => delta d c (fun i => B i r) j (enumerate a).val) := by
        intro lt
        induction lt with
        | nil => simp
        | cons j js ihj =>
          simp only [List.flatMap_cons]
          exact forall2_append' (by rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; intro a _ r; exact h1.2.2.2.2 x hx c B hce hBe r j a) ihj
      exact hflat (List.finRange t)
    exact h4.2.2.2.2 x hx hx0 B (kerProj (rref rows))
      (fun r' c' => by rw [evalW_extends hext03 hx (hB r' c'), hBe r' c'])
      (h3.2.2.2.2 x hx (rref rows) (h2.2.2.2.2 x hx hx0 rows hrel)) i j

private def cDescentDown {n t d : ℕ} (inputs : ℕ)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (cW : Fin t → Fin (lowSet n d).card → ℕ) :
    ℕ → List Gate → (Fin n → Fin n → ℕ) → List Gate × (Fin n → Fin n → ℕ)
  | 0, gs, BW => (gs, BW)
  | k + 1, gs, BW =>
    let (gs', BW') := cDescentStep inputs (k + 1) enumerate gs cW BW
    cDescentDown inputs enumerate cW k gs' BW'

private theorem cDescentDown_spec {n t d : ℕ} {inputs : ℕ} (h0 : 0 < inputs)
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (cW : Fin t → Fin (lowSet n d).card → ℕ) :
    ∀ (k : ℕ) (gs : List Gate) (BW : Fin n → Fin n → ℕ),
      ValidG inputs gs →
      (∀ j a, cW j a < inputs + gs.length) →
      (∀ i j, BW i j < inputs + gs.length) →
      let res := cDescentDown inputs enumerate cW k gs BW
      ValidG inputs res.1 ∧ Extends gs res.1 ∧
      res.1.length ≤ gs.length + k * (
        n * t * (5 * n + 4) * (lowSet n d).card +
        (t * (lowSet n d).card) * (n * (3 + 11 * n)) +
        5 * n * n * n + n + 5 * n * n * n) ∧
      (∀ i j, res.2 i j < inputs + res.1.length) ∧
      ∀ (x : List Bool) (_hx : x.length = inputs) (_hx0 : x.getD 0 false = false)
        (c : Fin t → Finset (Fin n) → F) (B : Mat n),
        (∀ j a, evalW gs x (cW j a) = c j (enumerate a).val) →
        (∀ i j, evalW gs x (BW i j) = B i j) →
        ∀ i j, evalW res.1 x (res.2 i j) = descentDown d enumerate c k B i j := by
  intro k
  induction k with
  | zero =>
    intro gs BW hV _ hB
    dsimp only [cDescentDown]
    exact ⟨hV, extends_refl gs, by simp, hB, fun x _ _ c B _ hBe i j => hBe i j⟩
  | succ k' ih =>
    intro gs BW hV hc hB
    have h1 := cDescentStep_spec h0 (k' + 1) enumerate gs cW BW hV hc hB
    set gs1 := (cDescentStep inputs (k' + 1) enumerate gs cW BW).1
    set BW1 := (cDescentStep inputs (k' + 1) enumerate gs cW BW).2
    have hc1 : ∀ j a, cW j a < inputs + gs1.length :=
      fun j a => lt_of_lt_of_le (hc j a) (Nat.add_le_add_left (extends_len h1.2.1) _)
    have h2 := ih gs1 BW1 h1.1 hc1 h1.2.2.2.1
    dsimp only [cDescentDown]
    refine ⟨h2.1, extends_trans h1.2.1 h2.2.1, ?_, h2.2.2.2.1, ?_⟩
    · have ha := h1.2.2.1
      have hb := h2.2.2.1
      nlinarith
    · intro x hx hx0 c B hce hBe i j
      exact h2.2.2.2.2 x hx hx0 c (descentStep d (k' + 1) enumerate c B)
        (fun j' a' => by rw [evalW_extends h1.2.1 hx (hc j' a'), hce j' a'])
        (h1.2.2.2.2 x hx hx0 c B hce hBe) i j

private theorem bits_len_and_getD {n t d : ℕ}
    (enumerate : Fin (lowSet n d).card ≃ ↥(lowSet n d))
    (f : Vec n → (Fin t → F)) :
    let bits := [false] ++ (List.ofFn (fun component : Fin t =>
      List.ofFn (fun a : Fin (lowSet n d).card =>
        decide (f (fun i => if i ∈ (enumerate a).val then 1 else 0) component ≠ 0)))).flatten
    bits.length = 1 + t * (lowSet n d).card ∧
    bits.getD 0 false = false ∧
    ∀ (j : Fin t) (a : Fin (lowSet n d).card),
      b2z (bits.getD (1 + j.val * (lowSet n d).card + a.val) false) = f (ind (enumerate a).val) j := by
  dsimp only
  let rowF : Fin t → List Bool := fun component =>
    List.ofFn (fun a : Fin (lowSet n d).card =>
      decide (f (fun i => if i ∈ (enumerate a).val then 1 else 0) component ≠ 0))
  have hrow_len : ∀ j : Fin t, (rowF j).length = (lowSet n d).card := fun j => by simp [rowF]
  have hflat_len : (List.ofFn rowF).flatten.length = t * (lowSet n d).card := by
    rw [List.length_flatten, List.map_ofFn]
    have hconst : List.ofFn (List.length ∘ rowF) = List.replicate t (lowSet n d).card := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2; simp [hrow_len]
    rw [hconst, List.sum_replicate, smul_eq_mul]
  have hflat_get : ∀ (j : Fin t) (a : Fin (lowSet n d).card),
      ((List.ofFn rowF).flatten).getD (j.val * (lowSet n d).card + a.val) false =
        decide (f (ind (enumerate a).val) j ≠ 0) := by
    have haux : ∀ (k : ℕ) (g : Fin k → List Bool), (∀ i, (g i).length = (lowSet n d).card) →
        ∀ (j : Fin k) (a : Fin (lowSet n d).card),
          ((List.ofFn g).flatten).getD (j.val * (lowSet n d).card + a.val) false = (g j).getD a.val false := by
      intro k
      induction k with
      | zero => intro _ _ j; exact Fin.elim0 j
      | succ k' ih =>
        intro g hg j a
        rw [List.ofFn_succ, List.flatten_cons]
        refine Fin.cases ?_ ?_ j
        · simp only [Fin.val_zero, zero_mul, zero_add]
          rw [getD_append_left' _ _ _ (by rw [hg 0]; exact a.isLt)]
        · intro j'
          simp only [Fin.val_succ, List.getD_eq_getElem?_getD]
          have hge : (g 0).length ≤ (j'.val + 1) * (lowSet n d).card + a.val := by rw [hg 0]; nlinarith
          rw [List.getElem?_append_right hge, hg 0]
          have hsub : (j'.val + 1) * (lowSet n d).card + a.val - (lowSet n d).card =
              j'.val * (lowSet n d).card + a.val := by
            rw [add_mul, one_mul]; omega
          rw [hsub]
          have hrec := ih (fun i => g i.succ) (fun i => hg i.succ) j' a
          simpa [List.getD_eq_getElem?_getD] using hrec
    intro j a
    rw [haux t rowF hrow_len j a, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hrow_len]; exact a.isLt)]
    simp [rowF]; rfl
  refine ⟨by change ([false] ++ (List.ofFn rowF).flatten).length = _; simp only [List.length_append, List.length_cons, List.length_nil, hflat_len], by simp, fun j a => ?_⟩
  have hidx : 1 + j.val * (lowSet n d).card + a.val = (j.val * (lowSet n d).card + a.val) + 1 := by omega
  rw [hidx]
  change b2z (([false] ++ (List.ofFn rowF).flatten).getD ((j.val * (lowSet n d).card + a.val) + 1) false) = _
  simp only [List.singleton_append, List.getD_cons_succ, hflat_get j a]
  exact b2z_decide_ne_zero _

private theorem size_bound_arith (n t B : ℕ) (hB : 1 ≤ B) :
    1 + 4 * t * n * B +
      min d n * (n * t * (5 * n + 4) * B + (t * B) * (n * (3 + 11 * n)) +
        5 * n * n * n + n + 5 * n * n * n) +
      n * (n * (3 + 11 * n)) + 5 * n * n * n +
      n * t * (5 * n + 4) * B ≤
      2 ^ 20 * (n + t + 2) ^ 9 * B := by
  have hD : min d n ≤ n := min_le_right d n
  set S := n + t + 2
  have hn : n ≤ S := by omega
  have ht : t ≤ S := by omega
  have hS2 : 2 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  have hpow4 : S ^ 4 ≤ S ^ 9 := Nat.pow_le_pow_right hS1 (by omega)
  have h1 : 1 ≤ S ^ 4 * B := by
    have : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
    nlinarith
  have h2 : 4 * t * n * B ≤ 4 * S ^ 4 * B := by
    have : t * n ≤ S * S := Nat.mul_le_mul ht hn
    have : S * S ≤ S ^ 4 := by
      calc S * S = S ^ 2 := by ring
        _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
    nlinarith
  have hstep_le : n * t * (5 * n + 4) * B + (t * B) * (n * (3 + 11 * n)) +
      5 * n * n * n + n + 5 * n * n * n ≤ 40 * S ^ 3 * B := by
    have ha : n * t * (5 * n + 4) ≤ 9 * S ^ 3 := by
      have : 5 * n + 4 ≤ 9 * S := by omega
      have hnt : n * t ≤ S * S := Nat.mul_le_mul hn ht
      have hmul := Nat.mul_le_mul hnt this
      nlinarith
    have hb : t * (n * (3 + 11 * n)) ≤ 14 * S ^ 3 := by
      have : 3 + 11 * n ≤ 14 * S := by omega
      have hnt : t * n ≤ S * S := Nat.mul_le_mul ht hn
      have hmul := Nat.mul_le_mul hnt this
      nlinarith
    have hc : 5 * n * n * n + n + 5 * n * n * n ≤ 11 * S ^ 3 * B := by
      have hn3 : n * n * n ≤ S ^ 3 := by
        have h1' : n * n ≤ S * S := Nat.mul_le_mul hn hn
        have h2' : n * n * n ≤ S * S * S := Nat.mul_le_mul h1' hn
        nlinarith
      have hn1 : n ≤ S ^ 3 := by
        calc n ≤ S := hn
          _ = S ^ 1 := by ring
          _ ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by omega)
      have hsum : 5 * n * n * n + n + 5 * n * n * n ≤ 11 * S ^ 3 := by linarith
      calc 5 * n * n * n + n + 5 * n * n * n ≤ 11 * S ^ 3 := hsum
        _ = 11 * S ^ 3 * 1 := by ring
        _ ≤ 11 * S ^ 3 * B := Nat.mul_le_mul_left _ hB
    have haB : n * t * (5 * n + 4) * B ≤ 9 * S ^ 3 * B := Nat.mul_le_mul_right B ha
    have hbB : (t * B) * (n * (3 + 11 * n)) ≤ 14 * S ^ 3 * B := by
      have : (t * B) * (n * (3 + 11 * n)) = t * (n * (3 + 11 * n)) * B := by ring
      rw [this]
      exact Nat.mul_le_mul_right B hb
    nlinarith
  have h3 : min d n * (n * t * (5 * n + 4) * B + (t * B) * (n * (3 + 11 * n)) +
      5 * n * n * n + n + 5 * n * n * n) ≤ 40 * S ^ 4 * B := by
    calc _ ≤ n * (40 * S ^ 3 * B) := Nat.mul_le_mul hD hstep_le
      _ ≤ S * (40 * S ^ 3 * B) := Nat.mul_le_mul_right _ hn
      _ = 40 * S ^ 4 * B := by ring
  have h4 : n * (n * (3 + 11 * n)) + 5 * n * n * n ≤ 19 * S ^ 4 * B := by
    have hlin : 3 + 11 * n ≤ 14 * S := by omega
    have hnn : n * n ≤ S * S := Nat.mul_le_mul hn hn
    have h1' : n * (n * (3 + 11 * n)) ≤ 14 * S ^ 3 := by
      have := Nat.mul_le_mul hnn hlin
      nlinarith
    have h2' : n * n * n ≤ S ^ 3 := by
      have := Nat.mul_le_mul hnn hn
      nlinarith
    have hS34 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
    have hsum : n * (n * (3 + 11 * n)) + 5 * n * n * n ≤ 19 * S ^ 4 := by nlinarith
    calc _ ≤ 19 * S ^ 4 := hsum
      _ = 19 * S ^ 4 * 1 := by ring
      _ ≤ 19 * S ^ 4 * B := Nat.mul_le_mul_left _ hB
  have h5 : n * t * (5 * n + 4) * B ≤ 9 * S ^ 4 * B := by
    have ha : 5 * n + 4 ≤ 9 * S := by omega
    have hnt : n * t ≤ S * S := Nat.mul_le_mul hn ht
    have h3' : n * t * (5 * n + 4) ≤ 9 * S ^ 3 := by
      have := Nat.mul_le_mul hnt ha
      nlinarith
    have hS34 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by omega)
    have h4' : n * t * (5 * n + 4) ≤ 9 * S ^ 4 := by nlinarith
    exact Nat.mul_le_mul_right B h4'
  have htot : 1 + 4 * t * n * B +
      min d n * (n * t * (5 * n + 4) * B + (t * B) * (n * (3 + 11 * n)) +
        5 * n * n * n + n + 5 * n * n * n) +
      n * (n * (3 + 11 * n)) + 5 * n * n * n +
      n * t * (5 * n + 4) * B ≤ 73 * S ^ 4 * B := by linarith
  have hbig : 73 * S ^ 4 * B ≤ 2 ^ 20 * S ^ 9 * B := by
    have h73 : 73 * S ^ 4 ≤ 2 ^ 20 * S ^ 9 := by
      calc 73 * S ^ 4 ≤ 2 ^ 20 * S ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 20 * S ^ 9 := Nat.mul_le_mul_left _ hpow4
    exact Nat.mul_le_mul_right B h73
  exact le_trans htot hbig

theorem solve_629 :
    ∀ (n t d : ℕ),
      let F := ZMod 2
      let X := Fin n → F
      let Y := Fin t → F
      let low := Finset.univ.filter (fun S : Finset (Fin n) => S.card ≤ d)
      ∀ enumerate : Fin low.card ≃ ↥low,
        let inputs := 1+t*low.card
        ∃ (C : PEqualNP.CircuitLowerBounds.Circuit)
          (proj : Fin n → Fin n → Fin (inputs+C.size))
          (offset : Fin t → Fin n → Fin (inputs+C.size)),
          PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
          C.size ≤ 2^20 * (n+t+2)^9 * low.card ∧
          ∀ f : X → Y,
            (∀ j : Fin t, ∃ c : Finset (Fin n) → F, ∀ x : X,
              f x j = ∑ S ∈ low, c S * ∏ i ∈ S, x i) →
            let bits := [false] ++ (List.ofFn (fun component : Fin t =>
              List.ofFn (fun a : Fin low.card =>
                decide (f (fun i => if i ∈ (enumerate a).val then 1 else 0) component ≠ 0)))).flatten
            let bit := fun w : Fin (inputs+C.size) => if (C.wires bits).getD w.val false then (1:F) else 0
            let P := fun (v : X) (row : Fin n) => ∑ i : Fin n, bit (proj row i) * v i
            let L := fun (direction : X) (coord : Fin t) => ∑ i : Fin n, bit (offset coord i) * direction i
            (∀ z : X, P (P z) = P z) ∧ ∀ (v : X) (a : Y),
              (∀ x : X, f (x+v) = f x + a) ↔ P v = v ∧ L v = a := by
  intro n t d F_ X Y low enumerate inputs
  have hlow_eq : low = lowSet n d := rfl
  have h0 : 0 < inputs := by simp [inputs]
  have hV0 : ValidG inputs [] := ⟨fun _ h => (by cases h), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

  have hnot0 := mkNot_spec hV0 (a := 0) (by simpa using h0)
  set gs0 := (mkNot inputs [] 0).1
  set w1 := (mkNot inputs [] 0).2

  let inW : Fin t → Fin (lowSet n d).card → ℕ := fun j a => 1 + j.val * (lowSet n d).card + a.val
  have hinW : ∀ j a, inW j a < inputs + gs0.length := by
    intro j a
    have hj : j.val + 1 ≤ t := j.isLt
    have hmul : j.val * (lowSet n d).card + (lowSet n d).card ≤ t * (lowSet n d).card := by
      calc j.val * (lowSet n d).card + (lowSet n d).card = (j.val + 1) * (lowSet n d).card := by ring
        _ ≤ t * (lowSet n d).card := Nat.mul_le_mul_right _ hj
    have ha : a.val < (lowSet n d).card := a.isLt
    change 1 + j.val * (lowSet n d).card + a.val < 1 + t * (lowSet n d).card + gs0.length
    omega
  have hmob := cMobiusAll_spec enumerate gs0 inW hnot0.1 hinW
  set gs1 := (cMobiusAll inputs enumerate gs0 inW).1
  set cW := (cMobiusAll inputs enumerate gs0 inW).2

  let idW : Fin n → Fin n → ℕ := fun i j => if i = j then w1 else 0
  have hidW : ∀ i j, idW i j < inputs + gs1.length := by
    intro i j
    dsimp only [idW]
    split_ifs
    · exact lt_of_lt_of_le hnot0.2.2.2.1 (Nat.add_le_add_left (extends_len hmob.2.1) _)
    · omega
  have hdesc := cDescentDown_spec h0 enumerate cW (min d n) gs1 idW hmob.1 hmob.2.2.2.1 hidW
  set gs2 := (cDescentDown inputs enumerate cW (min d n) gs1 idW).1
  set B0W := (cDescentDown inputs enumerate cW (min d n) gs1 idW).2

  let rowsBT : List (Fin n → ℕ) := List.ofFn (fun i j => B0W j i)
  have hrowsBT : ∀ wW ∈ rowsBT, ∀ j, wW j < inputs + gs2.length := by
    intro wW hw j
    simp only [rowsBT, List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    exact hdesc.2.2.2.1 j i
  have hQ := cRREF_spec h0 gs2 rowsBT hdesc.1 hrowsBT
  set gs3 := (cRREF inputs gs2 rowsBT).1
  set QW := (cRREF inputs gs2 rowsBT).2
  let PW : Fin n → Fin n → ℕ := fun i j => QW j i
  have hPW : ∀ i j, PW i j < inputs + gs3.length := fun i j => hQ.2.2.2.1 j i

  have hext13 : Extends gs1 gs3 := extends_trans hdesc.2.1 hQ.2.1
  have hcW3 : ∀ j a, cW j a < inputs + gs3.length :=
    fun j a => lt_of_lt_of_le (hmob.2.2.2.1 j a) (Nat.add_le_add_left (extends_len hext13) _)
  have hDL := cDeltaCols_spec enumerate gs3 cW PW hQ.1 hcW3 hPW
  set gs4 := (cDeltaCols inputs enumerate gs3 cW PW).1
  set DW := (cDeltaCols inputs enumerate gs3 cW PW).2
  let emptyIdx : Fin (lowSet n d).card := enumerate.symm ⟨∅, empty_mem_lowSet n d⟩
  let C : Circuit := ⟨gs4, 0⟩
  have hPW4 : ∀ i j, PW i j < inputs + C.size :=
    fun i j => lt_of_lt_of_le (hPW i j) (Nat.add_le_add_left (extends_len hDL.2.1) _)
  let proj : Fin n → Fin n → Fin (inputs + C.size) := fun r c => ⟨PW r c, hPW4 r c⟩
  let offset : Fin t → Fin n → Fin (inputs + C.size) := fun j i => ⟨DW i j emptyIdx, hDL.2.2.2.1 i j emptyIdx⟩
  refine ⟨C, proj, offset, ?_, ?_, ?_, ?_⟩
  ·
    exact hDL.1.1
  ·
    exact hDL.1.2
  ·
    change gs4.length ≤ 2 ^ 20 * (n + t + 2) ^ 9 * (lowSet n d).card
    have hlen0 : gs0.length = 1 := by simpa using hnot0.2.2.1
    have hlen1 := hmob.2.2.1
    have hlen2 := hdesc.2.2.1
    have hlen3 := hQ.2.2.1
    have hlen4 := hDL.2.2.1
    have hrows_len : rowsBT.length = n := by simp [rowsBT]
    rw [hrows_len] at hlen3
    have hB1 : 1 ≤ (lowSet n d).card := lowSet_card_pos n d
    have harith := size_bound_arith (d := d) n t (lowSet n d).card hB1
    linarith
  ·
    intro f hf_poly
    dsimp only
    set bits := [false] ++ (List.ofFn (fun component : Fin t =>
      List.ofFn (fun a : Fin low.card =>
        decide (f (fun i => if i ∈ (enumerate a).val then 1 else 0) component ≠ 0)))).flatten
    have hbits := bits_len_and_getD enumerate f
    have hbits_len : bits.length = inputs := hbits.1
    have hbits_0 : bits.getD 0 false = false := hbits.2.1
    have hbits_in : ∀ j a, evalW gs0 bits (inW j a) = f (ind (enumerate a).val) j := by
      intro j a
      have hin0 : inW j a < inputs + ([] : List Gate).length := by
        have hj : j.val + 1 ≤ t := j.isLt
        have hmul : j.val * (lowSet n d).card + (lowSet n d).card ≤ t * (lowSet n d).card := by
          calc j.val * (lowSet n d).card + (lowSet n d).card = (j.val + 1) * (lowSet n d).card := by ring
            _ ≤ t * (lowSet n d).card := Nat.mul_le_mul_right _ hj
        have ha : a.val < (lowSet n d).card := a.isLt
        change 1 + j.val * (lowSet n d).card + a.val < 1 + t * (lowSet n d).card + ([] : List Gate).length
        simp only [List.length_nil, Nat.add_zero]
        omega
      rw [evalW_extends hnot0.2.1 hbits_len hin0]
      unfold evalW wiresG
      simp only [List.foldl_nil]
      exact hbits.2.2 j a
    have hw1_eval : evalW gs0 bits w1 = 1 := by
      rw [hnot0.2.2.2.2 bits hbits_len]
      unfold evalW wiresG
      simp only [List.foldl_nil, hbits_0]
      decide
    set c : Fin t → Finset (Fin n) → F := fun j => mobius (fun T => f (ind T) j)
    have hcW_eval : ∀ j a, evalW gs1 bits (cW j a) = c j (enumerate a).val :=
      hmob.2.2.2.2 bits hbits_len (fun j T => f (ind T) j) hbits_in
    have hidW_eval : ∀ i j, evalW gs1 bits (idW i j) = matId n i j := by
      intro i j
      dsimp only [idW, matId]
      split_ifs
      · rw [evalW_extends hmob.2.1 hbits_len hnot0.2.2.2.1, hw1_eval]
      · have hzero : evalW gs1 bits 0 = 0 := by
          unfold evalW
          obtain ⟨ex, hex⟩ := wiresG_prefix gs1 bits
          rw [hex, getD_append_left' bits ex false (by omega), hbits_0]
          rfl
        exact hzero
    set B0 : Mat n := descentDown d enumerate c (min d n) (matId n)
    have hB0_eval : ∀ i j, evalW gs2 bits (B0W i j) = B0 i j :=
      hdesc.2.2.2.2 bits hbits_len hbits_0 c (matId n) hcW_eval hidW_eval
    have hrelBT : List.Forall₂ (fun wW r => ∀ j, evalW gs2 bits (wW j) = r j)
        rowsBT (List.ofFn (matTrans B0)) := by
      dsimp only [rowsBT]
      have hof1 : List.ofFn (fun i j => B0W j i) = (List.finRange n).map (fun i j => B0W j i) :=
        List.ext_getElem (by simp) (by intro i h1 h2; simp)
      have hof2 : List.ofFn (matTrans B0) = (List.finRange n).map (matTrans B0) :=
        List.ext_getElem (by simp) (by intro i h1 h2; simp)
      rw [hof1, hof2, List.forall₂_map_left_iff,
        List.forall₂_map_right_iff, List.forall₂_same]
      intro i _ j
      exact hB0_eval j i
    set Q : Mat n := rref (List.ofFn (matTrans B0))
    have hQ_eval : ∀ i j, evalW gs3 bits (QW i j) = Q i j :=
      hQ.2.2.2.2 bits hbits_len hbits_0 (List.ofFn (matTrans B0)) hrelBT
    set P_mat : Mat n := matTrans Q
    have hP_eval3 : ∀ i j, evalW gs3 bits (PW i j) = P_mat i j := fun i j => hQ_eval j i
    have hDL_eval : ∀ r j a, evalW gs4 bits (DW r j a) = delta d c (fun row => P_mat row r) j (enumerate a).val :=
      hDL.2.2.2.2 bits hbits_len c P_mat
        (fun j a => by rw [evalW_extends hext13 hbits_len (hmob.2.2.2.1 j a)]; exact hcW_eval j a)
        hP_eval3
    have hbit_P : ∀ row i : Fin n,
        (if (C.wires bits).getD (proj row i).val false then (1 : F) else 0) = P_mat row i := by
      intro row i
      change evalW gs4 bits (PW row i) = P_mat row i
      rw [evalW_extends hDL.2.1 hbits_len (hPW row i), hP_eval3 row i]
    have hbit_L : ∀ (coord : Fin t) (i : Fin n),
        (if (C.wires bits).getD (offset coord i).val false then (1 : F) else 0) =
          delta d c (fun row => P_mat row i) coord ∅ := by
      intro coord i
      change evalW gs4 bits (DW i coord emptyIdx) = delta d c (fun row => P_mat row i) coord ∅
      rw [hDL_eval i coord emptyIdx]
      have hemp : (enumerate emptyIdx).val = ∅ := by simp [emptyIdx]
      rw [hemp]
    simp only [hbit_P, hbit_L]
    exact pure_algo_spec enumerate f hf_poly

end Extractor

-- Circuit scheduling, cyclic probe gates, elimination and basis selection adapted from L_meta_25705.
abbrev F := ZMod 2
abbrev W (k : ℕ) := Fin k → F

def ix {k : ℕ} (hk : 0 < k) (n : ℕ) : Fin k := ⟨n % k, Nat.mod_lt _ hk⟩
def shift {k : ℕ} (hk : 0 < k) (j : Fin k) (s : ℕ) := ix hk (j.val+k-s%k)
def start (b : Bool) : ℕ := if b then 3 else 1
def delay (b : Bool) : ℕ := if b then 2 else 1
def feed (b : Bool) (i : ℕ) := if b then 3*(i+1)+1 else 2*i

def run {k r : ℕ} (hk : 0 < k) (b : Bool) (name : W k) (c : Fin r → W k) (w : W k) (l : List (Fin r)) :=
  l.foldl (fun z i =>
    let mix := fun j : Fin k => z j + z (ix hk (j.val+delay b)) + z (shift hk j (delay b))
    fun j : Fin k => mix j + (1+mix (ix hk (j.val+1)))*mix (ix hk (j.val+2)) + w (shift hk j (feed b i.val)) + c i j)
    ((fun j => w (shift hk j (start b))) + name)
def linGen {k m : ℕ} (gen : Fin m → (Fin k → ZMod 2)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  toFun a := ∑ h : Fin m, a h • gen h
  map_add' a b := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

abbrev Sig (N : ℕ) := (Fin N → Bool) → Bool

def Scheduled (N : ℕ) (k : ℕ) (S : Set (Sig N)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack N ⟨gs, 0⟩ ∧ FanInTwo ⟨gs, 0⟩ ∧
    ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x

theorem wireLength (C : Circuit) (w : List Bool) :
    (C.wires w).length = w.length + C.gates.length := by
  rcases C with ⟨gs, out⟩
  change (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    w).length = w.length + gs.length
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem startSched (N : ℕ) :
    Scheduled N 0 (Set.range (fun i : Fin N => fun x : Fin N → Bool => x i)) := by
  refine ⟨[], rfl, by simp [ReadsBack], by simp [FanInTwo], ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := Set.mem_range.mp ha
  refine ⟨i.val, by simp, fun x => ?_⟩
  change (List.ofFn x).getD i.val false = x i
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem realizeDeps {N k : ℕ} {S : Set (Sig N)} {gs : List Gate}
    (hw : ∀ a ∈ S, ∃ i : ℕ, i < N + k ∧
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false = a x)
    (deps : List (Sig N)) (hdeps : ∀ a ∈ deps, a ∈ S) :
    ∃ is : List ℕ, is.length = deps.length ∧ (∀ i ∈ is, i < N + k) ∧
      ∀ x : Fin N → Bool,
        is.map (fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false) =
          deps.map (fun a => a x) := by
  induction deps with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons a deps ih =>
    obtain ⟨i, hi, hval⟩ := hw a (hdeps a List.mem_cons_self)
    obtain ⟨is, hlen, hbound, hvals⟩ := ih (fun b hb => hdeps b (List.mem_cons_of_mem a hb))
    refine ⟨i :: is, by simp [hlen], ?_, fun x => ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact hbound j hj
    · simp only [List.map_cons, hval x, hvals x]

theorem pushSched {N k : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ S)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Scheduled N (k + 1) (insert out S) := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  obtain ⟨is, his, hbound, hvalues⟩ := realizeDeps hw deps hdeps
  let g : Gate := ⟨op, is⟩
  have hlength (x : Fin N → Bool) :
      ((Circuit.mk gs 0).wires (List.ofFn x)).length = N + k := by
    rw [wireLength]; simpa using congrArg (N + ·) hgs
  have hsnoc (x : Fin N → Bool) :
      (Circuit.mk (gs ++ [g]) 0).wires (List.ofFn x) =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x] := by
    simp only [Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (Circuit.mk gs 0).wires (List.ofFn x) ++
      [op.eval (is.map fun i => ((Circuit.mk gs 0).wires (List.ofFn x)).getD i false)] =
        (Circuit.mk gs 0).wires (List.ofFn x) ++ [out x]
    rw [hvalues x, hval x]
  refine ⟨gs ++ [g], by simp [hgs], ?_, ?_, ?_⟩
  · intro j hj i hi
    change j < (gs ++ [g]).length at hj
    change i ∈ ((gs ++ [g]).getD j ⟨GateOp.or, []⟩).inputs at hi
    by_cases hj' : j < gs.length
    · rw [List.getD_append _ _ _ _ hj'] at hi
      exact hr j hj' i hi
    · have heq : j = gs.length := by simp at hj; omega
      subst j
      rw [List.getD_append_right _ _ _ _ le_rfl] at hi
      have hi' : i ∈ is := by simpa [g] using hi
      simpa [hgs] using hbound i hi'
  · intro g' hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hf g' hg'
    · rw [List.mem_singleton.mp hg']
      exact ⟨hop, by change is.length ≤ 2; simpa only [his] using hlen⟩
  · intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · refine ⟨N + k, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append_right _ _ _ _ (by simp [hlength x])]
      simp [hlength x]
    · obtain ⟨i, hi, hval'⟩ := hw a ha
      refine ⟨i, by omega, fun x => ?_⟩
      rw [hsnoc x, List.getD_append _ _ _ _ (by simpa [hlength x] using hi), hval' x]

theorem finishFinBits {N k L : ℕ} {S : Set (Sig N)}
    (h : Scheduled N k S) (bits : Fin L → Sig N) (hbits : ∀ p, bits p ∈ S) :
    ∃ (C : Circuit) (out : Fin L → Fin (N + C.size)),
      FanInTwo C ∧ ReadsBack N C ∧ C.size = k ∧
      ∀ (p : Fin L) (x : Fin N → Bool),
        (C.wires (List.ofFn x)).getD (out p).val false = bits p x := by
  obtain ⟨gs, hgs, hr, hf, hw⟩ := h
  have hcho : ∀ p : Fin L, ∃ i : Fin (N + gs.length),
      ∀ x : Fin N → Bool, ((Circuit.mk gs 0).wires (List.ofFn x)).getD i.val false = bits p x := by
    intro p
    obtain ⟨i, hi, hv⟩ := hw (bits p) (hbits p)
    exact ⟨⟨i, by omega⟩, hv⟩
  choose out hout using hcho
  refine ⟨⟨gs, 0⟩, out, hf, hr, hgs, ?_⟩
  intro p x
  exact hout p x

structure Build {N : ℕ} (A B : Set (Sig N)) (b : ℕ) : Prop where
  run : ∀ {k : ℕ} {S : Set (Sig N)}, Scheduled N k S → A ⊆ S →
    ∃ c ≤ b, Scheduled N (k + c) (S ∪ B)

theorem idleB {N : ℕ} {A B : Set (Sig N)} (h : B ⊆ A) : Build A B 0 :=
  ⟨fun hs ha => ⟨0, le_rfl, by simpa [Set.union_eq_left.mpr (h.trans ha)] using hs⟩⟩

theorem relaxB {N : ℕ} {A A' B B' : Set (Sig N)} {b b' : ℕ}
    (H : Build A B b) (hA : A ⊆ A') (hB : B' ⊆ A' ∪ B) (hb : b ≤ b') : Build A' B' b' :=
  ⟨fun hs ha => by
    obtain ⟨c, hc, hsc⟩ := H.run hs (hA.trans ha)
    obtain ⟨gs, hgs, hr, hf, hw⟩ := hsc
    refine ⟨c, hc.trans hb, gs, hgs, hr, hf, fun a hmem => ?_⟩
    rcases hmem with h1 | h2
    · exact hw a (Or.inl h1)
    · rcases hB h2 with h2a | h2b
      · exact hw a (Or.inl (ha h2a))
      · exact hw a (Or.inr h2b)⟩

theorem seqB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A (B ∪ C) (b + c) :=
  ⟨fun hs ha => by
    obtain ⟨c1, hc1, hs1⟩ := H1.run hs ha
    obtain ⟨c2, hc2, hs2⟩ := H2.run hs1
      (Set.union_subset (ha.trans Set.subset_union_left) Set.subset_union_right)
    refine ⟨c1 + c2, Nat.add_le_add hc1 hc2, ?_⟩
    simpa [Nat.add_assoc, Set.union_assoc] using hs2⟩

theorem seq2B {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build (A ∪ B) C c) : Build A C (b + c) :=
  relaxB (seqB H1 H2) le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem extB {N : ℕ} {A B : Set (Sig N)} {b : ℕ} (H : Build A B b) : Build A (A ∪ B) b :=
  relaxB H le_rfl le_rfl le_rfl

theorem transB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build B C c) : Build A C (b + c) :=
  relaxB (seqB H1 (relaxB H2 Set.subset_union_right Set.subset_union_right le_rfl))
    le_rfl (fun _ h => Or.inr (Or.inr h)) le_rfl

theorem gateB {N : ℕ} {A : Set (Sig N)} (op : GateOp) (deps : List (Sig N)) (out : Sig N)
    (hop : op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hlen : deps.length ≤ 2) (hdeps : ∀ a ∈ deps, a ∈ A)
    (hval : ∀ x, out x = op.eval (deps.map fun a => a x)) :
    Build A {out} 1 :=
  ⟨fun hs ha => ⟨1, le_rfl, by
    simpa [Set.union_singleton] using
      pushSched hs op deps out hop hlen (fun a hm => ha (hdeps a hm)) hval⟩⟩

theorem constB {N : ℕ} {A : Set (Sig N)} (b : Bool) : Build A {fun _ => b} 1 := by
  cases b with
  | false => exact gateB .or [] (fun _ => false) (by simp) (by simp) (by simp) (fun _ => rfl)
  | true => exact gateB .and [] (fun _ => true) (by simp) (by simp) (by simp) (fun _ => rfl)

theorem notB {N : ℕ} {A : Set (Sig N)} {f : Sig N} (hf : f ∈ A) :
    Build A {fun x => !(f x)} 1 :=
  gateB .not [f] (fun x => !(f x)) (by simp) (by simp) (by simpa using hf) (fun _ => rfl)

theorem andB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x && g x} 1 :=
  gateB .and [f, g] (fun x => f x && g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem orB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => f x || g x} 1 :=
  gateB .or [f, g] (fun x => f x || g x) (by simp) (by simp)
    (by intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl <;> assumption)
    (fun _ => by simp [GateOp.eval])

theorem xor_eq_or_and_not_and (a b : Bool) :
    xor a b = ((a || b) && !(a && b)) := by
  cases a <;> cases b <;> rfl

theorem xorB {N : ℕ} {A : Set (Sig N)} {f g : Sig N} (hf : f ∈ A) (hg : g ∈ A) :
    Build A {fun x => xor (f x) (g x)} 4 := by
  let s1 : Sig N := fun x => f x || g x
  let s2 : Sig N := fun x => f x && g x
  let s3 : Sig N := fun x => !(s2 x)
  let s4 : Sig N := fun x => s1 x && s3 x
  have h1 : Build A {s1} 1 := orB hf hg
  have h2 : Build (A ∪ {s1}) {s2} 1 := andB (Or.inl hf) (Or.inl hg)
  have h3 : Build (A ∪ ({s1} ∪ {s2})) {s3} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({s1} ∪ {s2}) ∪ {s3})) {s4} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have heq : s4 = fun x => xor (f x) (g x) := by
    funext x
    simp only [s4, s3, s2, s1]
    exact (xor_eq_or_and_not_and (f x) (g x)).symm
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem iteB {N : ℕ} {A : Set (Sig N)} {c a b : Sig N}
    (hc : c ∈ A) (ha : a ∈ A) (hb : b ∈ A) :
    Build A {fun x => if c x then a x else b x} 4 := by
  let nc : Sig N := fun x => !(c x)
  let t1 : Sig N := fun x => c x && a x
  let t2 : Sig N := fun x => nc x && b x
  let out : Sig N := fun x => t1 x || t2 x
  have h1 : Build A {nc} 1 := notB hc
  have h2 : Build (A ∪ {nc}) {t1} 1 := andB (Or.inl hc) (Or.inl ha)
  have h3 : Build (A ∪ ({nc} ∪ {t1})) {t2} 1 :=
    andB (Or.inr (Or.inl rfl)) (Or.inl hb)
  have h4 : Build (A ∪ (({nc} ∪ {t1}) ∪ {t2})) {out} 1 :=
    orB (Or.inr (Or.inl (Or.inr rfl))) (Or.inr (Or.inr rfl))
  have heq : out = fun x => if c x then a x else b x := by
    funext x
    simp only [out, t1, t2, nc]
    cases c x <;> cases a x <;> cases b x <;> rfl
  refine relaxB (seqB (seqB (seqB h1 h2) h3) h4) le_rfl ?_ (by omega)
  intro h hm
  rw [Set.mem_singleton_iff.mp hm, ← heq]
  exact Or.inr (Or.inr rfl)

theorem listB {N : ℕ} {α : Type*} {A : Set (Sig N)} (F : α → Set (Sig N)) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, Build A (F a) c) :
    Build A (⋃ a ∈ xs, F a) (xs.length * c) := by
  induction xs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    exact idleB (by simp)
  | cons a xs ih =>
    have h1 := h a List.mem_cons_self
    have h2 : Build (A ∪ F a) (⋃ b ∈ xs, F b) (xs.length * c) :=
      relaxB (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
        Set.subset_union_left Set.subset_union_right le_rfl
    have hseq := seqB h1 h2
    refine relaxB hseq le_rfl ?_ (by simp [Nat.succ_mul, Nat.add_comm])
    intro f hf
    simp only [Set.mem_iUnion, List.mem_cons] at hf
    rcases hf with ⟨b, rfl | hb, hfb⟩
    · exact Or.inr (Or.inl hfb)
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, hfb⟩⟩))

theorem finB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Set (Sig N)) (c : ℕ)
    (h : ∀ i : Fin n, Build A (F i) c) :
    Build A (⋃ i : Fin n, F i) (n * c) := by
  have hl := listB F c (List.finRange n) (fun i _ => h i)
  refine relaxB hl le_rfl ?_ (by simp)
  intro f hf
  rcases Set.mem_iUnion.mp hf with ⟨i, hfi⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨List.mem_finRange i, hfi⟩⟩)

theorem finSigB {N n : ℕ} {A : Set (Sig N)} (F : Fin n → Sig N) (c : ℕ)
    (h : ∀ i : Fin n, Build A {F i} c) :
    Build A (Set.range F) (n * c) := by
  refine relaxB (finB (fun i => {F i}) c h) le_rfl ?_ le_rfl
  intro f hf
  rcases Set.mem_range.mp hf with ⟨i, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, rfl⟩)

theorem fin2SigB {N n1 n2 : ℕ} {A : Set (Sig N)} (F : Fin n1 → Fin n2 → Sig N) (c : ℕ)
    (h : ∀ i j, Build A {F i j} c) :
    Build A {f | ∃ i j, F i j = f} (n1 * (n2 * c)) := by
  have h1 : Build A (⋃ i : Fin n1, Set.range (F i)) (n1 * (n2 * c)) :=
    finB (fun i => Set.range (F i)) (n2 * c) (fun i => finSigB (F i) c (fun j => h i j))
  refine relaxB h1 le_rfl ?_ le_rfl
  rintro f ⟨i, j, rfl⟩
  exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩)

theorem unionB {N : ℕ} {A B C : Set (Sig N)} {b c : ℕ}
    (H1 : Build A B b) (H2 : Build A C c) : Build A (B ∪ C) (b + c) :=
  seqB H1 (relaxB H2 Set.subset_union_left Set.subset_union_right le_rfl)

theorem andListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (htrue : (fun _ => true) ∈ A) :
    Build A {fun x => xs.all (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using htrue)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.all (fun g => g x)})
        {fun x => (f :: xs).all (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).all (fun g => g x)) =
          (fun x => f x && xs.all (fun g => g x)) := by
        funext x; simp [List.all_cons]
      rw [heq]
      exact andB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

theorem orListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xs.any (fun f => f x)} xs.length := by
  induction xs with
  | nil =>
    exact idleB (by simpa using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xs.any (fun g => g x)})
        {fun x => (f :: xs).any (fun g => g x)} 1 := by
      have heq : (fun x => (f :: xs).any (fun g => g x)) =
          (fun x => f x || xs.any (fun g => g x)) := by
        funext x; simp [List.any_cons]
      rw [heq]
      exact orB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp)

def xorList (bs : List Bool) : Bool :=
  bs.foldr xor false

theorem xorListB {N : ℕ} {A : Set (Sig N)} (xs : List (Sig N))
    (hxs : ∀ f ∈ xs, f ∈ A) (hfalse : (fun _ => false) ∈ A) :
    Build A {fun x => xorList (xs.map fun f => f x)} (4 * xs.length) := by
  induction xs with
  | nil =>
    exact idleB (by simpa [xorList] using hfalse)
  | cons f xs ih =>
    have h1 := ih (fun g hg => hxs g (List.mem_cons_of_mem f hg))
    have h2 : Build (A ∪ {fun x => xorList (xs.map fun g => g x)})
        {fun x => xorList ((f :: xs).map fun g => g x)} 4 := by
      have heq : (fun x => xorList ((f :: xs).map fun g => g x)) =
          (fun x => xor (f x) (xorList (xs.map fun g => g x))) := by
        funext x; rfl
      rw [heq]
      exact xorB (Or.inl (hxs f List.mem_cons_self)) (Or.inr rfl)
    exact relaxB (seqB h1 h2) le_rfl (by intro a ha; exact Or.inr (Or.inr ha)) (by simp; omega)

theorem iterB {N : ℕ} {α : Type*} (Sigs : ((Fin N → Bool) → α) → Set (Sig N))
    (step : ℕ → α → α) (c : ℕ) (Base : Set (Sig N))
    (hstep : ∀ t (st : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st) (Sigs (fun x => step t (st x))) c) :
    ∀ T (st0 : (Fin N → Bool) → α),
      Build (Base ∪ Sigs st0)
        (Sigs (fun x => (List.range T).foldl (fun s t => step t s) (st0 x)))
        (T * c) := by
  intro T
  induction T with
  | zero =>
    intro st0
    simpa using idleB (A := Base ∪ Sigs st0) (B := Sigs st0) Set.subset_union_right
  | succ T ih =>
    intro st0
    let stT : (Fin N → Bool) → α :=
      fun x => (List.range T).foldl (fun s t => step t s) (st0 x)
    have h1 : Build (Base ∪ Sigs st0) (Sigs stT) (T * c) := ih st0
    have h2 : Build ((Base ∪ Sigs st0) ∪ Sigs stT) (Sigs (fun x => step T (stT x))) c :=
      relaxB (hstep T stT)
        (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)
        Set.subset_union_right le_rfl
    have heq : (fun x => (List.range (T + 1)).foldl (fun s t => step t s) (st0 x)) =
        (fun x => step T (stT x)) := by
      funext x
      simp [List.range_succ, List.foldl_append, stT]
    rw [heq]
    exact relaxB (seq2B h1 h2) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])

def faSum (a b c : Bool) : Bool := xor (xor a b) c

def faCarry (a b c : Bool) : Bool := (a && b) || (xor a b && c)

theorem fullAdderB {N : ℕ} {A : Set (Sig N)} {fa fb fc : Sig N}
    (ha : fa ∈ A) (hb : fb ∈ A) (hc : fc ∈ A) :
    Build A ({fun x => faSum (fa x) (fb x) (fc x), fun x => faCarry (fa x) (fb x) (fc x)}) 9 := by
  let abOr : Sig N := fun x => fa x || fb x
  let abAnd : Sig N := fun x => fa x && fb x
  let abNand : Sig N := fun x => !(abAnd x)
  let t1 : Sig N := fun x => abOr x && abNand x
  let tcOr : Sig N := fun x => t1 x || fc x
  let tcAnd : Sig N := fun x => t1 x && fc x
  let tcNand : Sig N := fun x => !(tcAnd x)
  let sOut : Sig N := fun x => tcOr x && tcNand x
  let cOut : Sig N := fun x => abAnd x || tcAnd x
  have h1 : Build A {abOr} 1 := orB ha hb
  have h2 : Build (A ∪ {abOr}) {abAnd} 1 := andB (Or.inl ha) (Or.inl hb)
  have h3 : Build (A ∪ ({abOr} ∪ {abAnd})) {abNand} 1 := notB (Or.inr (Or.inr rfl))
  have h4 : Build (A ∪ (({abOr} ∪ {abAnd}) ∪ {abNand})) {t1} 1 :=
    andB (Or.inr (Or.inl (Or.inl rfl))) (Or.inr (Or.inr rfl))
  have h5 : Build (A ∪ ((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1})) {tcOr} 1 :=
    orB (Or.inr (Or.inr rfl)) (Or.inl hc)
  have h6 : Build (A ∪ (((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr})) {tcAnd} 1 :=
    andB (Or.inr (Or.inl (Or.inr rfl))) (Or.inl hc)
  have h7 : Build (A ∪ ((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd})) {tcNand} 1 :=
    notB (Or.inr (Or.inr rfl))
  have h8 : Build (A ∪ (((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand})) {sOut} 1 :=
    andB (Or.inr (Or.inl (Or.inl (Or.inr rfl)))) (Or.inr (Or.inr rfl))
  have h9 : Build (A ∪ ((((((({abOr} ∪ {abAnd}) ∪ {abNand}) ∪ {t1}) ∪ {tcOr}) ∪ {tcAnd}) ∪ {tcNand}) ∪ {sOut})) {cOut} 1 :=
    orB (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))))
        (Or.inr (Or.inl (Or.inl (Or.inr rfl))))
  have hall := seqB (seqB (seqB (seqB (seqB (seqB (seqB (seqB h1 h2) h3) h4) h5) h6) h7) h8) h9
  have hsEq : sOut = fun x => faSum (fa x) (fb x) (fc x) := by
    funext x
    simp only [sOut, tcOr, tcNand, tcAnd, t1, abOr, abNand, abAnd, faSum]
    rw [xor_eq_or_and_not_and (fa x) (fb x), xor_eq_or_and_not_and _ (fc x)]
  have hcEq : cOut = fun x => faCarry (fa x) (fb x) (fc x) := by
    funext x
    simp only [cOut, tcAnd, t1, abOr, abNand, abAnd, faCarry]
    rw [xor_eq_or_and_not_and (fa x) (fb x)]
  refine relaxB hall le_rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl
  · rw [← hsEq]
    exact Or.inr (Or.inl (Or.inr rfl))
  · rw [← hcEq]
    exact Or.inr (Or.inr rfl)

def rippleCarry (a b : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => faCarry (a.testBit j) (b.testBit j) (rippleCarry a b j)

theorem testBit_eq_decide_div_mod (x j : ℕ) :
    x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  have hlt : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hcases : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [h]

theorem mod_two_pow_succ_eq (a j : ℕ) :
    a % 2 ^ (j + 1) = a % 2 ^ j + (if a.testBit j then 2 ^ j else 0) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hdiv1 := Nat.div_add_mod a (2 ^ j)
  have hdiv2 := Nat.div_add_mod (a / 2 ^ j) 2
  have ha_eq : a = (a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2)) + 2 ^ (j + 1) * (a / 2 ^ j / 2) := by
    rw [Nat.pow_succ]
    have h1 : 2 ^ j * (a / 2 ^ j) = 2 ^ j * (2 * (a / 2 ^ j / 2) + (a / 2 ^ j) % 2) := by
      rw [hdiv2]
    rw [Nat.mul_add] at h1
    have h2 : 2 ^ j * (2 * (a / 2 ^ j / 2)) = 2 ^ j * 2 * (a / 2 ^ j / 2) := by ring
    omega
  have hlt_rem : a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) < 2 ^ (j + 1) := by
    have h1 : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    have h2 : (a / 2 ^ j) % 2 ≤ 1 := by have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
    have h3 : 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j := by
      calc 2 ^ j * ((a / 2 ^ j) % 2) ≤ 2 ^ j * 1 := Nat.mul_le_mul_left _ h2
        _ = 2 ^ j := Nat.mul_one _
    rw [Nat.pow_succ]; omega
  have h1 : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := by
    conv_lhs => rw [ha_eq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rem]
  rw [h1, testBit_eq_decide_div_mod a j]
  have hcases : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  rcases hcases with h | h <;> simp [h]

theorem rippleCarry_spec (a b : ℕ) :
    ∀ j : ℕ,
      rippleCarry a b j = decide (2 ^ j ≤ a % 2 ^ j + b % 2 ^ j) ∧
      (a + b).testBit j = faSum (a.testBit j) (b.testBit j) (rippleCarry a b j) := by
  intro j
  have hcarry : ∀ k : ℕ, rippleCarry a b k = decide (2 ^ k ≤ a % 2 ^ k + b % 2 ^ k) := by
    intro k
    induction k with
    | zero => simp [rippleCarry, Nat.mod_one]
    | succ k ih =>
      unfold rippleCarry
      rw [ih, mod_two_pow_succ_eq a k, mod_two_pow_succ_eq b k]
      have ha_lt : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_lt : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases h1 : a.testBit k <;> cases h2 : b.testBit k <;>
        by_cases h3 : 2 ^ k ≤ a % 2 ^ k + b % 2 ^ k <;>
        simp [faCarry, h3, hp] <;> omega
  refine ⟨hcarry j, ?_⟩
  rw [hcarry j]
  have hdiv : (a + b) / 2 ^ j =
      a / 2 ^ j + b / 2 ^ j + (a % 2 ^ j + b % 2 ^ j) / 2 ^ j := by
    have ha := Nat.div_add_mod a (2 ^ j)
    have hb := Nat.div_add_mod b (2 ^ j)
    have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
    have hsum : a + b = (a % 2 ^ j + b % 2 ^ j) + (a / 2 ^ j + b / 2 ^ j) * 2 ^ j := by
      have : 2 ^ j * (a / 2 ^ j) = (a / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      have : 2 ^ j * (b / 2 ^ j) = (b / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
      rw [Nat.add_mul]; omega
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
    omega
  have hcdiv : (a % 2 ^ j + b % 2 ^ j) / 2 ^ j = if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0 := by
    have ha_lt : a % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    have hb_lt : b % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)
    by_cases hle : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j
    · simp only [hle, ↓reduceIte]
      have hsub : a % 2 ^ j + b % 2 ^ j = (a % 2 ^ j + b % 2 ^ j - 2 ^ j) + 1 * 2 ^ j := by omega
      rw [hsub, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      exact Nat.div_eq_of_lt (by omega)
  rw [testBit_eq_decide_div_mod (a + b) j, testBit_eq_decide_div_mod a j,
    testBit_eq_decide_div_mod b j, hdiv, hcdiv]
  have ha2 : (a / 2 ^ j) % 2 = 0 ∨ (a / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (a / 2 ^ j) (by omega : 0 < 2); omega
  have hb2 : (b / 2 ^ j) % 2 = 0 ∨ (b / 2 ^ j) % 2 = 1 := by
    have := Nat.mod_lt (b / 2 ^ j) (by omega : 0 < 2); omega
  have hmod : (a / 2 ^ j + b / 2 ^ j + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 =
      ((a / 2 ^ j) % 2 + (b / 2 ^ j) % 2 + if 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j then 1 else 0) % 2 := by
    omega
  rw [hmod]
  by_cases hc : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j <;>
  rcases ha2 with ha | ha <;>
  rcases hb2 with hb | hb <;>
  simp [faSum, hc, ha, hb]

def bitsOf {N : ℕ} (L : ℕ) (F : (Fin N → Bool) → ℕ) : Fin L → Sig N :=
  fun j x => (F x).testBit j.val

theorem rippleB {N : ℕ} {A : Set (Sig N)} (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A) :
    ∀ L : ℕ,
      (∀ j : Fin L, (fun x => (F x).testBit j.val) ∈ A) →
      (∀ j : Fin L, (fun x => (G x).testBit j.val) ∈ A) →
      Build A
        ((Set.range (bitsOf L (fun x => F x + G x))) ∪ {fun x => rippleCarry (F x) (G x) L})
        (9 * L) := by
  intro L
  induction L with
  | zero =>
    intro _ _
    simp only [Nat.mul_zero]
    apply idleB
    intro f hf
    rcases hf with ⟨j, _⟩ | rfl
    · exact Fin.elim0 j
    · exact hfalse
  | succ L ih =>
    intro hF hG
    have hprev := ih (fun j => hF j.castSucc) (fun j => hG j.castSucc)
    have hstep : Build
        (A ∪ (Set.range (bitsOf L (fun x => F x + G x)) ∪ {fun x => rippleCarry (F x) (G x) L}))
        ({fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L),
          fun x => faCarry ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L)}) 9 :=
      fullAdderB (Or.inl (hF (Fin.last L))) (Or.inl (hG (Fin.last L))) (Or.inr (Or.inr rfl))
    have hseq := seqB hprev hstep
    refine relaxB hseq le_rfl ?_ (by omega)
    intro f hf
    rcases hf with ⟨j, rfl⟩ | rfl
    · by_cases hj : j.val < L
      · have hjeq : bitsOf (L + 1) (fun x => F x + G x) j =
            bitsOf L (fun x => F x + G x) ⟨j.val, hj⟩ := rfl
        rw [hjeq]
        exact Or.inr (Or.inl (Or.inl ⟨⟨j.val, hj⟩, rfl⟩))
      · have hjeq : j.val = L := by omega
        have hfeq : bitsOf (L + 1) (fun x => F x + G x) j =
            fun x => faSum ((F x).testBit L) ((G x).testBit L) (rippleCarry (F x) (G x) L) := by
          funext x
          unfold bitsOf
          rw [hjeq]
          exact (rippleCarry_spec (F x) (G x) L).2
        rw [hfeq]
        exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem sumTwoB {N : ℕ} {A : Set (Sig N)} (L : ℕ) (F G : (Fin N → Bool) → ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (hF : ∀ j : Fin L, bitsOf L F j ∈ A)
    (hG : ∀ j : Fin L, bitsOf L G j ∈ A) :
    Build A (Set.range (bitsOf L (fun x => F x + G x))) (9 * L) :=
  relaxB (rippleB F G hfalse L hF hG) le_rfl
    (fun _ hf => Or.inr (Or.inl hf)) le_rfl

def sumListVal {N : ℕ} : List ((Fin N → Bool) → ℕ) → (Fin N → Bool) → ℕ
  | [] => fun _ => 0
  | f :: fs => fun x => f x + sumListVal fs x

theorem sumListB {N : ℕ} {A : Set (Sig N)} (L : ℕ)
    (hfalse : (fun _ => false) ∈ A)
    (Fs : List ((Fin N → Bool) → ℕ))
    (hFs : ∀ F ∈ Fs, ∀ j : Fin L, bitsOf L F j ∈ A) :
    Build A (Set.range (bitsOf L (sumListVal Fs))) (Fs.length * (9 * L)) := by
  induction Fs with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    apply idleB
    rintro _ ⟨j, rfl⟩
    have : bitsOf L (sumListVal ([] : List ((Fin N → Bool) → ℕ))) j = fun _ => false := by
      funext x; simp [bitsOf, sumListVal]
    rw [this]; exact hfalse
  | cons F Fs ih =>
    have h1 := ih (fun G hG => hFs G (List.mem_cons_of_mem F hG))
    have h2 : Build (A ∪ Set.range (bitsOf L (sumListVal Fs)))
        (Set.range (bitsOf L (fun x => F x + sumListVal Fs x))) (9 * L) :=
      sumTwoB L F (sumListVal Fs) (Or.inl hfalse)
        (fun j => Or.inl (hFs F List.mem_cons_self j))
        (fun j => Or.inr ⟨j, rfl⟩)
    refine relaxB (seq2B h1 h2) le_rfl Set.subset_union_right ?_
    simp only [List.length_cons]
    ring_nf
    omega

def firstTrue {n : ℕ} (cond : Fin n → Bool) (i : Fin n) : Bool :=
  cond i && !(List.finRange n |>.filter (fun j => decide (j.val < i.val)) |>.any cond)

theorem firstTrue_spec {n : ℕ} (cond : Fin n → Bool) (i : Fin n) :
    firstTrue cond i = true ↔ cond i = true ∧ ∀ j : Fin n, j.val < i.val → cond j = false := by
  unfold firstTrue
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by
      have := h2 j hj
      cases h : cond j <;> simp_all⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j hj => by simp [h2 j hj]⟩

theorem firstTrue_unique {n : ℕ} (cond : Fin n → Bool) {i j : Fin n}
    (hi : firstTrue cond i = true) (hj : firstTrue cond j = true) : i = j := by
  have hi' := (firstTrue_spec cond i).mp hi
  have hj' := (firstTrue_spec cond j).mp hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := hj'.2 i hlt
    rw [hi'.1] at this
    exact Bool.noConfusion this
  · have := hi'.2 j hgt
    rw [hj'.1] at this
    exact Bool.noConfusion this

theorem exists_firstTrue_iff {n : ℕ} (cond : Fin n → Bool) :
    (∃ i : Fin n, firstTrue cond i = true) ↔ (∃ i : Fin n, cond i = true) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, ((firstTrue_spec cond i).mp hi).1⟩
  · rintro ⟨i0, hi0⟩
    classical
    have hex : ∃ k : ℕ, ∃ h : k < n, cond ⟨k, h⟩ = true := ⟨i0.val, i0.isLt, hi0⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨hk, hcond⟩
    refine ⟨⟨k, hk⟩, (firstTrue_spec cond ⟨k, hk⟩).mpr ⟨hcond, ?_⟩⟩
    intro j hj
    by_contra hne
    have hjtrue : cond j = true := by cases h : cond j <;> simp_all
    exact Nat.find_min hex hj ⟨j.isLt, hjtrue⟩

theorem firstTrueB {N n : ℕ} {A : Set (Sig N)} (cond : Fin n → Sig N)
    (hfalse : (fun _ => false) ∈ A)
    (hcond : ∀ i : Fin n, cond i ∈ A) :
    Build A (Set.range (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i)) (n * (n + 2)) := by
  refine finSigB (fun i : Fin n => fun x => firstTrue (fun j => cond j x) i) (n + 2) ?_
  intro i
  let xs : List (Sig N) := (List.finRange n |>.filter (fun j => decide (j.val < i.val))).map cond
  have hxs : ∀ f ∈ xs, f ∈ A := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨j, _, rfl⟩
    exact hcond j
  have h1 : Build A {fun x => xs.any (fun f => f x)} xs.length := orListB xs hxs hfalse
  have h2 : Build (A ∪ {fun x => xs.any (fun f => f x)})
      {fun x => !(xs.any (fun f => f x))} 1 := notB (Or.inr rfl)
  have h3 : Build ((A ∪ {fun x => xs.any (fun f => f x)}) ∪ {fun x => !(xs.any (fun f => f x))})
      {fun x => cond i x && !(xs.any (fun f => f x))} 1 :=
    andB (Or.inl (Or.inl (hcond i))) (Or.inr rfl)
  have hlen : xs.length ≤ n := by
    calc
      xs.length = (List.finRange n |>.filter (fun j => decide (j.val < i.val))).length :=
        List.length_map _
      _ ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have heq : (fun x => cond i x && !(xs.any (fun f => f x))) =
      (fun x => firstTrue (fun j => cond j x) i) := by
    funext x
    simp [firstTrue, xs, List.any_map]
  rw [← heq]
  exact relaxB (transB (transB (extB h1) (extB h2)) h3) le_rfl Set.subset_union_right (by omega)

def z2b (x : ZMod 2) : Bool := decide (x ≠ 0)

def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

theorem z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide +kernel

theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_zero : z2b 0 = false := by decide +kernel

theorem z2b_one : z2b 1 = true := by decide +kernel

theorem z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem z2b_mul (x y : ZMod 2) : z2b (x * y) = (z2b x && z2b y) := by
  rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> rfl

theorem z2b_sum {α : Type*} (l : List α) (f : α → ZMod 2) :
    z2b (l.map f).sum = xorList (l.map (fun a => z2b (f a))) := by
  induction l with
  | nil => simp [xorList, z2b_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, z2b_add, ih, xorList, List.foldr_cons]

theorem z2b_fin_sum {n : ℕ} (f : Fin n → ZMod 2) :
    z2b (∑ i : Fin n, f i) = xorList ((List.finRange n).map (fun i => z2b (f i))) := by
  rw [Fin.sum_univ_def, z2b_sum]

structure GaussState (R C P : ℕ) where
  used : Fin R → Bool
  M : Fin R → Fin C → ZMod 2
  Pay : Fin R → Fin P → ZMod 2

def gaussStep {R C P : ℕ} (col : ℕ) (st : GaussState R C P) : GaussState R C P :=
  if hcol : col < C then
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let isPiv : Fin R → Bool := firstTrue cond
    let pivM : Fin C → ZMod 2 := fun c =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
    let pivP : Fin P → ZMod 2 := fun p =>
      b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
    { used := fun r => st.used r || isPiv r
      M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
      Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p }
  else st

def gaussElim {R C P : ℕ} (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    GaussState R C P :=
  (List.range C).foldl (fun st col => gaussStep col st) ⟨fun _ => false, M0, Pay0⟩

theorem gaussStep_spec {R C P : ℕ} (col : ℕ) (hcol : col < C) (st : GaussState R C P) :
    let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
    let st' := gaussStep col st
    (∀ r, st'.used r = true ↔ st.used r = true ∨ firstTrue cond r = true) ∧
    ((∀ r, cond r = false) → st' = st) ∧
    (∀ p0, firstTrue cond p0 = true →
      st'.M p0 = st.M p0 ∧ st'.Pay p0 = st.Pay p0 ∧
      ∀ r, r ≠ p0 →
        st'.M r = st.M r + (st.M r c0) • st.M p0 ∧
        st'.Pay r = st.Pay r + (st.M r c0) • st.Pay p0) := by
  intro c0 cond st'
  have hst' : st' =
      let isPiv : Fin R → Bool := firstTrue cond
      let pivM : Fin C → ZMod 2 := fun c =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.M r c)))
      let pivP : Fin P → ZMod 2 := fun p =>
        b2z ((List.finRange R).any (fun r => isPiv r && z2b (st.Pay r p)))
      { used := fun r => st.used r || isPiv r
        M := fun r c => if !(isPiv r) && z2b (st.M r c0) then st.M r c + pivM c else st.M r c
        Pay := fun r p => if !(isPiv r) && z2b (st.M r c0) then st.Pay r p + pivP p else st.Pay r p } := by
    simp only [st', gaussStep, hcol, ↓reduceDIte, c0, cond]
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [hst']
    simp
  · intro hnone
    have hnoPiv : ∀ r, firstTrue cond r = false := by
      intro r
      cases h : firstTrue cond r
      · rfl
      · have := ((firstTrue_spec cond r).mp h).1
        rw [hnone r] at this
        exact Bool.noConfusion this
    rw [hst']
    cases st with
    | mk u M Pay =>
      have hany0 : ((List.finRange R).any (fun _ => false)) = false := by simp
      dsimp only
      congr 1
      · funext r; simp [hnoPiv r]
      · funext r c
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
      · funext r p
        simp only [hnoPiv, Bool.false_and, hany0, b2z, Bool.false_eq_true, ↓reduceIte, add_zero, ite_self]
  · intro p0 hp0
    have huniq : ∀ r, firstTrue cond r = true ↔ r = p0 := fun r =>
      ⟨fun h => firstTrue_unique cond h hp0, fun h => h ▸ hp0⟩
    have hpivM : ∀ c, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
        st.M p0 c := by
      intro c
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.M r c))) =
          z2b (st.M p0 c) := by
        cases h : z2b (st.M p0 c)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    have hpivP : ∀ p, b2z ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
        st.Pay p0 p := by
      intro p
      have hany : ((List.finRange R).any (fun r => firstTrue cond r && z2b (st.Pay r p))) =
          z2b (st.Pay p0 p) := by
        cases h : z2b (st.Pay p0 p)
        · rw [List.any_eq_false]
          intro r _
          by_cases hr : r = p0
          · subst hr; simp [h]
          · have hf : firstTrue cond r = false := by
              cases h' : firstTrue cond r
              · rfl
              · exact absurd ((huniq r).mp h') hr
            simp [hf]
        · rw [List.any_eq_true]
          exact ⟨p0, List.mem_finRange p0, by simp [hp0, h]⟩
      rw [hany, b2z_z2b]
    rw [hst']
    refine ⟨?_, ?_, ?_⟩
    · funext c; simp [hp0]
    · funext p; simp [hp0]
    · intro r hr
      have hrf : firstTrue cond r = false := by
        cases h' : firstTrue cond r
        · rfl
        · exact absurd ((huniq r).mp h') hr
      refine ⟨?_, ?_⟩
      · funext c
        simp only [hrf, Bool.not_false, Bool.true_and, hpivM, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]
      · funext p
        simp only [hrf, Bool.not_false, Bool.true_and, hpivP, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases z2_cases (st.M r c0) with h0 | h1
        · simp [h0, z2b_zero]
        · simp [h1, z2b_one]

theorem gaussElim_invariants {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
    (∀ r, st.used r = true → ∃ c : Fin C, st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
    (∀ r, st.used r = false → ∀ c : Fin C, st.M r c = 0) ∧
    (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
      (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
      ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
    (∀ (PropRow : (Fin C → ZMod 2) → Prop),
      PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
      (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
  have hloop : ∀ t ≤ C,
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      Submodule.span (ZMod 2) (Set.range st.M) = Submodule.span (ZMod 2) (Set.range M0) ∧
      (∀ r, st.used r = true → ∃ c : Fin C, c.val < t ∧ st.M r c = 1 ∧ ∀ j, j ≠ r → st.M j c = 0) ∧
      (∀ r, st.used r = false → ∀ c : Fin C, c.val < t → st.M r c = 0) ∧
      (∀ (α : Type) [AddCommGroup α] [Module (ZMod 2) α] (f : (Fin C → ZMod 2) → (Fin P → ZMod 2) → α),
        (∀ m1 m2 p1 p2, f (m1 + m2) (p1 + p2) = f m1 p1 + f m2 p2) →
        ((∀ r, f (st.M r) (st.Pay r) = 0) ↔ (∀ r, f (M0 r) (Pay0 r) = 0))) ∧
      (∀ (PropRow : (Fin C → ZMod 2) → Prop),
        PropRow 0 → (∀ u v, PropRow u → PropRow v → PropRow (u + v)) →
        (∀ r, PropRow (M0 r)) → (∀ r, PropRow (st.M r))) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro r h; exact Bool.noConfusion h
      · intro r _ c hc; omega
      · intro _ _ _ _ _; exact Iff.rfl
      · intro _ _ _ h; exact h
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨hspan, hpiv, hzero, hlin, hprop⟩
      let st := (List.range t).foldl (fun s col => gaussStep col s) ⟨fun _ => false, M0, Pay0⟩
      have hst_next : (List.range (t + 1)).foldl (fun s col => gaussStep col s)
          ⟨fun _ => false, M0, Pay0⟩ = gaussStep t st := by
        simp [List.range_succ, List.foldl_append, st]
      rw [hst_next]
      have hcol : t < C := by omega
      let c0 : Fin C := ⟨t, hcol⟩
      let cond : Fin R → Bool := fun r => !(st.used r) && z2b (st.M r c0)
      rcases gaussStep_spec t hcol st with ⟨hused, hnone, hsome⟩
      by_cases hex : ∃ r : Fin R, cond r = true
      · rcases (exists_firstTrue_iff cond).mpr hex with ⟨p0, hp0⟩
        rcases hsome p0 hp0 with ⟨hMp0, hPp0, hother⟩
        have hp0_cond := ((firstTrue_spec cond p0).mp hp0).1
        have hp0_unused : st.used p0 = false := by
          simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hp0_cond
          exact hp0_cond.1
        have hp0_one : st.M p0 c0 = 1 := by
          simp only [cond, Bool.and_eq_true] at hp0_cond
          have := hp0_cond.2
          rcases z2_cases (st.M p0 c0) with h | h
          · simp [h, z2b_zero] at this
          · exact h
        have hstep_span : Submodule.span (ZMod 2) (Set.range (gaussStep t st).M) =
            Submodule.span (ZMod 2) (Set.range st.M) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · rw [(hother r hr).1]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
          · rw [Submodule.span_le]
            rintro _ ⟨r, rfl⟩
            by_cases hr : r = p0
            · subst hr; rw [← hMp0]; exact Submodule.subset_span ⟨r, rfl⟩
            · have heq : st.M r = (gaussStep t st).M r + (st.M r c0) • (gaussStep t st).M p0 := by
                rw [(hother r hr).1, hMp0, add_assoc]
                have h2 : (st.M r c0) • st.M p0 + (st.M r c0) • st.M p0 = 0 := by
                  funext c; simp [z2_add_self]
                rw [h2, add_zero]
              rw [heq]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, rfl⟩)
                (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p0, rfl⟩))
        refine ⟨hstep_span.trans hspan, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases (hused r).mp hr with hr_old | hr_new
          · rcases hpiv r hr_old with ⟨c, hct, hrc1, hoth⟩
            have hp0_ne : p0 ≠ r := fun h => by rw [h, hr_old] at hp0_unused; exact Bool.noConfusion hp0_unused
            have hp0c0 : st.M p0 c = 0 := hoth p0 hp0_ne
            refine ⟨c, by omega, ?_, ?_⟩
            · have hrp0 : r ≠ p0 := Ne.symm hp0_ne
              have := congrFun (hother r hrp0).1 c
              rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hrc1]
            · intro j hj
              by_cases hjp0 : j = p0
              · subst hjp0; rw [hMp0]; exact hp0c0
              · have := congrFun (hother j hjp0).1 c
                rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0c0, mul_zero, add_zero, hoth j hj]
          · have hrp0 : r = p0 := firstTrue_unique cond hr_new hp0
            subst hrp0
            refine ⟨c0, by simp [c0], by rw [hMp0]; exact hp0_one, ?_⟩
            intro j hj
            have := congrFun (hother j hj).1 c0
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp0_one, mul_one] at this
            rw [this, z2_add_self]
        · intro r hr c hc
          have hr_old : st.used r = false := by
            cases hu : st.used r
            · rfl
            · have := (hused r).mpr (Or.inl hu)
              rw [hr] at this; exact Bool.noConfusion this
          have hr_ne : r ≠ p0 := by
            intro h; subst h
            have := (hused r).mpr (Or.inr hp0)
            rw [hr] at this; exact Bool.noConfusion this
          have hm := congrFun (hother r hr_ne).1 c
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
          by_cases hct : c.val < t
          · rw [hm, hzero r hr_old c hct, hzero p0 hp0_unused c hct, mul_zero, add_zero]
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            rw [hm, hp0_one, mul_one, z2_add_self]
        · intro α _ _ f hf
          rw [← hlin α f hf]
          have hscale : ∀ (s : ZMod 2) m1 m2 p1 p2,
              f (m1 + s • m2) (p1 + s • p2) = f m1 p1 + s • f m2 p2 := by
            intro s m1 m2 p1 p2
            rcases z2_cases s with rfl | rfl
            · simp
            · simpa using hf m1 m2 p1 p2
          constructor
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [← hMp0, ← hPp0]; exact hall r
            · have h1 := hall r
              have h2 := hall p0
              rw [(hother r hr).1, (hother r hr).2, hscale, ← hMp0, ← hPp0, h2, smul_zero, add_zero] at h1
              exact h1
          · intro hall r
            by_cases hr : r = p0
            · subst hr; rw [hMp0, hPp0]; exact hall r
            · rw [(hother r hr).1, (hother r hr).2, hscale, hall r, hall p0, smul_zero, add_zero]
        · intro PropRow hP0 hPadd hPM0 r
          have hPrev := hprop PropRow hP0 hPadd hPM0
          by_cases hr : r = p0
          · subst hr; rw [hMp0]; exact hPrev r
          · rw [(hother r hr).1]
            rcases z2_cases (st.M r c0) with h0 | h1
            · rw [h0, zero_smul, add_zero]; exact hPrev r
            · rw [h1, one_smul]; exact hPadd _ _ (hPrev r) (hPrev p0)
      · push Not at hex
        have hallf : ∀ r, cond r = false := fun r => by
          cases h : cond r
          · rfl
          · exact absurd h (hex r)
        rw [hnone hallf]
        refine ⟨hspan, ?_, ?_, hlin, hprop⟩
        · intro r hr
          rcases hpiv r hr with ⟨c, hct, h1, h2⟩
          exact ⟨c, by omega, h1, h2⟩
        · intro r hr c hc
          by_cases hct : c.val < t
          · exact hzero r hr c hct
          · have hce : c = c0 := Fin.ext (by dsimp [c0]; omega)
            subst hce
            have hcf := hallf r
            simp only [cond, hr, Bool.not_false, Bool.true_and] at hcf
            rcases z2_cases (st.M r c0) with h | h
            · exact h
            · simp [h, z2b_one] at hcf
  rcases hloop C le_rfl with ⟨hspan, hpiv, hzero, hlin, hprop⟩
  refine ⟨hspan, ?_, ?_, hlin, hprop⟩
  · intro r hr
    rcases hpiv r hr with ⟨c, _, h1, h2⟩
    exact ⟨c, h1, h2⟩
  · intro r hr c
    exact hzero r hr c c.isLt

theorem gaussElim_rank_eq {R C P : ℕ}
    (M0 : Fin R → Fin C → ZMod 2) (Pay0 : Fin R → Fin P → ZMod 2) :
    let st := gaussElim M0 Pay0
    (Finset.univ.filter (fun r : Fin R => st.used r = true)).card =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M0)) := by
  classical
  intro st
  rcases gaussElim_invariants M0 Pay0 with ⟨hspan, hpiv, hzero, _, _⟩
  let U : Finset (Fin R) := Finset.univ.filter (fun r : Fin R => st.used r = true)
  let S : Submodule (ZMod 2) (Fin C → ZMod 2) := Submodule.span (ZMod 2) (Set.range M0)
  have hmemS : ∀ r : U, st.M r.val ∈ S := by
    intro r
    change st.M r.val ∈ Submodule.span (ZMod 2) (Set.range M0)
    rw [← hspan]
    exact Submodule.subset_span ⟨r.val, rfl⟩
  let v : U → S := fun r => ⟨st.M r.val, hmemS r⟩
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have hval := congrArg Subtype.val ha
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, v] at hval
    rcases hpiv r.val (Finset.mem_filter.mp r.2).2 with ⟨c, h1, hoth⟩
    have hc := congrFun hval c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
    rw [Finset.sum_eq_single r] at hc
    · change a r * (gaussElim M0 Pay0).M r.val c = 0 at hc
      rw [h1, mul_one] at hc
      exact hc
    · intro j _ hj
      have hne : j.val ≠ r.val := fun h => hj (Subtype.ext h)
      change a j * (gaussElim M0 Pay0).M j.val c = 0
      rw [hoth j.val hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ Submodule.span (ZMod 2) (Set.range st.M) := by rwa [hspan]
    have hmap : Submodule.span (ZMod 2) (Set.range st.M) ≤
        Submodule.map S.subtype (Submodule.span (ZMod 2) (Set.range v)) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      by_cases hu : st.used r = true
      · have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        exact ⟨v ⟨r, hrU⟩, Submodule.subset_span ⟨⟨r, hrU⟩, rfl⟩, rfl⟩
      · have huf : st.used r = false := by cases h : st.used r <;> simp_all
        have hr0 : st.M r = 0 := funext (hzero r huf)
        rw [hr0]
        exact Submodule.zero_mem _
    rcases hmap hy' with ⟨w, hw, hwy⟩
    have : w = ⟨y, hy⟩ := Subtype.ext hwy
    rwa [← this]
  let b : Module.Basis U (ZMod 2) S := Module.Basis.mk hli htop
  have hcard : Fintype.card U = Module.finrank (ZMod 2) S := (Module.finrank_eq_card_basis b).symm
  rw [← Fintype.card_coe]
  exact hcard

def gaussSigs {N R C P : ℕ} (st : (Fin N → Bool) → GaussState R C P) : Set (Sig N) :=
  Set.range (fun r : Fin R => fun x => (st x).used r) ∪
  {f | ∃ r c, (fun x => z2b ((st x).M r c)) = f} ∪
  {f | ∃ r p, (fun x => z2b ((st x).Pay r p)) = f}

theorem gaussStepB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (col : ℕ) (st : (Fin N → Bool) → GaussState R C P) :
    Build (Base ∪ gaussSigs st) (gaussSigs (fun x => gaussStep col (st x)))
      (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10)) := by
  by_cases hcol : col < C
  · let c0 : Fin C := ⟨col, hcol⟩
    let cond : Fin R → Sig N := fun r x => !((st x).used r) && z2b ((st x).M r c0)
    let isPiv : Fin R → Sig N := fun r x => firstTrue (fun j => cond j x) r
    let pivM : Fin C → Sig N := fun c x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).M r c))
    let pivP : Fin P → Sig N := fun p x =>
      (List.finRange R).any (fun r => isPiv r x && z2b ((st x).Pay r p))
    have hcondB : Build (Base ∪ gaussSigs st) (Set.range cond) (R * 2) := by
      refine finSigB cond 2 (fun r => ?_)
      have h1 : Build (Base ∪ gaussSigs st) {fun x => !((st x).used r)} 1 :=
        notB (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))
      have h2 : Build ((Base ∪ gaussSigs st) ∪ {fun x => !((st x).used r)}) {cond r} 1 :=
        andB (Or.inr rfl) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))
      exact seq2B h1 h2
    have hftB : Build ((Base ∪ gaussSigs st) ∪ Set.range cond) (Set.range isPiv) (R * (R + 2)) :=
      firstTrueB cond (Or.inl (Or.inl hfalse)) (fun r => Or.inr ⟨r, rfl⟩)
    let A1 := (Base ∪ gaussSigs st) ∪ (Set.range cond ∪ Set.range isPiv)
    have h1 : Build (Base ∪ gaussSigs st) (Set.range cond ∪ Set.range isPiv) (R * 2 + R * (R + 2)) :=
      seqB hcondB hftB
    have hpivMB : Build A1 (Set.range pivM) (C * (2 * R)) := by
      refine finSigB pivM (2 * R) (fun c => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).M r c)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))
      have hor : Build (A1 ∪ Set.range term) {pivM c} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivM c := by
          funext x; simp [pivM, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have hpivPB : Build A1 (Set.range pivP) (P * (2 * R)) := by
      refine finSigB pivP (2 * R) (fun p => ?_)
      let term : Fin R → Sig N := fun r x => isPiv r x && z2b ((st x).Pay r p)
      have ht : Build A1 (Set.range term) (R * 1) :=
        finSigB term 1 (fun r =>
          andB (Or.inr (Or.inr ⟨r, rfl⟩)) (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))
      have hor : Build (A1 ∪ Set.range term) {pivP p} R := by
        have h := orListB (A := A1 ∪ Set.range term) ((List.finRange R).map term)
          (fun f hf => by rcases List.mem_map.mp hf with ⟨r, _, rfl⟩; exact Or.inr ⟨r, rfl⟩)
          (Or.inl (Or.inl (Or.inl hfalse)))
        have heq : (fun x => ((List.finRange R).map term).any (fun f => f x)) = pivP p := by
          funext x; simp [pivP, term, List.any_map]; rfl
        rw [heq, List.length_map, List.length_finRange] at h
        exact h
      exact relaxB (seq2B ht hor) le_rfl Set.subset_union_right (by omega)
    have h2 : Build A1 (Set.range pivM ∪ Set.range pivP) (C * (2 * R) + P * (2 * R)) :=
      unionB hpivMB hpivPB
    let A2 := A1 ∪ (Set.range pivM ∪ Set.range pivP)
    have h3 : Build A2 (gaussSigs (fun x => gaussStep col (st x))) (R * (1 + (C + P) * 10)) := by
      have husedB : Build A2 (Set.range (fun r : Fin R => fun x => (gaussStep col (st x)).used r)) (R * 1) :=
        finSigB _ 1 (fun r => by
          have heq : (fun x => (gaussStep col (st x)).used r) = fun x => (st x).used r || isPiv r x := by
            funext x; simp [gaussStep, hcol, isPiv, cond, c0]
          rw [heq]
          exact orB (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl ⟨r, rfl⟩)))))
            (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩))))
      have hMB : Build A2 {f | ∃ r c, (fun x => z2b ((gaussStep col (st x)).M r c)) = f} (R * (C * 10)) :=
        fin2SigB _ 10 (fun r c => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).M r c)) (pivM c x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).M r c)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩)))))))
              (Or.inl (Or.inl (Or.inr (Or.inl ⟨c, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c, rfl⟩))))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).M r c) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivM]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      have hPB : Build A2 {f | ∃ r p, (fun x => z2b ((gaussStep col (st x)).Pay r p)) = f} (R * (P * 10)) :=
        fin2SigB _ 10 (fun r p => by
          let np : Sig N := fun x => !(isPiv r x)
          let flag : Sig N := fun x => np x && z2b ((st x).M r c0)
          let xored : Sig N := fun x => xor (z2b ((st x).Pay r p)) (pivP p x)
          let out : Sig N := fun x => if flag x then xored x else z2b ((st x).Pay r p)
          have hb1 : Build A2 {np} 1 := notB (Or.inl (Or.inr (Or.inr ⟨r, rfl⟩)))
          have hb2 : Build (A2 ∪ {np}) {flag} 1 :=
            andB (Or.inr rfl) (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr ⟨r, c0, rfl⟩))))))
          have hb3 : Build ((A2 ∪ {np}) ∪ {flag}) {xored} 4 :=
            xorB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩))))))
              (Or.inl (Or.inl (Or.inr (Or.inr ⟨p, rfl⟩))))
          have hb4 : Build (((A2 ∪ {np}) ∪ {flag}) ∪ {xored}) {out} 4 :=
            iteB (Or.inl (Or.inr rfl)) (Or.inr rfl)
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ⟨r, p, rfl⟩)))))))
          have heq : out = fun x => z2b ((gaussStep col (st x)).Pay r p) := by
            funext x
            simp only [out, flag, np, xored, gaussStep, hcol, ↓reduceDIte, isPiv, cond, c0, pivP]
            cases hf : (!(firstTrue (fun j => !((st x).used j) && z2b ((st x).M j c0)) r) &&
                z2b ((st x).M r c0)) <;> simp [z2b_add, z2b_b2z]
          rw [← heq]
          exact relaxB (transB (transB (transB (extB hb1) (extB hb2)) (extB hb3)) hb4)
            le_rfl Set.subset_union_right (by omega))
      exact relaxB (unionB (unionB husedB hMB) hPB) le_rfl Set.subset_union_right
        (by ring_nf; omega)
    have hall := transB (transB (extB h1) (extB h2)) h3
    exact relaxB hall le_rfl Set.subset_union_right (by ring_nf; omega)
  · have heq : (fun x => gaussStep col (st x)) = st := by
      funext x; simp [gaussStep, hcol]
    rw [heq]
    exact relaxB (idleB (A := Base ∪ gaussSigs st) (B := gaussSigs st) Set.subset_union_right)
      le_rfl Set.subset_union_right (Nat.zero_le _)

theorem gaussElimB {N R C P : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base)
    (M0 : (Fin N → Bool) → Fin R → Fin C → ZMod 2)
    (Pay0 : (Fin N → Bool) → Fin R → Fin P → ZMod 2)
    (hM0 : ∀ r c, (fun x => z2b (M0 x r c)) ∈ Base)
    (hPay0 : ∀ r p, (fun x => z2b (Pay0 x r p)) ∈ Base) :
    Build Base (gaussSigs (fun x => gaussElim (M0 x) (Pay0 x)))
      (C * (R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))) := by
  let st0 : (Fin N → Bool) → GaussState R C P := fun x => ⟨fun _ => false, M0 x, Pay0 x⟩
  have hst0 : gaussSigs st0 ⊆ Base := by
    rintro f ((⟨r, rfl⟩ | ⟨r, c, rfl⟩) | ⟨r, p, rfl⟩)
    · exact hfalse
    · exact hM0 r c
    · exact hPay0 r p
  have hit := iterB (Sigs := gaussSigs) (step := gaussStep)
    (c := R * (R + 4) + (C + P) * (2 * R) + R * (1 + (C + P) * 10))
    (Base := Base) (fun col st => gaussStepB Base hfalse col st) C st0
  exact relaxB hit (Set.union_subset le_rfl hst0) Set.subset_union_right le_rfl

def shiftOneHot {L : ℕ} (p : Fin (L + 1) → Bool) : Fin (L + 1) → Bool :=
  fun k => if h0 : k.val = 0 then false else p ⟨k.val - 1, by omega⟩

theorem shiftOneHot_spec {L e : ℕ} (_he : e < L) :
    shiftOneHot (fun k : Fin (L + 1) => decide (k.val = e)) =
      fun k : Fin (L + 1) => decide (k.val = e + 1) := by
  funext k
  unfold shiftOneHot
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    by_cases hk : k.val = e + 1
    · simp [hk]
    · simp only [hk, decide_false, decide_eq_false_iff_not]; omega
def countOneHot {m : ℕ} (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  (List.range m).foldl
    (fun p r => if hr : r < m then (if u ⟨r, hr⟩ then shiftOneHot p else p) else p)
    (fun k => decide (k.val = 0))

theorem countOneHot_spec {m : ℕ} (u : Fin m → Bool) :
    countOneHot u = fun k : Fin (m + 1) =>
      decide (k.val = (Finset.univ.filter (fun j : Fin m => u j = true)).card) := by
  have hloop : ∀ r ≤ m,
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (fun k : Fin (m + 1) => decide (k.val = 0)) =
      fun k : Fin (m + 1) =>
        decide (k.val = (Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)).card) := by
    intro r
    induction r with
    | zero =>
      intro _; funext k; simp
    | succ r ih =>
      intro hr
      have hrm : r < m := by omega
      let j0 : Fin m := ⟨r, hrm⟩
      set Sr := Finset.univ.filter (fun j : Fin m => j.val < r ∧ u j = true)
      set Sr1 := Finset.univ.filter (fun j : Fin m => j.val < r + 1 ∧ u j = true)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      simp only [hrm, ↓reduceDIte]
      by_cases hu : u j0 = true
      · have hSr1_eq : Sr1 = insert j0 Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hju⟩
            by_cases hje : j.val = r
            · left; exact Fin.ext hje
            · right; exact ⟨by omega, hju⟩
          · rintro (rfl | ⟨hlt, hju⟩)
            · exact ⟨by simp [j0], hu⟩
            · exact ⟨by omega, hju⟩
        have hj0_not : j0 ∉ Sr := by simp [Sr, j0]
        have hlt_m : Sr.card < m := by
          have hsub : Sr1.card ≤ m := by
            calc Sr1.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
              _ = m := Fintype.card_fin m
          rw [hSr1_eq, Finset.card_insert_of_notMem hj0_not] at hsub
          omega
        simp only [j0, hu, ↓reduceIte]
        rw [shiftOneHot_spec hlt_m, hSr1_eq, Finset.card_insert_of_notMem hj0_not]
      · have huf : u j0 = false := by cases h' : u j0 <;> simp_all
        have hSr1_eq : Sr1 = Sr := by
          ext j
          simp only [Sr1, Sr, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hju⟩
            refine ⟨?_, hju⟩
            by_contra hge
            have hje : j = j0 := Fin.ext (by dsimp [j0]; omega)
            rw [hje, huf] at hju; exact Bool.noConfusion hju
          · rintro ⟨hlt, hju⟩; exact ⟨by omega, hju⟩
        simp only [j0, huf, Bool.false_eq_true, ↓reduceIte, hSr1_eq]
  rw [countOneHot, hloop m le_rfl]
  funext k
  congr 1
  congr 1
  congr 1
  ext j
  simp

theorem countOneHotB {N m : ℕ} (Base : Set (Sig N))
    (hfalse : (fun _ => false) ∈ Base) (htrue : (fun _ => true) ∈ Base)
    (u : (Fin N → Bool) → Fin m → Bool)
    (hu : ∀ j : Fin m, (fun x => u x j) ∈ Base) :
    Build Base (Set.range (fun k : Fin (m + 1) => fun x => countOneHot (u x) k))
      (m * ((m + 1) * 4)) := by
  let Sigs : ((Fin N → Bool) → (Fin (m + 1) → Bool)) → Set (Sig N) :=
    fun p => Set.range (fun k : Fin (m + 1) => fun x => p x k)
  let st0 : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun _ k => decide (k.val = 0)
  have hst0 : Sigs st0 ⊆ Base := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k = 0
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => true) := by
        funext _; simp [st0, hk]
      rw [heq]; exact htrue
    · have heq : (fun x : Fin N → Bool => st0 x k) = (fun _ => false) := by
        funext _; simp [st0, hk]
      rw [heq]; exact hfalse
  have hloop : ∀ r, Build Base (Sigs (fun x =>
      (List.range r).foldl
        (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
        (st0 x))) (r * ((m + 1) * 4)) := by
    intro r
    induction r with
    | zero => simpa using idleB (A := Base) (B := Sigs st0) hst0
    | succ r ih =>
      let pr : (Fin N → Bool) → (Fin (m + 1) → Bool) := fun x =>
        (List.range r).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p)
          (st0 x)
      have hstep : Build (Base ∪ Sigs pr)
          (Sigs (fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x))
          ((m + 1) * 4) := by
        by_cases hr : r < m
        · refine finSigB _ 4 (fun k => ?_)
          have hsh : (fun x => shiftOneHot (pr x) k) ∈ Base ∪ Sigs pr := by
            unfold shiftOneHot
            by_cases h0 : k.val = 0
            · simp only [h0, ↓reduceDIte]; exact Or.inl hfalse
            · simp only [h0, ↓reduceDIte]; exact Or.inr ⟨⟨k.val - 1, by omega⟩, rfl⟩
          have heq : (fun x => (if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) k) =
              fun x => if u x ⟨r, hr⟩ then shiftOneHot (pr x) k else pr x k := by
            funext x; simp only [hr, ↓reduceDIte]; cases u x ⟨r, hr⟩ <;> rfl
          rw [heq]
          exact iteB (Or.inl (hu ⟨r, hr⟩)) hsh (Or.inr ⟨k, rfl⟩)
        · have heq : (fun x => if hr' : r < m then (if u x ⟨r, hr'⟩ then shiftOneHot (pr x) else pr x) else pr x) = pr := by
            funext x; simp [hr]
          rw [heq]
          exact relaxB (idleB (A := Base ∪ Sigs pr) (B := Sigs pr) Set.subset_union_right)
            le_rfl Set.subset_union_right (Nat.zero_le _)
      have heq : (fun x => (List.range (r + 1)).foldl
          (fun p i => if hi : i < m then (if u x ⟨i, hi⟩ then shiftOneHot p else p) else p) (st0 x)) =
          fun x => if hr : r < m then (if u x ⟨r, hr⟩ then shiftOneHot (pr x) else pr x) else pr x := by
        funext x; simp [List.range_succ, List.foldl_append, pr]
      rw [heq]
      exact relaxB (seq2B ih hstep) le_rfl Set.subset_union_right (by simp [Nat.succ_mul])
  exact hloop m
theorem bankAnyB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => false) ∈ A) :
    Build A {fun x => (List.finRange n).any (fun i => f i x)} n := by
  simpa [List.any_map,Function.comp_def] using orListB ((List.finRange n).map f) (by simpa using hf) hz
theorem bankAllB {N n} {A : Set (Sig N)} (f : Fin n → Sig N)
    (hf : ∀ i, f i ∈ A) (hz : (fun _ => true) ∈ A) :
    Build A {fun x => (List.finRange n).all (fun i => f i x)} n := by
  simpa [List.all_map,Function.comp_def] using andListB ((List.finRange n).map f) (by simpa using hf) hz

section Compile
variable {N : ℕ}
abbrev X (N : ℕ) := Fin N → Bool
abbrev Single (A : Set (Sig N)) (f : Sig N) (cost : ℕ) := Build A {f} cost
theorem given {A : Set (Sig N)} {f : Sig N} (h : f ∈ A) : Single A f 0 := idleB (Set.singleton_subset_iff.mpr h)
theorem widen {A : Set (Sig N)} {B : Set (Sig N)} {a b : ℕ} (h : Build A B a) (he : a ≤ b) : Build A B b := relaxB h le_rfl Set.subset_union_right he
theorem bothB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => f x && g x) (a+b+1) := seq2B (unionB h h') (andB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
theorem diffB {A : Set (Sig N)} {f g : Sig N} {a b : ℕ} (h : Single A f a) (h' : Single A g b) :
    Single A (fun x => xor (f x) (g x)) (a+b+4) := seq2B (unionB h h') (xorB (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
theorem negB {A : Set (Sig N)} {f : Sig N} {a : ℕ} (h : Single A f a) : Single A (fun x => !(f x)) (a+1) := seq2B h (notB (Or.inr rfl))
theorem plusB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x + g x)) (a+b+4) := by simpa only [z2b_add] using diffB h h'
theorem timesB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => z2b (f x * g x)) (a+b+1) := by simpa only [z2b_mul] using bothB h h'
theorem eqFB {A : Set (Sig N)} {f g : X N → F} {a b : ℕ} (h : Single A (fun x => z2b (f x)) a) (h' : Single A (fun x => z2b (g x)) b) :
    Single A (fun x => decide (f x = g x)) (a+b+5) := by
  have he : ∀ a b : F, decide (a = b) = !xor (z2b a) (z2b b) := by decide +kernel
  simpa only [he,Nat.add_assoc] using negB (diffB h h')
theorem orFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h0 : (fun _ => false) ∈ A) :
    Single A (fun x => (List.finRange m).any (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAnyB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h0))
theorem allFinCost {A : Set (Sig N)} {m c : ℕ} (f : Fin m → Sig N) (hf : ∀ i, Single A (f i) c) (h1 : (fun _ => true) ∈ A) :
    Single A (fun x => (List.finRange m).all (fun i => f i x)) (m*c+m) := seq2B (finSigB f c hf) (bankAllB f (fun i => Or.inr ⟨i,rfl⟩) (Or.inl h1))
def wordS {k} (v : X N → W k) : Set (Sig N) := Set.range fun j => fun x => z2b (v x j)
abbrev WordIn {k} (A : Set (Sig N)) (v : X N → W k) := ∀ j, (fun x => z2b (v x j)) ∈ A
theorem leading {A : Set (Sig N)} {k} {v : X N → W k} : WordIn (A ∪ wordS v) v := fun j => Or.inr ⟨j,rfl⟩
theorem runBuild {k r} (hk : 0 < k) (b : Bool) (name w : X N → W k) (ct : X N → Fin r → W k) (A : Set (Sig N))
    (hc : ∀ b : Bool, (fun _ => b) ∈ A) (hn : WordIn A name) (hw : WordIn A w) (hct : ∀ i, WordIn A (fun x => ct x i)) (l : List (Fin r)) :
    Build A (wordS fun x => run hk b (name x) (ct x) (w x) l) (k*4 + l.length*(k*60)) := by
  induction l using List.reverseRecOn with
  | nil => simpa [run,wordS] using finSigB _ 4 (fun j => plusB (given (hw (shift hk j (start b)))) (given (hn j)))
  | append_singleton l i ih =>
    let z := fun x => run hk b (name x) (ct x) (w x) l
    let B := A ∪ wordS z
    let mix := fun (j : Fin k) (x : X N) => z x j + z x (ix hk (j.val+delay b)) + z x (shift hk j (delay b))
    have mixB (j : Fin k) : Single B (fun x => z2b (mix j x)) 8 :=
      plusB (plusB (given (leading j)) (given (leading (ix hk (j.val+delay b))))) (given (leading (shift hk j (delay b))))
    have one : Single B (fun _ => z2b (1:F)) 0 := given (Or.inl (hc _))
    have hstep : Build B (wordS fun x => run hk b (name x) (ct x) (w x) (l++[i])) (k*60) := by
      refine finSigB _ 60 (fun j => ?_)
      have bus := plusB (plusB (plusB (mixB j) (timesB (plusB one (mixB (ix hk (j.val+1)))) (mixB (ix hk (j.val+2)))))
        (given (Or.inl (hw (shift hk j (feed b i.val)))) : Single B _ 0)) (given (Or.inl (hct i j)) : Single B _ 0)
      simpa only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,mix,z] using widen bus (show _ ≤ 60 by decide +kernel)
    exact widen (seq2B ih hstep) (by simp [Nat.add_mul,Nat.add_assoc])

end Compile

section OracleBuild
variable {N k m : ℕ}
def genCost (k m : ℕ) := k*(m+m*4)
theorem produceB (A : Set (Sig N)) (hc : (fun _ => false) ∈ A) (g : X N → Fin m → W k) (a : X N → W m)
    (hg : ∀ j, WordIn A (fun x => g x j)) (ha : WordIn A a) : Build A (wordS fun x => linGen (g x) (a x)) (genCost k m) := by
  refine finSigB _ _ (fun p => ?_)
  let z := fun (i : Fin m) (x : X N) => z2b (a x i * g x i p)
  have hh := finSigB z 1 (fun i => timesB (given (ha i)) (given (hg i p)))
  have ht := xorListB (A := A ∪ Set.range z) ((List.finRange m).map z) (by intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨i,rfl⟩) (Or.inl hc)
  have he : (fun x => z2b (linGen (g x) (a x) p)) = fun x => xorList (((List.finRange m).map z).map (fun f => f x)) := by
    funext x; simp only [linGen,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,z2b_fin_sum,List.map_map,Function.comp_def,z]
  rw [he]; simpa [Nat.mul_comm] using seq2B hh ht
end OracleBuild

section RawInputs
abbrev InputN (k m t r : ℕ) := (m+3+2*r)*k+t
abbrev Slot (k m t r : ℕ) := Fin k ⊕ ((Fin m × Fin k) ⊕ ((Bool × Fin k) ⊕ ((Bool × Fin r × Fin k) ⊕ Fin t)))
def sBase {k m t r} (j : Fin k) : Slot k m t r := Sum.inl j
def sGen {k m t r} (i : Fin m) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inl (i,j))
def sName {k m t r} (b : Bool) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inl (b,j)))
def sCT {k m t r} (b : Bool) (i : Fin r) (j : Fin k) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inl (b,i,j))))
def sTar {k m t r} (i : Fin t) : Slot k m t r := Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
def slots (k m t r : ℕ) : List (Slot k m t r) :=
  List.ofFn sBase ++ (List.ofFn fun i => List.ofFn (sGen i)).flatten ++ List.ofFn (sName false) ++ List.ofFn (sName true) ++
    (List.ofFn fun i => List.ofFn (sCT false i)).flatten ++ (List.ofFn fun i => List.ofFn (sCT true i)).flatten ++ List.ofFn sTar
theorem sizeSlots (k m t r : ℕ) : (slots k m t r).length = InputN k m t r := by
  simp [slots,List.length_flatten, InputN, Function.comp_def, List.ofFn_const]; ring
theorem allSlots {k m t r} (s : Slot k m t r) : s ∈ slots k m t r := by
  rcases s with j | (⟨i,j⟩ | (⟨b,j⟩ | (⟨b,i,j⟩ | i)))
  · simp [slots,sBase,List.mem_ofFn]
  · simp [slots,sGen,List.mem_flatten,List.mem_ofFn]
  · cases b <;> simp [slots,sName,List.mem_ofFn]
  · cases b <;> simp [slots,sCT,List.mem_flatten,List.mem_ofFn]
  · simp [slots,sTar,List.mem_ofFn]
def sIx {k m t r} (s : Slot k m t r) : Fin (InputN k m t r) :=
  ⟨(slots k m t r).idxOf s, sizeSlots k m t r ▸ List.idxOf_lt_length_of_mem (allSlots s)⟩
def raw {k m t r} (x : X (InputN k m t r)) (s : Slot k m t r) := b2z (x (sIx s))
def vec {k m t r} (f : Slot k m t r → F) : X (InputN k m t r) :=
  fun i => z2b (f ((slots k m t r).get ⟨i.val,by rw [sizeSlots]; exact i.isLt⟩))
theorem raw_vec {k m t r} (f : Slot k m t r → F) : raw (vec f) = f := by
  funext s; simp [raw,vec,sIx,b2z_z2b,List.get_eq_getElem,List.getElem_idxOf]
def assignment {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) : Slot k m t r → F :=
  Sum.elim base (Sum.elim (fun p => gen p.1 p.2) (Sum.elim (fun p => name p.1 p.2) (Sum.elim (fun p => ct p.1 p.2.1 p.2.2) tar)))
theorem vec_spec {k m t r} (base : W k) (gen : Fin m → W k) (name : Bool → W k) (ct : Bool → Fin r → W k) (tar : Fin t → F) :
    let pack := fun w : W k => List.ofFn (fun j => decide (w j ≠ 0))
    List.ofFn (vec (assignment base gen name ct tar)) = pack base ++ (List.ofFn (fun i => pack (gen i))).flatten ++ pack (name false) ++ pack (name true) ++
    (List.ofFn (fun i => pack (ct false i))).flatten ++ (List.ofFn (fun i => pack (ct true i))).flatten ++ List.ofFn (fun i => decide (tar i ≠ 0)) := by
  intro pack
  let f := assignment base gen name ct tar
  have he : List.ofFn (vec f) = (slots k m t r).map (fun s => z2b (f s)) := by
    apply List.ext_getElem
    · simp [sizeSlots]
    · intro i hi hj; simp [vec]
  rw [he]; simp only [slots,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def]; rfl
end RawInputs



section Probes
variable {k m t r : ℕ}
abbrev Fields := Slot k m t r → F
def bg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (j : Fin k) := z (sBase j)
def gg (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin m) (j : Fin k) := z (sGen i j)
def nm (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (j : Fin k) := z (sName b j)
def ctAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (b : Bool) (i : Fin r) (j : Fin k) := z (sCT b i j)
def tarAt (z : Fields (k:=k) (m:=m) (t:=t) (r:=r)) (i : Fin t) := z (sTar i)
def traceOf (time : Fin t → Fin (r+1)) (j : Fin t) := (List.finRange r).take (time j).val

abbrev ZB (p : Prop) := @decide p (Classical.propDecidable _)
def wires0 (N : ℕ) := Set.range (fun i : Fin N => fun x : X N => x i)
def startSet (N : ℕ) : Set (Sig N) := wires0 N ∪ ({fun _ => false} ∪ {fun _ => true})
lemma constants0 {N} (b : Bool) : (fun _ => b) ∈ startSet N := by cases b <;> simp [startSet]
lemma field0 (s : Slot k m t r) : (fun x => z2b (raw x s)) ∈ startSet (InputN k m t r) := by
  left; exact ⟨sIx s,funext (fun x => (z2b_b2z (x (sIx s))).symm)⟩
end Probes
section PeriodRows
variable {m k : ℕ}

abbrev Form (k : ℕ) := W k →ₗ[F] F

def wordSpan (g : Fin m → W k) : Submodule F (W k) :=
  Submodule.span F (Set.range g)

lemma gen_mem_wordSpan (g : Fin m → W k) (j : Fin m) :
    g j ∈ wordSpan g :=
  Submodule.subset_span ⟨j, rfl⟩

lemma linGen_range (g : Fin m → W k) :
    (linGen g).range = wordSpan g := by
  apply le_antisymm
  · rintro w ⟨c, rfl⟩
    change (∑ j : Fin m, c j • g j) ∈ wordSpan g
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (c j) (gen_mem_wordSpan g j)
  · rw [wordSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    simp [linGen, Pi.single_apply, ite_smul]

lemma form_zero_on_span (g : Fin m → W k) (a : Form k)
    (ha : ∀ j, a (g j) = 0) {w : W k} (hw : w ∈ wordSpan g) : a w = 0 := by
  exact (show wordSpan g ≤ a.ker from
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact ha j)) hw

end PeriodRows
section KernelBank
variable {m n k N : ℕ}

def kernelBank (rows : Fin n → Form k) (g : Fin m → W k) : Fin m → W k :=
  let st := gaussElim (fun i j => rows j (g i)) g
  fun i => if st.used i then 0 else st.Pay i

theorem kernelBank_spec (rows : Fin n → Form k) (g : Fin m → W k) (d : W k) :
    d ∈ wordSpan (kernelBank rows g) ↔ d ∈ wordSpan g ∧ ∀ j, rows j d = 0 := by
  let M : Fin m → W n := fun i j => rows j (g i)
  let st := gaussElim M g
  obtain ⟨_, hp, hz, he, _⟩ := gaussElim_invariants M g
  let f (T : Submodule F (W k)) (_ : W n) (p : W k) : (W k) ⧸ T :=
    Submodule.Quotient.mk p
  have hspan : wordSpan st.Pay = wordSpan g := by
    have hh (T : Submodule F (W k)) : (∀ i, st.Pay i ∈ T) ↔ ∀ i, g i ∈ T := by
      simpa [f] using he _ (f T) (by intros; simp [f])
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hh _).mpr (gen_mem_wordSpan g) i)
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hh _).mp (gen_mem_wordSpan st.Pay) i)
  have hgraph (i : Fin m) (j : Fin n) : st.M i j = rows j (st.Pay i) := by
    let f' (u : W n) (v : W k) : W n := fun j => u j - rows j v
    have hd : ∀ i, f' (st.M i) (st.Pay i) = 0 :=
      (he _ f' (by intros; funext j; simp only [f', Pi.add_apply, map_add]; abel)).mpr
        (by intro i; ext j; simp [f', M])
    exact sub_eq_zero.mp (congrFun (hd i) j)
  constructor
  · intro hd
    have hs : wordSpan (kernelBank rows g) ≤ wordSpan g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (if st.used i then 0 else st.Pay i) ∈ wordSpan g
      rw [← hspan]
      split
      · exact Submodule.zero_mem _
      · exact gen_mem_wordSpan st.Pay i
    refine ⟨hs hd, fun j => form_zero_on_span _ _ ?_ hd⟩
    intro i
    change rows j (if st.used i then 0 else st.Pay i) = 0
    cases hi : st.used i
    · simpa [hi] using (hgraph i j).symm.trans (hz i hi j)
    · simp
  · rintro ⟨hd, hd0⟩
    have hc' : d ∈ (linGen st.Pay).range := by rwa [linGen_range, hspan]
    obtain ⟨a, ha⟩ := hc'
    change (∑ i, a i • st.Pay i) = d at ha
    have hau (i : Fin m) (hi : st.used i = true) : a i = 0 := by
      obtain ⟨j, hj, hj'⟩ := hp i hi
      have hh := congrArg (rows j) ha
      simp only [map_sum, map_smul, smul_eq_mul, ← hgraph, hd0] at hh
      rw [Fintype.sum_eq_single i] at hh
      · change a i * st.M i j = 0 at hh
        rwa [show st.M i j = 1 from hj, mul_one] at hh
      · intro u hu; rw [hj' u hu, mul_zero]
    rw [← linGen_range]
    refine ⟨a, ?_⟩
    change (∑ i, a i • (if st.used i then 0 else st.Pay i)) = d
    rw [← ha]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : st.used i
    · simp
    · simp [hau i hi]

def elimCost (m n k : ℕ) :=
  n * (m * (m + 4) + (n + k) * (2 * m) + m * (1 + (n + k) * 10))

theorem kernelBankB (A : Set (Sig N)) (hc : (fun _ => false) ∈ A)
    (rows : X N → Fin n → Form k) (g : X N → Fin m → W k)
    (hM : ∀ i j, (fun x => z2b (rows x j (g x i))) ∈ A)
    (hg : ∀ i, WordIn A (fun x => g x i)) :
    Build A (⋃ i : Fin m, wordS (fun x => kernelBank (rows x) (g x) i))
      (elimCost m n k + m * (k * 4)) := by
  let st (x : X N) := gaussElim (fun i j => rows x j (g x i)) (g x)
  have H := gaussElimB A hc (fun x i j => rows x j (g x i)) g hM (fun i j => hg i j)
  refine seq2B H (finB _ _ (fun i => finSigB _ 4 (fun j => ?_)))
  have h1 : (fun x => (st x).used i) ∈ A ∪ gaussSigs st := Or.inr (Or.inl (Or.inl ⟨i, rfl⟩))
  have h2 : (fun x => z2b ((st x).Pay i j)) ∈ A ∪ gaussSigs st := Or.inr (Or.inr ⟨i, j, rfl⟩)
  have E := iteB h1 (Or.inl hc) h2
  have hE : (fun x => z2b (kernelBank (rows x) (g x) i j)) =
      (fun x => if (st x).used i then false else z2b ((st x).Pay i j)) := by
    funext x
    by_cases hi : (st x).used i <;> simp [kernelBank, st, hi, z2b_zero]
  simpa only [hE] using E

end KernelBank

section RankTest
variable {k m N : ℕ}

def familySpan {I : Type} (f : I → W k) : Submodule F (W k) :=
  Submodule.span F (Set.range f)

lemma mem_familySpan {I : Type} (f : I → W k) (i : I) : f i ∈ familySpan f :=
  Submodule.subset_span (Set.mem_range_self i)

def rankCost (m k : ℕ) := elimCost m k 0 + m * ((m+1)*4)

theorem finRankEqB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (g : X N → Fin m → W k) (hg : ∀ i, WordIn A (fun x => g x i)) (d : ℕ) :
    Single A (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) (rankCost m k) := by
  let st (x : X N) := gaussElim (g x) (fun _ => Fin.elim0)
  by_cases hd : d ≤ m
  · let j : Fin (m+1) := ⟨d, by omega⟩
    have H := gaussElimB A (hc false) g (fun _ _ => Fin.elim0) (fun i p => hg i p)
      (fun i p => p.elim0)
    have T := countOneHotB (A ∪ gaussSigs st) (Or.inl (hc false)) (Or.inl (hc true))
      (fun x => (st x).used) (fun i => Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))
    refine seq2B H (relaxB T le_rfl ?_ le_rfl)
    rintro s rfl
    right
    refine ⟨j, funext fun x => ?_⟩
    change countOneHot (st x).used j = ZB (Module.finrank F (familySpan (g x)) = d)
    rw [countOneHot_spec]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, j]
    rw [gaussElim_rank_eq (g x) (fun _ => Fin.elim0)]
    exact eq_comm
  · have hb (x : X N) : Module.finrank F (familySpan (g x)) ≤ m := by
      change Module.finrank F (Submodule.span F (Set.range (g x))) ≤ m
      rw [← gaussElim_rank_eq (g x) (fun _ => Fin.elim0)]
      simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin m))) _)
    have he : (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) =
        (fun _ => false : Sig N) := funext fun x => by
      have hx := hb x
      simp [ZB, show Module.finrank F (familySpan (g x)) ≠ d by omega]
    rw [he]
    exact widen (given (hc false)) (Nat.zero_le _)

theorem rankEqB {I : Type} [Fintype I] (A : Set (Sig N))
    (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (g : X N → I → W k) (hg : ∀ i, WordIn A (fun x => g x i)) (d : ℕ) :
    Single A (fun x => ZB (Module.finrank F (familySpan (g x)) = d))
      (rankCost (Fintype.card I) k) := by
  let e := (Fintype.equivFin I).symm
  have he (x : X N) : familySpan (g x ∘ e) = familySpan (g x) := by
    unfold familySpan
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have H := finRankEqB A hc (fun x => g x ∘ e) (fun i => hg (e i)) d
  have E : (fun x => ZB (Module.finrank F (familySpan (g x ∘ e)) = d)) =
      (fun x => ZB (Module.finrank F (familySpan (g x)) = d)) := funext fun x => by rw [he x]
  rwa [E] at H

def addRow {I : Type} (g : I → W k) (v : W k) : Option I → W k :=
  fun i => i.elim v g

lemma addRow_span {I : Type} (g : I → W k) (v : W k) :
    familySpan (addRow g v) = familySpan g ⊔ Submodule.span F {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | none => exact (le_sup_right : Submodule.span F {v} ≤ _) (Submodule.subset_span rfl)
    | some i => exact (le_sup_left : familySpan g ≤ _) (mem_familySpan g i)
  · apply sup_le
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact mem_familySpan (addRow g v) (some i))
    · exact Submodule.span_le.mpr (by rintro _ rfl; exact mem_familySpan (addRow g _) none)

theorem addRow_rank_eq_iff {I : Type} (g : I → W k) (v : W k) (d : ℕ)
    (hd : Module.finrank F (familySpan g) = d) :
    Module.finrank F (familySpan (addRow g v)) = d ↔ v ∈ familySpan g := by
  rw [addRow_span]
  by_cases hv : v ∈ familySpan g
  · have hspan : Submodule.span F {v} ≤ familySpan g :=
      Submodule.span_le.mpr (by rintro _ rfl; exact hv)
    rw [sup_eq_left.mpr hspan, hd]
    simp [hv]
  · rw [Submodule.finrank_sup_span_singleton hv, hd]
    simp [hv]

def chooseRow (g : Fin m → W k) (c : Fin m → Bool) : W k :=
  linGen g (fun i => b2z (firstTrue c i))

lemma chooseRow_mem (g : Fin m → W k) (c : Fin m → Bool) :
    chooseRow g c ∈ wordSpan g := by rw [← linGen_range]; exact ⟨_, rfl⟩

lemma chooseRow_eq (g : Fin m → W k) (c : Fin m → Bool) :
    (∃ i, c i = true) → ∃ i, c i = true ∧ chooseRow g c = g i := by
  intro h
  obtain ⟨i, hi⟩ := (exists_firstTrue_iff c).mpr h
  refine ⟨i, ((firstTrue_spec c i).mp hi).1, ?_⟩
  change (∑ j, b2z (firstTrue c j) • g j) = _
  rw [Fintype.sum_eq_single i]
  · simp [hi, b2z]
  · intro j hj
    have h' : firstTrue c j = false := Bool.eq_false_iff.mpr (fun h => hj (firstTrue_unique c h hi))
    simp [h', b2z]

theorem chooseRowB (A : Set (Sig N)) (hz : (fun _ => false) ∈ A)
    (g : X N → Fin m → W k) (c : X N → Fin m → Bool)
    (hg : ∀ i, WordIn A (fun x => g x i))
    (hc : ∀ i, (fun x => c x i) ∈ A) :
    Build A (wordS (fun x => chooseRow (g x) (c x))) (m * (m+2) + genCost k m) := by
  have H := firstTrueB (fun i x => c x i) hz hc
  refine seq2B H (produceB _ (Or.inl hz) g (fun x i => b2z (firstTrue (c x) i))
    (fun i p => Or.inl (hg i p)) (fun i => ?_))
  right
  refine ⟨i, funext fun x => ?_⟩
  exact (z2b_b2z _).symm

end RankTest

section CompleteBasis
variable {k m N s n : ℕ}

lemma familySpan_fin0 (v : Fin 0 → W k) : familySpan v = ⊥ := by
  simp [familySpan, Set.range_eq_empty]

lemma familySpan_snoc (prev : Fin n → W k) (v : W k) :
    familySpan (Fin.snoc prev v) = familySpan prev ⊔ Submodule.span F {v} := by
  have h : Set.range (Fin.snoc prev v) = Set.range (addRow prev v) := by
    ext w
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.lastCases with
      | last => exact ⟨none, by simp [addRow]⟩
      | cast i => exact ⟨some i, by simp [addRow]⟩
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact ⟨Fin.last n, by simp [addRow]⟩
      | some i => exact ⟨i.castSucc, by simp [addRow]⟩
  unfold familySpan
  rw [h]
  exact addRow_span prev v

def growPick (g : Fin m → W k) (prev : Fin n → W k) : W k :=
  chooseRow g fun i => Bool.not (ZB (Module.finrank F (familySpan (addRow prev (g i))) = n))

lemma growPick_mem (g : Fin m → W k) (prev : Fin n → W k) : growPick g prev ∈ wordSpan g :=
  chooseRow_mem _ _

lemma growPick_fresh (g : Fin m → W k) (prev : Fin n → W k)
    (hr : Module.finrank F (familySpan prev) = n) (hn : n < Module.finrank F (wordSpan g)) :
    growPick g prev ∉ familySpan prev := by
  have h : ∃ i, g i ∉ familySpan prev := by
    by_contra! he
    have hl : wordSpan g ≤ familySpan prev := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact he i)
    exact (Nat.not_le.mpr hn) ((Submodule.finrank_mono hl).trans_eq hr)
  obtain ⟨i, hi⟩ := h
  let c := fun i => Bool.not (ZB (Module.finrank F (familySpan (addRow prev (g i))) = n))
  have hc (i : Fin m) : c i = true ↔ g i ∉ familySpan prev := by
    simp [c, ZB, addRow_rank_eq_iff _ _ _ hr]
  obtain ⟨j, hj, he⟩ := chooseRow_eq g c ⟨i, (hc i).mpr hi⟩
  change chooseRow g c ∉ familySpan prev
  rw [he]
  exact (hc j).mp hj

def extendRows (g : Fin m → W k) (prev : Fin s → W k) : (d : ℕ) → Fin (s+d) → W k
  | 0 => prev
  | d+1 => Fin.snoc (extendRows g prev d) (growPick g (extendRows g prev d))

lemma extendRows_original (g : Fin m → W k) (prev : Fin s → W k) (d : ℕ) (i : Fin s) :
    extendRows g prev d (i.castAdd d) = prev i := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have h : i.castAdd (d+1) = (i.castAdd d).castSucc := rfl
      rw [h, extendRows, Fin.snoc_castSucc, ih]

lemma extendRows_sub (g : Fin m → W k) (prev : Fin s → W k)
    (h : familySpan prev ≤ wordSpan g) (d : ℕ) : familySpan (extendRows g prev d) ≤ wordSpan g := by
  induction d with
  | zero => exact h
  | succ d ih =>
      rw [extendRows, familySpan_snoc]
      refine sup_le ih (Submodule.span_le.mpr ?_)
      rintro _ rfl
      exact growPick_mem _ _

theorem extendRows_rank (g : Fin m → W k) (prev : Fin s → W k)
    (h : Module.finrank F (familySpan prev) = s) (d : ℕ) (hd : s+d ≤ Module.finrank F (wordSpan g)) :
    Module.finrank F (familySpan (extendRows g prev d)) = s+d := by
  induction d with
  | zero => exact h
  | succ d ih =>
      have hs := ih (by omega)
      rw [extendRows, familySpan_snoc, Submodule.finrank_sup_span_singleton (growPick_fresh g _ hs (by omega)), hs]
      omega

def bankS {I : Type} (v : X N → I → W k) : Set (Sig N) := ⋃ i, wordS (fun x => v x i)

lemma bankS_mem {I : Type} {v : X N → I → W k} (i : I) : WordIn (bankS v) (fun x => v x i) :=
  fun j => Set.mem_iUnion.mpr ⟨i, ⟨j, rfl⟩⟩

theorem snocBankB (A : Set (Sig N)) (prev : X N → Fin n → W k) (v : X N → W k)
    (p : ℕ) (H : Build A (wordS v) p) (hprev : bankS prev ⊆ A) :
    Build A (bankS (fun x => Fin.snoc (prev x) (v x))) p := by
  refine relaxB H le_rfl ?_ le_rfl
  intro f hf
  obtain ⟨i, ⟨j, rfl⟩⟩ := Set.mem_iUnion.mp hf
  refine Fin.lastCases (motive := fun i =>
    (fun x => z2b ((Fin.snoc (prev x) (v x) : Fin (n+1) → W k) i j)) ∈ A ∪ wordS v)
    ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Set.mem_union]
    exact Or.inr ⟨j,rfl⟩
  · simp only [Fin.snoc_castSucc, Set.mem_union]
    exact Or.inl (hprev (bankS_mem (v := prev) i j))

def growPickCost (n m k : ℕ) := m*(rankCost (n+1) k + 1) + (m*(m+2) + genCost k m)

theorem growPickB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin n → W k) (g : X N → Fin m → W k)
    (hp : ∀ i, WordIn A (fun x => prev x i)) (hg : ∀ i, WordIn A (fun x => g x i)) :
    Build A (wordS (fun x => growPick (g x) (prev x))) (growPickCost n m k) := by
  let c (i : Fin m) (x : X N) := Bool.not (ZB (Module.finrank F (familySpan (addRow (prev x) (g x i))) = n))
  have H : Build A (Set.range c) (m*(rankCost (n+1) k + 1)) := by
    refine finSigB c _ (fun i => ?_)
    simpa [c] using negB (rankEqB A hc (fun x => addRow (prev x) (g x i))
      (by intro j; cases j with | none => exact hg i | some j => exact hp j) n)
  exact seq2B H (chooseRowB _ (Or.inl (hc false)) g (fun x i => c i x)
    (fun i j => Or.inl (hg i j)) (fun i => Or.inr ⟨i, rfl⟩))

theorem extendRowsB (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (prev : X N → Fin s → W k) (g : X N → Fin m → W k) (hp : bankS prev ⊆ A)
    (hg : ∀ i, WordIn A (fun x => g x i)) (d p : ℕ) (hcost : ∀ i < d, growPickCost (s+i) m k ≤ p) :
    Build A (bankS (fun x => extendRows (g x) (prev x) d)) (d*p) := by
  induction d with
  | zero => simpa only [extendRows, Nat.zero_mul] using idleB hp
  | succ d ih =>
      let cur (x : X N) := extendRows (g x) (prev x) d
      let A' := A ∪ bankS cur
      have H := ih (fun i hi => hcost i (by omega))
      have G := growPickB A' (fun b => Or.inl (hc b)) cur g
        (fun i p => Or.inr (bankS_mem i p)) (fun i p => Or.inl (hg i p))
      have D := snocBankB A' cur _ _ G Set.subset_union_right
      exact widen (seq2B H D) (by rw [Nat.succ_mul]; gcongr; exact hcost _ (by omega))

end CompleteBasis

-- Run a circuit on signals already available in an enclosing circuit.
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def sigGate {N : ℕ} (ls : List (Sig N)) (g : Gate) : Sig N :=
  fun x => g.op.eval ((g.inputs.map (fun i => ls.getD i (fun _ => false))).map (fun s => s x))

def sigGates {N : ℕ} (ls : List (Sig N)) (gs : List Gate) : List (Sig N) :=
  gs.foldl (fun ws g => ws ++ [sigGate ws g]) ls

lemma sigGate_eval {N} (ls : List (Sig N)) (g : Gate) (x : X N) :
    sigGate ls g x = g.op.eval (g.inputs.map fun i => (ls.map (fun f => f x)).getD i false) := by
  unfold sigGate
  congr 1
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  by_cases hi : i < ls.length
  · simp [hi]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)]

lemma sigGates_eval {N} (ls : List (Sig N)) (gs : List Gate) (x : X N) :
    (sigGates ls gs).map (fun f => f x) = (Circuit.mk gs 0).wires (ls.map (fun f => f x)) := by
  induction gs generalizing ls with
  | nil => rfl
  | cons g gs ih =>
    change (sigGates (ls ++ [sigGate ls g]) gs).map _ = _
    rw [ih]
    simp [Circuit.wires, sigGate_eval]

lemma sigGates_build {N} (A : Set (Sig N)) (ls : List (Sig N)) (gs : List Gate)
    (hc : (fun _ => false) ∈ A) (hl : ∀ f ∈ ls, f ∈ A) (hf : FanInTwo ⟨gs,0⟩) :
    Build A {f | f ∈ sigGates ls gs} gs.length := by
  induction gs generalizing ls A with
  | nil => exact idleB hl
  | cons g gs ih =>
    have hg := hf g List.mem_cons_self
    have hb : Build A {sigGate ls g} 1 := by
      refine gateB _ _ _ hg.1 (by simpa using hg.2) ?_ (fun _ => rfl)
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro i _
      by_cases hi : i < ls.length
      · exact hl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
      · rwa [List.getD_eq_default _ _ (by omega)]
    have hn := ih (A ∪ {sigGate ls g}) (ls ++ [sigGate ls g]) (Or.inl hc)
      (by intro f h; rcases List.mem_append.mp h with h | h
          · exact Or.inl (hl f h)
          · exact Or.inr (List.mem_singleton.mp h))
      (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    simpa only [sigGates, List.foldl_cons, List.length_cons, Nat.add_comm 1] using seq2B hb hn

def observed {N} (C : Circuit) (ls : List (Sig N)) (w : ℕ) : Sig N :=
  fun x => (C.wires (ls.map (fun f => f x))).getD w false

theorem circuitBuild {N} (A : Set (Sig N)) (ls : List (Sig N)) (C : Circuit)
    (hc : (fun _ => false) ∈ A) (hl : ∀ f ∈ ls, f ∈ A) (hf : FanInTwo C) :
    Build A (Set.range (observed C ls)) C.size := by
  have h := sigGates_build A ls C.gates hc hl hf
  refine relaxB h le_rfl ?_ le_rfl
  rintro _ ⟨i,rfl⟩
  let ws := sigGates ls C.gates
  have he (x : X N) : C.wires (ls.map (fun f => f x)) = ws.map (fun f => f x) :=
    (sigGates_eval ls C.gates x).symm
  by_cases hi : i < ws.length
  · right
    have eq : observed C ls i = ws[i] := by
      funext x
      simp [observed, he, hi]
    rw [eq]
    exact List.getElem_mem _
  · left
    have eq : observed C ls i = fun _ => false := by
      funext x
      unfold observed
      rw [he x]
      exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
    rwa [eq]

-- A row bank represents an output quotient by spanning its annihilator.
section Output
variable {t g m : ℕ}

def units (n : ℕ) (i : Fin n) : W n := Pi.single i 1

lemma linGen_units (x : W t) : linGen (units t) x = x := by
  ext j
  simp [linGen, units, Finset.sum_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]

lemma units_span (n : ℕ) : wordSpan (units n) = ⊤ := by
  rw [← linGen_range]
  exact LinearMap.range_eq_top.mpr (fun x => ⟨x, linGen_units x⟩)

def pairing (v : W t) : Form t := ∑ i : Fin t, v i • (LinearMap.proj i : Form t)

lemma pairing_apply (v w : W t) : pairing v w = ∑ i, v i * w i := by
  simp [pairing, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

lemma pairing_symm (v w : W t) : pairing v w = pairing w v := by
  simp only [pairing_apply, mul_comm]

lemma form_coord (l : Form t) (v : W t) :
    pairing (fun i => l (units t i)) v = l v := by
  conv_rhs => rw [← linGen_units v]
  change _ = l (∑ i, v i • units t i)
  simp [map_sum, pairing_apply, mul_comm, smul_eq_mul]

def quotientMap (rows : Fin t → W t) : W t →ₗ[F] W t :=
  LinearMap.pi (fun i => pairing (rows i))

def Presents (rows : Fin t → W t) (H : Submodule F (W t)) : Prop :=
  ∀ y, y ∈ wordSpan rows ↔ ∀ w ∈ H, pairing y w = 0

lemma presents_bot : Presents (units t) ⊥ := by
  simp [Presents, units_span]

lemma ker_quotient {rows : Fin t → W t} {H : Submodule F (W t)} (h : Presents rows H) :
    (quotientMap rows).ker = H := by
  ext w
  change ((fun i => pairing (rows i) w) = 0) ↔ _
  constructor
  · intro he
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff H w).mp
    intro l hl
    let y := fun i => l (units t i)
    have hy : y ∈ wordSpan rows := (h y).mpr (fun u hu => (form_coord l u).trans (((Submodule.mem_dualAnnihilator l).mp hl) u hu))
    rw [← form_coord l w, pairing_symm]
    exact form_zero_on_span rows (pairing w) (fun j => (pairing_symm _ _).trans (congrFun he j)) hy
  · intro hw
    funext i
    exact (h _).mp (gen_mem_wordSpan rows i) _ hw

def Anf {g t} (d : ℕ) (f : W g → W t) : Prop :=
  ∀ j, ∃ c : Finset (Fin g) → F, ∀ x, f x j =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin g) => S.card ≤ d), c S * ∏ i ∈ S, x i

lemma anf_project {d} {f : W g → W t} (hf : Anf d f) (q : Fin t → W t) :
    Anf d (fun x => quotientMap q (f x)) := by
  classical
  choose c hc using hf
  intro j
  refine ⟨fun S => ∑ i, q j i * c i S, fun x => ?_⟩
  change pairing _ _ = _
  simp only [pairing_apply, hc, Finset.mul_sum, ← mul_assoc, Finset.sum_mul]
  rw [Finset.sum_comm]

def Cert (f : W g → W t) (q : Fin t → W t) (p : Fin g → W g) (l : Fin g → W t) : Prop :=
  (∀ z, linGen p (linGen p z) = linGen p z) ∧ ∀ v a,
    (∀ x, quotientMap q (f (x+v)) = quotientMap q (f x) + a) ↔
      linGen p v = v ∧ linGen l v = a

lemma extracted_iff {f : W g → W t} {q H p l} (hq : Presents q H) (hc : Cert f q p l) (v : W g) :
    v ∈ Fiber.dirsSub f H ↔ linGen p v = v := by
  have hk := ker_quotient hq
  constructor
  · intro hv
    apply ((hc.2 v (quotientMap q (f v - f 0))).mp ?_).1
    intro x
    have he : (f (x+v) - f x) - (f v - f 0) ∈ (quotientMap q).ker := hk ▸ hv x
    simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero, sub_eq_iff_eq_add', add_zero] using he
  · intro hv x
    have he := (hc.2 v _).mpr ⟨hv,rfl⟩
    rw [← hk, LinearMap.mem_ker, map_sub, map_sub, map_sub, he x]
    have h0 := he 0
    rw [zero_add] at h0
    rw [h0]
    abel

lemma extracted_span {f : W g → W t} {q H p l} (hq : Presents q H) (hc : Cert f q p l) :
    wordSpan p = Fiber.dirsSub f H := by
  rw [← linGen_range]
  ext v
  rw [extracted_iff hq hc]
  exact ⟨fun ⟨w,hw⟩ => hw ▸ hc.1 w, fun hv => ⟨v,hv⟩⟩

def shifts (f : W g → W t) (p : Fin g → W g) (i : Fin g) := f (p i) - f 0

def advance (f : W g → W t) (q : Fin t → W t) (p : Fin g → W g) :=
  kernelBank (fun i => pairing (shifts f p i)) q

lemma linGen_single (p : Fin g → W t) (i : Fin g) : linGen p (units g i) = p i := by
  simp [linGen, units, Pi.single_apply, ite_smul]

lemma advance_spec {f : W g → W t} {q H p l} (hq : Presents q H) (hc : Cert f q p l) :
    Presents (advance f q p) (Fiber.growSub f H) := by
  let Q := quotientMap q
  have hk : Q.ker = H := ker_quotient hq
  have hspan := extracted_span hq hc
  have hoff (v : W g) (hv : linGen p v = v) : Q (f v - f 0) = linGen l v := by
    have hh := (hc.2 v _).mpr ⟨hv,rfl⟩ 0
    rw [zero_add] at hh
    change Q (f v) = Q (f 0) + _ at hh
    rw [map_sub, hh]
    abel
  have hp (i : Fin g) : linGen p (p i) = p i := by
    simpa only [linGen_single] using hc.1 (units g i)
  have hmod (c : W g) : (f (linGen p c) - f 0) - linGen (shifts f p) c ∈ H := by
    rw [← hk, LinearMap.mem_ker, map_sub, sub_eq_zero, hoff _ (hc.1 c)]
    change linGen l (∑ i, c i • p i) = Q (∑ i, c i • shifts f p i)
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (c i • ·) (hoff _ (hp i)).symm)
  intro y
  rw [advance, kernelBank_spec, hq y]
  constructor
  · rintro ⟨hy,hp'⟩
    have hs : Fiber.growSub f H ≤ (pairing y).ker := by
      apply sup_le hy
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      have hr : v ∈ (linGen p).range := (linGen_range p).symm ▸ hspan.symm ▸ hv
      obtain ⟨c,rfl⟩ := hr
      have h1 := hy _ (hmod c)
      have h2 : pairing y (linGen (shifts f p) c) = 0 := by
        change pairing y (∑ i, c i • shifts f p i) = 0
        simp [map_sum, fun i => (pairing_symm y (shifts f p i)).trans (hp' i)]
      simpa [map_sub, h2] using h1
    exact fun w hw => hs hw
  · intro hy
    refine ⟨fun w hw => hy _ ((le_sup_left : H ≤ Fiber.growSub f H) hw), fun i => ?_⟩
    rw [pairing_symm]
    apply hy
    apply (le_sup_right : Submodule.span F _ ≤ Fiber.growSub f H)
    apply Submodule.subset_span
    exact ⟨p i, hspan ▸ gen_mem_wordSpan p i, rfl⟩

end Output

-- Select independent raw generators and restrict the coefficient polynomial to those coordinates.
section Coordinates
variable {k m g a n t d : ℕ}

def firstRows (v : Fin m → W k) (a : ℕ) : Fin a → W k :=
  extendRows v Fin.elim0 a ∘ (finCongr (Nat.zero_add a)).symm

lemma firstRows_span (v : Fin m → W k) (a : ℕ) :
    wordSpan (firstRows v a) = wordSpan (extendRows v Fin.elim0 a) := by
  unfold wordSpan firstRows
  rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

lemma firstRows_rank (v : Fin m → W k) (ha : a ≤ Module.finrank F (wordSpan v)) :
    Module.finrank F (wordSpan (firstRows v a)) = a := by
  rw [firstRows_span]
  exact (extendRows_rank v (Fin.elim0 : Fin 0 → W k)
    (by rw [familySpan_fin0]; simp) a (by simpa using ha)).trans (Nat.zero_add a)

lemma rank_independent (v : Fin n → W k) :
    Module.finrank F (wordSpan v) = n ↔ LinearIndependent F v := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  change Module.finrank F (wordSpan v) = n ↔ Fintype.card (Fin n) = Module.finrank F (wordSpan v)
  simp [eq_comm]

lemma firstRows_full (v : Fin m → W k) (ha : Module.finrank F (wordSpan v) = a) :
    wordSpan (firstRows v a) = wordSpan v := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [firstRows_span]
    exact extendRows_sub v Fin.elim0 (by rw [familySpan_fin0]; exact bot_le) _
  · rw [firstRows_rank v ha.ge,ha]

lemma firstRows_from (v : Fin m → W k) (ha : a ≤ Module.finrank F (wordSpan v)) :
    ∃ e : Fin a ↪ Fin m, ∀ i, firstRows v a i = v (e i) := by
  classical
  have hrow (b : ℕ) (hb : b ≤ a) (i : Fin (0+b)) : ∃ j, extendRows v Fin.elim0 b i = v j := by
    induction b with
    | zero => exact i.elim0
    | succ b ih =>
      induction i using Fin.lastCases with
      | cast i => simpa [extendRows] using ih (by omega) i
      | last =>
        simp only [extendRows, Fin.snoc_last]
        let prev := extendRows v (Fin.elim0 : Fin 0 → W k) b
        have hr : Module.finrank F (familySpan prev) = 0+b :=
          extendRows_rank v _ (by rw [familySpan_fin0]; simp) _ (by omega)
        have hf := growPick_fresh v prev hr (by omega)
        unfold growPick at hf ⊢
        generalize (fun i => Bool.not (ZB (Module.finrank F (familySpan (addRow prev (v i))) = 0+b))) = c at hf ⊢
        by_cases he : ∃ i, c i = true
        · obtain ⟨j,_,hj⟩ := chooseRow_eq v c he
          exact ⟨j,hj⟩
        · have hzero (i) : firstTrue c i = false := by
            apply Bool.eq_false_iff.mpr
            exact fun h => he ⟨i, ((firstTrue_spec c i).mp h).1⟩
          have hz : chooseRow v c = 0 := by simp [chooseRow,linGen,hzero,b2z]
          exact False.elim (hf (hz ▸ Submodule.zero_mem _))
  choose e he using fun i : Fin a => hrow a le_rfl ((finCongr (Nat.zero_add a)).symm i)
  have hli := (rank_independent _).mp (firstRows_rank v ha)
  exact ⟨⟨e, fun i j hij => hli.injective ((he i).trans ((congrArg v hij).trans (he j).symm))⟩,he⟩

lemma linGen_injective (v : Fin n → W k) (hi : LinearIndependent F v) :
    Function.Injective (linGen v) := by
  intro a b hab
  have he : (∑ i, (a-b) i • v i) = 0 := by
    change linGen v (a-b) = 0
    rw [map_sub,hab,sub_self]
  have hz := (Fintype.linearIndependent_iff.mp hi) (a-b) he
  apply sub_eq_zero.mp
  ext i
  exact hz i

def basisEquiv (v : Fin n → W k) (H : Submodule F (W k))
    (hi : LinearIndependent F v) (hs : wordSpan v = H) : W n ≃ₗ[F] H :=
  (LinearEquiv.ofInjective (linGen v) (linGen_injective v hi)).trans
    (LinearEquiv.ofEq _ _ ((linGen_range v).trans hs))

lemma basisEquiv_val (v : Fin n → W k) (H : Submodule F (W k))
    (hi : LinearIndependent F v) (hs : wordSpan v = H) (x : W n) :
    (basisEquiv v H hi hs x).val = linGen v x := rfl

def pad (e : Fin g ↪ Fin m) (x : W g) : W m := Function.extend e x 0

lemma pad_linGen (e : Fin g ↪ Fin m) (v : Fin m → W k) (x : W g) :
    linGen v (pad e x) = linGen (v ∘ e) x := by
  classical
  change ∑ i, pad e x i • v i = ∑ j, x j • v (e j)
  calc
    _ = ∑ i ∈ Finset.univ.map e, pad e x i • v i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
      have hn : ¬∃ j, e j = i := by simpa using hi
      simp [pad,Function.extend_apply' _ _ _ hn]
    _ = _ := by simp [Finset.sum_map,pad,e.injective.extend_apply]

lemma anf_restrict {f : W m → W t} (hf : Anf d f) (e : Fin g ↪ Fin m) :
    Anf d (fun x => f (pad e x)) := by
  classical
  intro j
  obtain ⟨c,hc⟩ := hf j
  refine ⟨fun S => c (S.map e), fun x => ?_⟩
  dsimp only
  rw [hc]
  let sm := Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ d)
  let sg := Finset.univ.filter (fun S : Finset (Fin g) => S.card ≤ d)
  let emb : Finset (Fin g) ↪ Finset (Fin m) := ⟨fun S => S.map e, Finset.map_injective e⟩
  let term := fun S : Finset (Fin m) => c S * ∏ i ∈ S, pad e x i
  change ∑ S ∈ sm, term S = _
  have hsub : sg.map emb ⊆ sm := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := Finset.mem_map.mp hS
    simpa [sm,emb,sg] using hT
  rw [← Finset.sum_subset hsub (f:=term)]
  · rw [Finset.sum_map]
    simp [term,emb,Finset.prod_map,pad,e.injective.extend_apply,sg]
  · intro S hS hn
    have hbad : ∃ i ∈ S, i ∉ Set.range e := by
      by_contra! hin
      let T := S.preimage e e.injective.injOn
      have heq : T.map e = S := by
        ext i
        simp only [Finset.mem_map]
        constructor
        · rintro ⟨u,hu,rfl⟩; exact Finset.mem_preimage.mp hu
        · intro hi; obtain ⟨u,rfl⟩ := hin i hi
          exact ⟨u,Finset.mem_preimage.mpr hi,rfl⟩
      apply hn
      apply Finset.mem_map.mpr
      refine ⟨T,?_,heq⟩
      have := congrArg Finset.card heq
      simp only [Finset.card_map] at this
      simpa [sg,sm,this] using hS
    obtain ⟨i,hi,hh⟩ := hbad
    have hz : pad e x i = 0 := Function.extend_apply' _ _ _ hh
    simp [term,Finset.prod_eq_zero hi hz]

end Coordinates

-- Project the sampled probes, extract constant differences, and update the output quotient.
section Rounds
variable {N g t d : ℕ}

def Oracle (A : Set (Sig N)) (f : X N → W g → W t) (c : ℕ) : Prop :=
  ∀ B, A ⊆ B → ∀ v : X N → W g, WordIn B v → Build B (wordS (fun x => f x (v x))) c

def low (g d : ℕ) := Finset.univ.filter (fun S : Finset (Fin g) => S.card ≤ d)

def enumLow (g d : ℕ) : Fin (low g d).card ≃ ↥(low g d) := (low g d).equivFin.symm

def samplePoint (g d : ℕ) (a : Fin (low g d).card) : W g :=
  fun i => if i ∈ (enumLow g d a).val then 1 else 0

def tableS (f : X N → W g → W t) (q : X N → Fin t → W t) (d : ℕ) :=
  ⋃ a : Fin (low g d).card, wordS fun x => quotientMap (q x) (f x (samplePoint g d a))

theorem evalCols {g t} (a : Fin g → W t) (v : W g) (j : Fin t) :
    linGen a v j = ∑ i, a i j * v i := by
  simp [linGen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma q_as_linGen (q : Fin t → W t) (v : W t) :
    quotientMap q v = linGen (fun i j => q j i) v := by
  ext j
  exact (pairing_apply _ _).trans (evalCols (fun i j => q j i) v j).symm

lemma quotientBuild (A : Set (Sig N)) (hc : (fun _ => false) ∈ A)
    (q : X N → Fin t → W t) (v : X N → W t)
    (hq : ∀ i, WordIn A (fun x => q x i)) (hv : WordIn A v) :
    Build A (wordS (fun x => quotientMap (q x) (v x))) (genCost t t) := by
  simp only [q_as_linGen]
  exact produceB A hc _ v (fun i j => hq j i) hv

lemma constWord {n} {A : Set (Sig N)} (hc : ∀ b : Bool, (fun _ => b) ∈ A) (v : W n) :
    WordIn A (fun _ => v) := fun j => hc (z2b (v j))

def sampleBank (f : X N → W g → W t) (d : ℕ) :=
  ⋃ a : Fin (low g d).card, wordS fun x => f x (samplePoint g d a)

lemma sampleBankBuild (A : Set (Sig N)) (f : X N → W g → W t) (c d : ℕ)
    (hc : ∀ b : Bool, (fun _ => b) ∈ A) (ho : Oracle A f c) :
    Build A (sampleBank f d) ((low g d).card*c) :=
  finB _ _ (fun a => ho A le_rfl _ (constWord hc (samplePoint g d a)))

def extCost (g t d : ℕ) := (low g d).card * genCost t t +
  2^20 * (g+t+2)^9 * (low g d).card

theorem extractBuild (A : Set (Sig N)) (f : X N → W g → W t) (q : X N → Fin t → W t)
    (d : ℕ) (hc : ∀ b : Bool, (fun _ => b) ∈ A) (table : sampleBank f d ⊆ A)
    (hq : ∀ i, WordIn A (fun x => q x i)) :
    ∃ (p : X N → Fin g → W g) (l : X N → Fin g → W t),
      Build A (bankS p) (extCost g t d) ∧
      ∀ x, Anf d (f x) → Cert (f x) (q x) (p x) (l x) := by
  let T := tableS f q d
  have H : Build A T ((low g d).card * genCost t t) := by
    apply finB
    intro a
    exact quotientBuild A (hc false) q _ hq (fun j => table (Set.mem_iUnion.mpr ⟨a,⟨j,rfl⟩⟩))
  obtain ⟨C,proj,offset,hfan,hback,hsize,hspec⟩ := Extractor.solve_629 g t d (enumLow g d)
  let samp (i : Fin t) (a : Fin (low g d).card) (x : X N) :=
    z2b (quotientMap (q x) (f x (samplePoint g d a)) i)
  let ls : List (Sig N) := [fun _ => false] ++ (List.ofFn fun i => List.ofFn (samp i)).flatten
  have hls (v : Sig N) (hv : v ∈ ls) : v ∈ A ∪ T := by
    rcases List.mem_append.mp hv with h | h
    · rw [List.mem_singleton.mp h]; exact Or.inl (hc false)
    · obtain ⟨w,hw,hw'⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hw'
      exact Or.inr (Set.mem_iUnion.mpr ⟨a,⟨i,rfl⟩⟩)
  let p (x : X N) (i j : Fin g) := b2z (observed C ls (proj j i).val x)
  let l (x : X N) (i : Fin g) (j : Fin t) := b2z (observed C ls (offset j i).val x)
  refine ⟨p,l,seq2B H (relaxB (circuitBuild _ ls C (Or.inl (hc false)) hls hfan) le_rfl ?_ hsize),?_⟩
  · intro v hv
    obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hv
    right
    exact ⟨(proj j i).val, funext fun x => (z2b_b2z _).symm⟩
  · intro x hx
    have h := hspec (fun z => quotientMap (q x) (f x z)) (anf_project hx _)
    have hbits : ls.map (fun f => f x) =
        [false] ++ (List.ofFn fun i => List.ofFn fun a => samp i a x).flatten := by
      simp [ls, List.map_flatten, List.map_ofFn, Function.comp_def]
    have hp (v : W g) : linGen (p x) v = (fun row => ∑ i : Fin g,
        b2z ((C.wires ([false] ++ (List.ofFn fun j => List.ofFn fun a => samp j a x).flatten)).getD
          (proj row i).val false) * v i) := by
      funext j; simp only [evalCols,p,observed,hbits]
    have hl (v : W g) : linGen (l x) v = (fun row => ∑ i : Fin g,
        b2z ((C.wires ([false] ++ (List.ofFn fun j => List.ofFn fun a => samp j a x).flatten)).getD
          (offset row i).val false) * v i) := by
      funext j; simp only [evalCols,l,observed,hbits]
    unfold Cert
    simp only [hp,hl]
    exact h

def advCost (g t c : ℕ) := c + g*c + g*(t*4) + g*(genCost t t) +
  (elimCost t g t + t*(t*4))

lemma advanceBuild (A : Set (Sig N)) (f : X N → W g → W t) (q : X N → Fin t → W t)
    (p : X N → Fin g → W g) (c : ℕ) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (ho : Oracle A f c) (hq : ∀ i, WordIn A (fun x => q x i)) (hp : ∀ i, WordIn A (fun x => p x i)) :
    Build A (bankS fun x => advance (f x) (q x) (p x)) (advCost g t c) := by
  have h0 := ho A le_rfl (fun _ => 0) (constWord hc 0)
  have hpEval := finB _ _ (fun i => ho A le_rfl (fun x => p x i) (hp i))
  let e (x : X N) (i : Fin g) := f x (p x i)
  let e0 (x : X N) := f x 0
  let B := A ∪ (wordS e0 ∪ bankS e)
  let s (x : X N) := shifts (f x) (p x)
  have hs : Build B (bankS s) (g*(t*4)) := by
    refine finB _ _ (fun i => finSigB _ _ (fun j => ?_))
    have eq (u v : F) : u-v = u+v := by rcases z2_cases u with rfl|rfl <;> rcases z2_cases v with rfl|rfl <;> decide
    simp only [s,shifts,Pi.sub_apply,eq]
    exact plusB (given (Or.inr (Or.inr (bankS_mem (v:=e) i j)))) (given (Or.inr (Or.inl ⟨j,rfl⟩)))
  let B' := B ∪ bankS s
  let M (x : X N) (i : Fin g) := quotientMap (q x) (s x i)
  have hm : Build B' (bankS M) (g * genCost t t) := by
    exact finB _ _ (fun i => quotientBuild _ (Or.inl (Or.inl (hc false))) _ _
      (fun j b => Or.inl (Or.inl (hq j b))) (fun j => Or.inr (bankS_mem i j)))
  have hk := kernelBankB (B' ∪ bankS M) (Or.inl (Or.inl (Or.inl (hc false))))
    (fun x i => pairing (s x i)) q
    (fun i j => by
      simp only [pairing_symm (s _ _) (q _ _)]
      exact Or.inr (bankS_mem (v:=M) j i))
    (fun i j => Or.inl (Or.inl (Or.inl (hq i j))))
  exact widen (seq2B (unionB h0 hpEval) (seq2B hs (seq2B hm hk))) (by unfold advCost; omega)

def chain (f : W g → W t) (n : ℕ) := (Fiber.growSub f)^[n] ⊥

theorem Oracle.mono {A B : Set (Sig N)} {f : X N → W g → W t} {c} (ho : Oracle A f c) (hab : A ⊆ B) :
    Oracle B f c := fun D hd => ho D (hab.trans hd)

theorem chainBuild (A : Set (Sig N)) (f : X N → W g → W t) (c d : ℕ)
    (hc : ∀ b : Bool, (fun _ => b) ∈ A) (ho : Oracle A f c) (table : sampleBank f d ⊆ A) (n : ℕ) :
    ∃ q : X N → Fin t → W t,
      Build A (bankS q) (n*(extCost g t d + advCost g t c)) ∧
      ∀ x, Anf d (f x) → Presents (q x) (chain (f x) n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => units t, ?_, fun _ _ => presents_bot⟩
    rw [Nat.zero_mul]
    apply idleB
    rintro v hv
    obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hv
    exact hc (z2b (units t i j))
  | succ n ih =>
    obtain ⟨q,hq,hpres⟩ := ih
    let B := A ∪ bankS q
    obtain ⟨p,l,hp,hspec⟩ := extractBuild B f q d (fun b => Or.inl (hc b))
      (table.trans Set.subset_union_left) (fun i j => Or.inr (bankS_mem i j))
    let B' := B ∪ bankS p
    have hh := advanceBuild B' f q p c (fun b => Or.inl (Or.inl (hc b)))
      (ho.mono (Set.subset_union_left.trans Set.subset_union_left))
      (fun i j => Or.inl (Or.inr (bankS_mem i j))) (fun i j => Or.inr (bankS_mem i j))
    refine ⟨fun x => advance (f x) (q x) (p x), ?_, fun x hx => ?_⟩
    · simpa only [Nat.succ_mul] using seq2B hq (seq2B hp hh)
    · rw [chain, Function.iterate_succ_apply']
      exact advance_spec (hpres x hx) (hspec x hx)

end Rounds

-- Partition the key space by translation cosets and determine the size of each target fiber.
section Count
variable {N g t d a b : ℕ}

def tailRows (p : Fin g → W g) (a : ℕ) : Fin (g-a) → W g :=
  fun i => extendRows (units g) (firstRows p a) (g-a) (i.natAdd a)

def rep (p : Fin g → W g) (a : ℕ) := linGen (tailRows p a)

lemma rank_W (n : ℕ) : Module.finrank F (W n) = n := by simp [W, F]

lemma linGen_append (v : Fin (a+b) → W g) (x : W a) (y : W b) :
    linGen v (Fin.append x y) =
      linGen (fun i => v (i.castAdd b)) x + linGen (fun i => v (i.natAdd a)) y := by
  change (∑ i, Fin.append x y i • v i) = _ + _
  rw [Fin.sum_univ_add]
  simp [linGen,Fin.append_left,Fin.append_right]

lemma coordPartition (p : Fin g → W g) (ha : Module.finrank F (wordSpan p) = a) :
    ∃ e : (W (g-a) × ↥(wordSpan p)) ≃ W g, ∀ z, e z = rep p a z.1 + z.2.val := by
  have hag : a ≤ g := ha ▸ (Submodule.finrank_le _).trans_eq (rank_W g)
  let b := firstRows p a
  have hb : Module.finrank F (wordSpan b) = a := firstRows_rank p ha.ge
  let all := extendRows (units g) b (g-a)
  have hd : a+(g-a) ≤ Module.finrank F (wordSpan (units g)) := by
    rw [units_span,finrank_top,rank_W]; omega
  have hall : Module.finrank F (wordSpan all) = a+(g-a) := extendRows_rank _ b hb _ hd
  have htop : wordSpan all = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [hall, finrank_top, rank_W]; omega
  let E := basisEquiv b (wordSpan p) ((rank_independent _).mp hb) (firstRows_full p ha)
  let G := LinearEquiv.ofBijective (linGen all) ⟨linGen_injective _ ((rank_independent _).mp hall),
    LinearMap.range_eq_top.mp ((linGen_range _).trans htop)⟩
  let e := (Equiv.prodComm _ _).trans ((Equiv.prodCongr E.symm.toEquiv (Equiv.refl (W (g-a)))).trans
    ((Fin.appendEquiv a (g-a)).trans G.toEquiv))
  refine ⟨e, fun ⟨u,v⟩ => ?_⟩
  change linGen all (Fin.append (E.symm v) u) = _ + _
  rw [linGen_append]
  have hfront : (fun i : Fin a => all (i.castAdd (g-a))) = b := funext (extendRows_original _ _ _)
  rw [hfront]
  have he : linGen b (E.symm v) = v.val := congrArg Subtype.val (E.apply_symm_apply v)
  rw [he]
  exact add_comm _ _

lemma cardV (U : Submodule F (W t)) : Nat.card U = 2^Module.finrank F U := by
  rw [Module.natCard_eq_pow_finrank (K:=F)]
  simp [F]

def branchValue (f : W g → W t) (q : Fin t → W t) (p : Fin g → W g) (y : W t) (a b : ℕ) :=
  ∑ u : W (g-a), if quotientMap q y = quotientMap q (f (rep p a u)) then 2^(a-b) else 0

theorem branch_correct (f : W g → W t) (y : W t) (q : Fin t → W t) (p : Fin g → W g)
    (hq : Presents q (chain f t)) (hp : wordSpan p = Fiber.dirsSub f (chain f t))
    (ha : Module.finrank F (wordSpan p) = a) (hb : Module.finrank F (chain f t) = b) :
    branchValue f q p y a b = Nat.card {z : W g // f z = y} := by
  classical
  let H := chain f t
  let D := wordSpan p
  have hfix : chain f (t+1) = H := (Fiber.main_aux g t f).1
  have hD : Nat.card D = 2^a := (cardV D).trans (by rw [ha])
  have hH : Nat.card H = 2^b := (cardV H).trans (by rw [hb])
  let num (z : W g) := Nat.card {v : W g // v ∈ D ∧ f (z+v) = y}
  have hnum (z : W g) : num z = if quotientMap q y = quotientMap q (f z) then 2^(a-b) else 0 := by
    have hh := (Fiber.main_aux g t f).2 t z y
    change (y - f z ∈ chain f (t+1) →
      Nat.card {v : W g // v ∈ Fiber.dirsSub f H ∧ f (z+v) = y} * Nat.card (chain f (t+1)) =
        Nat.card (Fiber.dirsSub f H)) ∧
      (y - f z ∉ chain f (t+1) → Nat.card {v : W g // v ∈ Fiber.dirsSub f H ∧ f (z+v) = y} = 0) at hh
    rw [hfix,← hp] at hh
    change (y - f z ∈ H → num z * Nat.card H = Nat.card D) ∧ (y - f z ∉ H → num z = 0) at hh
    have he : y - f z ∈ H ↔ quotientMap q y = quotientMap q (f z) := by
      rw [show H = _ from (ker_quotient hq).symm, LinearMap.mem_ker, map_sub, sub_eq_zero]
    split_ifs with h
    · have hx := hh.1 (he.mpr h)
      rw [hH,hD] at hx
      have hn : 0 < num z := by
        by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hx; exact (Nat.two_pow_pos a).ne' hx.symm
      have hle : 2^b ≤ (2:ℕ)^a := hx ▸ Nat.le_mul_of_pos_left _ hn
      have hba : b ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos b)
      rw [hx,← pow_add, Nat.sub_add_cancel hba]
    · exact hh.2 (fun hh => h (he.mp hh))
  obtain ⟨e,he⟩ := coordPartition p ha
  let E : {v : W (g-a) × D // f (rep p a v.1 + v.2.val) = y} ≃ {z : W g // f z = y} :=
    e.subtypeEquiv (fun z => by rw [he])
  rw [← Nat.card_congr E]
  let S := Equiv.subtypeProdEquivSigmaSubtype (fun (u : W (g-a)) (v : D) => f (rep p a u + v.val) = y)
  rw [Nat.card_congr S, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro u _
  change (if _ then _ else _) = _
  rw [← hnum]
  let E' : {v : D // f (rep p a u + v.val) = y} ≃
      {v : W g // v ∈ D ∧ f (rep p a u + v) = y} :=
    { toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
      invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr E').symm.trans Nat.card_eq_fintype_card

end Count

-- Construct the complement basis, evaluate representatives and add their fiber counts.
section CompileCount
variable {N g t s k n m : ℕ}

lemma growBound {n m k s : ℕ} (hn : n ≤ s) (hm : m ≤ s) (hk : k ≤ s) :
    growPickCost n m k ≤ growPickCost s s s := by
  unfold growPickCost rankCost elimCost genCost
  gcongr

lemma rankBound {n k s : ℕ} (hn : n ≤ s) (hk : k ≤ s) : rankCost n k ≤ rankCost s s := by
  unfold rankCost elimCost; gcongr

lemma genBound {n k s : ℕ} (hn : n ≤ s) (hk : k ≤ s) : genCost n k ≤ genCost s s := by
  unfold genCost; gcongr

def basisCost (s : ℕ) := s * growPickCost s s s

lemma firstRowsBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (v : X N → Fin m → W k) (hv : ∀ i, WordIn A (fun x => v x i))
    (a : ℕ) (ha : a ≤ s) (hm : m ≤ s) (hk : k ≤ s) :
    Build A (bankS fun x => firstRows (v x) a) (basisCost s) := by
  have h := extendRowsB A hc (fun _ => (Fin.elim0 : Fin 0 → W k)) v
    (by intro f hf; obtain ⟨i,_⟩ := Set.mem_iUnion.mp hf; exact i.elim0) hv a
    (growPickCost s s s) (fun i hi => growBound (by omega) hm hk)
  refine relaxB h le_rfl ?_ (Nat.mul_le_mul_right _ ha)
  intro f hf
  obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hf
  exact Or.inr (bankS_mem ((finCongr (Nat.zero_add a)).symm i) j)

lemma tailRowsBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (p : X N → Fin g → W g) (hp : ∀ i, WordIn A (fun x => p x i))
    (a : ℕ) (hag : a ≤ g) (hg : g ≤ s) :
    Build A (bankS fun x => tailRows (p x) a) (basisCost s + basisCost s) := by
  let B (x : X N) := firstRows (p x) a
  have h1 := firstRowsBuild A hc p hp a (hag.trans hg) hg hg
  have h2 := extendRowsB (A ∪ bankS B) (fun b => Or.inl (hc b)) B (fun _ => units g)
    Set.subset_union_right (fun i j => Or.inl (hc (z2b (units g i j)))) (g-a) (growPickCost s s s)
    (fun i hi => growBound (by omega) hg hg)
  apply seq2B h1
  refine relaxB h2 le_rfl ?_ (Nat.mul_le_mul_right _ (by omega : g-a ≤ s))
  intro f hf
  obtain ⟨i,j,rfl⟩ := Set.mem_iUnion.mp hf
  exact Or.inr (bankS_mem (i.natAdd a) j)

lemma eqWordBuild (A : Set (Sig N)) (hc : (fun _ => true) ∈ A) (u v : X N → W t)
    (hu : WordIn A u) (hv : WordIn A v) :
    Single A (fun x => decide (u x = v x)) (t*5+t) := by
  let f (i : Fin t) (x : X N) := decide (u x i = v x i)
  have H := allFinCost f (c:=5) (fun i => eqFB (given (hu i)) (given (hv i))) hc
  have he (x : X N) : (List.finRange t).all (fun i => f i x) = decide (u x = v x) := by
    apply Bool.eq_iff_iff.mpr
    simp [f,funext_iff]
  simpa only [he] using H

def hitPrice (s c : ℕ) := genCost s s + c + (genCost s s + genCost s s) + (s*5+s)

lemma hitBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (f : X N → W g → W t) (c : ℕ) (ho : Oracle A f c)
    (q : X N → Fin t → W t) (hq : ∀ i, WordIn A (fun x => q x i))
    (p : X N → Fin g → W g) (a : ℕ) (htail : ∀ i, WordIn A (fun x => tailRows (p x) a i))
    (tar : X N → W t) (hy : WordIn A tar) (u : W (g-a)) (hg : g ≤ s) (ht : t ≤ s) :
    Single A (fun x => decide (quotientMap (q x) (tar x) = quotientMap (q x) (f x (rep (p x) a u))))
      (hitPrice s c) := by
  let z (x : X N) := rep (p x) a u
  have H1 := produceB A (hc false) (fun x => tailRows (p x) a) (fun _ => u) htail (constWord hc u)
  let B := A ∪ wordS z
  have H2 := ho B Set.subset_union_left z leading
  let B' := B ∪ wordS (fun x => f x (z x))
  have H3 := unionB (quotientBuild B' (Or.inl (Or.inl (hc false))) q tar
    (fun i j => Or.inl (Or.inl (hq i j))) (fun i => Or.inl (Or.inl (hy i))))
    (quotientBuild B' (Or.inl (Or.inl (hc false))) q (fun x => f x (z x))
      (fun i j => Or.inl (Or.inl (hq i j))) leading)
  have H4 := eqWordBuild (B' ∪ (wordS (fun x => quotientMap (q x) (tar x)) ∪ wordS (fun x => quotientMap (q x) (f x (z x))))) (Or.inl (Or.inl (Or.inl (hc true))))
    (fun x => quotientMap (q x) (tar x)) (fun x => quotientMap (q x) (f x (z x)))
    (fun j => Or.inr (Or.inl ⟨j,rfl⟩)) (fun j => Or.inr (Or.inr ⟨j,rfl⟩))
  apply widen (seq2B H1 (seq2B H2 (seq2B H3 H4)))
  unfold hitPrice
  have hG := genBound hg (Nat.sub_le g a |>.trans hg)
  have hT := genBound ht ht
  omega

lemma sumList_ofFn {n : ℕ} (v : Fin n → X N → ℕ) (x : X N) :
    sumListVal (List.ofFn v) x = ∑ i, v i x := by
  induction n with
  | zero => simp [sumListVal]
  | succ n ih =>
    rw [List.ofFn_succ, sumListVal, Fin.sum_univ_succ]
    exact congrArg (v 0 x + ·) (ih _)

lemma sumTerms {I : Type} [Fintype I] (A : Set (Sig N)) (hc : (fun _ => false) ∈ A)
    (w : ℕ) (v : I → X N → ℕ) (hv : ∀ i j, bitsOf w (v i) j ∈ A) :
    Build A (Set.range (bitsOf w (fun x => ∑ i, v i x))) (Fintype.card I*(9*w)) := by
  let e := (Fintype.equivFin I).symm
  let ls := List.ofFn (fun i => v (e i))
  have H := sumListB w hc ls (by intro F hF j; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hF; exact hv _ _)
  have he : sumListVal ls = (fun x => ∑ i, v i x) := by
    funext x
    rw [sumList_ofFn]
    exact e.sum_comp (fun i => v i x)
  simpa [ls,he] using H

def branchPrice (s c E : ℕ) := (basisCost s + basisCost s) + E*(hitPrice s c + 9*s)

theorem branchBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (f : X N → W g → W t) (c : ℕ) (ho : Oracle A f c)
    (q : X N → Fin t → W t) (hq : ∀ i, WordIn A (fun x => q x i))
    (p : X N → Fin g → W g) (hp : ∀ i, WordIn A (fun x => p x i))
    (y : X N → W t) (hy : WordIn A y) (a b w : ℕ) (hag : a ≤ g)
    (hg : g ≤ s) (ht : t ≤ s) (hw : w ≤ s) (E : ℕ) (hE : 2^(g-a) ≤ E) :
    Build A (Set.range (bitsOf w fun x => branchValue (f x) (q x) (p x) (y x) a b)) (branchPrice s c E) := by
  classical
  let B := A ∪ bankS fun x => tailRows (p x) a
  have H1 := tailRowsBuild A hc p hp a hag hg
  let I := W (g-a)
  let e := (Fintype.equivFin I).symm
  let hit (u : I) (x : X N) := decide (quotientMap (q x) (y x) = quotientMap (q x) (f x (rep (p x) a u)))
  have H2 : Build B (Set.range (fun i => hit (e i))) (Fintype.card I * hitPrice s c) := by
    refine finSigB _ _ (fun i => ?_)
    exact hitBuild B (fun b => Or.inl (hc b)) _ _ (ho.mono Set.subset_union_left) q (fun i j => Or.inl (hq i j))
      p a (fun i j => Or.inr (bankS_mem i j)) y (fun j => Or.inl (hy j)) (e i) hg ht
  let B' := B ∪ Set.range (fun i => hit (e i))
  let term (u : I) (x : X N) := if hit u x then 2^(a-b) else 0
  have H3 := sumTerms B' (Or.inl (Or.inl (hc false))) w term (by
    intro u j
    by_cases hpow : (2^(a-b) : ℕ).testBit j.val = true
    · have he : bitsOf w (term u) j = hit u := by
        funext x; cases hb : hit u x <;> simp [bitsOf,term,hb,hpow]
      rw [he]
      exact Or.inr ⟨e.symm u,by simp⟩
    · have he : bitsOf w (term u) j = fun _ => false := by
        funext x; cases hb : hit u x <;> simp_all [bitsOf,term]
      rw [he]; exact Or.inl (Or.inl (hc false)))
  have he : (fun x => ∑ u, term u x) = fun x => branchValue (f x) (q x) (p x) (y x) a b := by
    funext x; simp [branchValue,term,hit,I]
  rw [he] at H3
  have hcard : Fintype.card I = 2^(g-a) := by simp [I,W,F]
  refine widen (seq2B H1 (seq2B H2 H3)) ?_
  unfold branchPrice
  rw [hcard,Nat.mul_add]
  gcongr

end CompileCount

-- Select the answer for the detected input and output dimensions.
section Select
variable {g t s N : ℕ}

lemma zb_true (p : Prop) : ZB p = true ↔ p := @decide_eq_true_iff p (Classical.propDecidable p)

def kerRows (q : Fin t → W t) : Fin t → W t := kernelBank (fun i => pairing (q i)) (units t)

lemma kerRows_span (q : Fin t → W t) : wordSpan (kerRows q) = (quotientMap q).ker := by
  ext v
  rw [kerRows,kernelBank_spec,units_span]
  simp only [Submodule.mem_top,true_and]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

lemma kerRowsBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (q : X N → Fin t → W t) (hq : ∀ i, WordIn A (fun x => q x i)) :
    Build A (bankS fun x => kerRows (q x)) (elimCost t t t + t*(t*4)) := by
  refine kernelBankB A (hc false) _ _ ?_ (fun i => constWord hc (units t i))
  intro i j
  simpa [pairing_apply, units, Pi.single_apply] using hq j i

lemma existsFinBuild {n c} (A : Set (Sig N)) (hc : (fun _ => false) ∈ A)
    (v : Fin n → X N → Prop) (hv : ∀ i, Single A (fun x => ZB (v i x)) c) :
    Single A (fun x => ZB (∃ i, v i x)) (n*c+n) := by
  have hh := orFinCost _ hv hc
  have eq (x : X N) : (List.finRange n).any (fun i => ZB (v i x)) = ZB (∃ i, v i x) := by
    apply Bool.eq_iff_iff.mpr
    simp [ZB]
  simpa only [eq] using hh

def flagP (p : Fin g → W g) (h : ℕ) := h ≤ Module.finrank F (wordSpan p)

lemma flagBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (p : X N → Fin g → W g) (hp : ∀ i, WordIn A (fun x => p x i)) (h : ℕ) :
    Single A (fun x => ZB (flagP (p x) h)) ((g+1)*rankCost g g+(g+1)) := by
  let v (i : Fin (g+1)) (x : X N) := h ≤ i.val ∧ Module.finrank F (wordSpan (p x)) = i.val
  have H := existsFinBuild A (hc false) v (c:=rankCost g g) (by
    intro i
    by_cases hi : h ≤ i.val
    · have eq : (fun x => ZB (v i x)) = (fun x => ZB (Module.finrank F (familySpan (p x)) = i.val)) := by
        funext x; apply Bool.eq_iff_iff.mpr; simp only [zb_true,v,hi,true_and]; rfl
      rw [eq]; exact finRankEqB A hc p hp i.val
    · simp only [v,hi,false_and,ZB,decide_false]
      exact widen (given (hc false)) (Nat.zero_le _))
  have he (x : X N) : (∃ i, v i x) ↔ flagP (p x) h := by
    constructor
    · rintro ⟨i,h1,h2⟩
      exact h1.trans_eq h2.symm
    · intro hx
      have hb := (Submodule.finrank_le (wordSpan (p x))).trans_eq (rank_W g)
      exact ⟨⟨_,Nat.lt_succ_of_le hb⟩,hx,rfl⟩
  simpa only [he] using H

def choiceP (f : W g → W t) (q : Fin t → W t) (p : Fin g → W g) (y : W t) (h o : ℕ) :=
  ∃ i : Fin (g-h+1), ∃ j : Fin (t+1),
    (Module.finrank F (wordSpan p) = h+i.val ∧ Module.finrank F (wordSpan (kerRows q)) = j.val) ∧
      (branchValue f q p y (h+i.val) j.val).testBit o = true

def onePrice (s c E : ℕ) := (rankCost s s + rankCost s s + 1) + branchPrice s c E + 1
def choicePrice (s c E : ℕ) := s * (s * onePrice s c E + s) + s

theorem choiceBuild (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (f : X N → W g → W t) (c : ℕ) (ho : Oracle A f c)
    (q : X N → Fin t → W t) (hq : ∀ i, WordIn A (fun x => q x i))
    (hker : ∀ i, WordIn A (fun x => kerRows (q x) i))
    (p : X N → Fin g → W g) (hp : ∀ i, WordIn A (fun x => p x i))
    (y : X N → W t) (hy : WordIn A y) (w h : ℕ) (hh : h ≤ g)
    (hg : g+1 ≤ s) (ht : t+1 ≤ s) (hw : w ≤ s) (o : Fin w) :
    Single A (fun x => ZB (choiceP (f x) (q x) (p x) (y x) h o.val)) (choicePrice s c (2^(g-h))) := by
  let r (i : Fin (g-h+1)) (j : Fin (t+1)) (x : X N) :=
    (Module.finrank F (wordSpan (p x)) = h+i.val ∧ Module.finrank F (wordSpan (kerRows (q x))) = j.val) ∧
      (branchValue (f x) (q x) (p x) (y x) (h+i.val) j.val).testBit o.val = true
  have H (i : Fin (g-h+1)) (j : Fin (t+1)) :
      Single A (fun x => ZB (r i j x)) (onePrice s c (2^(g-h))) := by
    have ha : h+i.val ≤ g := by have := i.isLt; omega
    have hR := bothB (finRankEqB A hc p hp (h+i.val)) (finRankEqB A hc _ hker j.val)
    have hB := branchBuild A hc f c ho q hq p hp y hy (h+i.val) j.val w ha (by omega : g ≤ s)
      (by omega : t ≤ s) hw (2^(g-h)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hBit := relaxB hB le_rfl (Set.singleton_subset_iff.mpr (Or.inr ⟨o,rfl⟩)) le_rfl
    have hres := bothB hR hBit
    have he : (fun x => ZB (r i j x)) = _ := funext fun x => (show
      ZB (r i j x) = ((ZB (Module.finrank F (familySpan (p x)) = h+i.val) &&
        ZB (Module.finrank F (familySpan (kerRows (q x))) = j.val)) &&
          bitsOf w (fun x => branchValue (f x) (q x) (p x) (y x) (h+i.val) j.val) o x) by
        apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true,zb_true]; rfl)
    rw [he]
    refine widen hres ?_
    unfold onePrice
    have h1 := rankBound (by omega : g ≤ s) (by omega : g ≤ s)
    have h2 := rankBound (by omega : t ≤ s) (by omega : t ≤ s)
    omega
  have H' := existsFinBuild A (hc false) (fun i x => ∃ j, r i j x)
    (fun i => existsFinBuild A (hc false) (r i) (H i))
  refine widen H' ?_
  unfold choicePrice
  have hgs : g-h+1 ≤ s := by omega
  gcongr

lemma choice_spec (f : W g → W t) (q : Fin t → W t) (p : Fin g → W g) (y : W t) (h o : ℕ)
    (hq : Presents q (chain f t)) (hp : wordSpan p = Fiber.dirsSub f (chain f t))
    (hflag : flagP p h) : ZB (choiceP f q p y h o) = (Nat.card {z : W g // f z = y}).testBit o := by
  let a := Module.finrank F (wordSpan p)
  let b := Module.finrank F (chain f t)
  have ha : a ≤ g := (Submodule.finrank_le _).trans_eq (rank_W g)
  have hb : b ≤ t := (Submodule.finrank_le _).trans_eq (rank_W t)
  have hh : h ≤ a := hflag
  have hker : wordSpan (kerRows q) = chain f t := (kerRows_span q).trans (ker_quotient hq)
  have hcount := branch_correct f y q p hq hp (a:=a) (b:=b) rfl rfl
  apply Bool.eq_iff_iff.mpr
  rw [zb_true]
  unfold choiceP
  rw [hker]
  constructor
  · rintro ⟨i,j,⟨hi,hj⟩,hv⟩
    rwa [← hi,← hj,hcount] at hv
  · intro hv
    refine ⟨⟨a-h,by omega⟩,⟨b,by omega⟩,⟨by change a = h+(a-h); omega,rfl⟩,?_⟩
    change (branchValue f q p y (h+(a-h)) b).testBit o = true
    rwa [show h+(a-h) = a by omega,hcount]

end Select

-- Implement the cyclic observation oracle and transport the count to the generator span.
section Physical
variable {k m t r g s N : ℕ}

def physical (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool) (time : Fin t → Fin (r+1))
    (z : Fields (k:=k) (m:=m) (r:=r) (t:=t)) (w : W k) (j : Fin t) :=
  run hk (col j) (nm z (col j)) (ctAt z (col j)) w (traceOf time j) (site j)

def measured (g : ℕ) (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (z : Fields (k:=k) (m:=m) (r:=r) (t:=t)) (a : W g) :=
  physical hk site col time z (bg z + linGen (firstRows (gg z) g) a)

def physicalCost (s : ℕ) := genCost s s + (s*4 + s*(s*4+s*(s*60)))

lemma measuredOracle (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (A : Set (Sig (InputN k m t r)))
    (hA : startSet _ ⊆ A) (hrows : ∀ i, WordIn A (fun x => firstRows (gg (raw x)) g i))
    (hks : k ≤ s) (hgs : g ≤ s) (hts : t ≤ s) (hrs : r ≤ s) :
    Oracle A (fun x => measured g hk site col time (raw x)) (physicalCost s) := by
  intro B hAB v hv
  let z (x : X (InputN k m t r)) := raw x
  let rows (x : X (InputN k m t r)) := firstRows (gg (z x)) g
  let w (x : X (InputN k m t r)) := linGen (rows x) (v x)
  have hb : startSet _ ⊆ B := hA.trans hAB
  have H1 := produceB B (hb (constants0 false)) rows v (fun i j => hAB (hrows i j)) hv
  let B' := B ∪ wordS w
  let key (x : X (InputN k m t r)) := bg (z x) + w x
  have H2 : Build B' (wordS key) (k*4) :=
    finSigB _ _ (fun i => plusB (given (Or.inl (hb (field0 (sBase i))))) (given (leading i)))
  let D := B' ∪ wordS key
  have hD : startSet _ ⊆ D := fun _ hh => Or.inl (Or.inl (hb hh))
  have H3 : Build D (wordS (fun x => measured g hk site col time (z x) (v x))) (t*(k*4+r*(k*60))) := by
    refine finSigB _ _ (fun j => ?_)
    let b := col j
    have H := runBuild hk b (fun x => nm (z x) b) key (fun x => ctAt (z x) b) D
      (fun b => hD (constants0 b)) (fun i => hD (field0 (sName b i))) leading
      (fun i j => hD (field0 (sCT b i j))) (traceOf time j)
    refine relaxB H le_rfl (Set.singleton_subset_iff.mpr (Or.inr ⟨site j,rfl⟩)) ?_
    have hn : (traceOf time j).length ≤ r := by simp [traceOf]
    gcongr
  apply widen (seq2B H1 (seq2B H2 H3))
  unfold physicalCost
  have hgc := genBound hks hgs
  gcongr

def realDirs {V : Type} [AddCommGroup V] (f : V → W t) (H : Submodule F (W t)) :=
  {v : V | ∀ x, (f (x+v)-f x)-(f v-f 0) ∈ H}

def realGrow {V : Type} [AddCommGroup V] (f : V → W t) (H : Submodule F (W t)) :=
  H ⊔ Submodule.span F ((fun v => f v - f 0) '' realDirs f H)

lemma pull_dirs {V : Type} [AddCommGroup V] [Module F V] (f : V → W t)
    (e : W g ≃ₗ[F] V) (H : Submodule F (W t)) (u : W g) :
    u ∈ Fiber.dirsSub (fun x => f (e x)) H ↔ e u ∈ realDirs f H := by
  change (∀ x, (f (e (x+u))-f (e x))-(f (e u)-f (e 0)) ∈ H) ↔
    ∀ x, (f (x+e u)-f x)-(f (e u)-f 0) ∈ H
  simp only [map_add,map_zero]
  exact (e.surjective.forall (p:=fun x => (f (x+e u)-f x)-(f (e u)-f 0) ∈ H)).symm

lemma pull_chain {V : Type} [AddCommGroup V] [Module F V] (f : V → W t)
    (e : W g ≃ₗ[F] V) (n : ℕ) :
    chain (fun u => f (e u)) n = ((realGrow f)^[n]) ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,Function.iterate_succ_apply',Function.iterate_succ_apply']
    change Fiber.growSub _ (chain _ n) = _
    rw [ih]
    let H := ((realGrow f)^[n]) ⊥
    unfold Fiber.growSub realGrow
    apply congrArg (H ⊔ ·)
    apply congrArg (Submodule.span F)
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨e u,(pull_dirs f e H u).mp hu,by simp only [map_zero]⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,rfl⟩ := e.surjective v
      exact ⟨u,(pull_dirs f e H u).mpr hv,by simp only [map_zero]⟩

lemma pull_cards {V : Type} [AddCommGroup V] [Module F V] (f : V → W t) (e : W g ≃ₗ[F] V) (y : W t) :
    Nat.card (Fiber.dirsSub (fun x => f (e x)) (chain (fun x => f (e x)) t)) =
      Nat.card ↥(realDirs f ((realGrow f)^[t] ⊥)) ∧
    Nat.card {u : W g // f (e u) = y} = Nat.card {v : V // f v = y} := by
  rw [pull_chain]
  refine ⟨Nat.card_congr (e.toEquiv.subtypeEquiv ?_), Nat.card_congr (e.toEquiv.subtypeEquiv (fun _ => Iff.rfl))⟩
  exact pull_dirs f e _

lemma raw_degree (v : Fin m → W k) (base : W k) (obs : W k → W t)
    (hr : Module.finrank F (wordSpan v) = g) (d : ℕ) (hd : Anf d (fun x => obs (base + linGen v x))) :
    Anf d (fun x => obs (base + linGen (firstRows v g) x)) := by
  obtain ⟨e,he⟩ := firstRows_from v hr.ge
  have hrows : firstRows v g = v ∘ e := funext he
  have hres := anf_restrict hd e
  simpa only [pad_linGen, hrows] using hres

end Physical

-- Compose the circuits and bound the total number of gates.
section Solve
open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (FanInTwo)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)
variable {k m t r g N s : ℕ}

def storedCost (g t d h w s c : ℕ) :=
  t*(extCost g t d + advCost g t c) + (extCost g t d + ((elimCost t t t + t*(t*4)) +
  (((g+1)*rankCost g g+(g+1)) + w*choicePrice s c (2^(g-h)))))

theorem solveStored (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (f : X N → W g → W t) (c : ℕ) (ho : Oracle A f c)
    (y : X N → W t) (hy : WordIn A y) (d h w : ℕ) (hh : h ≤ g) (table : sampleBank f d ⊆ A)
    (hg : g+1 ≤ s) (ht : t+1 ≤ s) (hw : w ≤ s) :
    ∃ (flag : Sig N) (out : Fin w → Sig N),
      Build A ({flag} ∪ Set.range out) (storedCost g t d h w s c) ∧
      ∀ x, Anf d (f x) →
        (flag x = true ↔ 2^h ≤ Nat.card (Fiber.dirsSub (f x) (chain (f x) t))) ∧
        (flag x = true → ∀ i, out i x = (Nat.card {u : W g // f x u = y x}).testBit i.val) := by
  obtain ⟨q,hq,hpres⟩ := chainBuild A f c d hc ho table t
  let B := A ∪ bankS q
  obtain ⟨p,l,hp,hspec⟩ := extractBuild B f q d (fun b => Or.inl (hc b))
    (table.trans Set.subset_union_left) (fun i j => Or.inr (bankS_mem i j))
  let B' := B ∪ bankS p
  have hker := kerRowsBuild B' (fun b => Or.inl (Or.inl (hc b))) q (fun i j => Or.inl (Or.inr (bankS_mem i j)))
  let D := B' ∪ bankS fun x => kerRows (q x)
  have ha : A ⊆ D := fun _ h => Or.inl (Or.inl (Or.inl h))
  have hd (b : Bool) : (fun _ => b) ∈ D := ha (hc b)
  have hbp (i : Fin g) : WordIn D (fun x => p x i) := fun j => Or.inl (Or.inr (bankS_mem i j))
  let fl (x : X N) := ZB (flagP (p x) h)
  let out (i : Fin w) (x : X N) := ZB (choiceP (f x) (q x) (p x) (y x) h i.val)
  have Hf := flagBuild D hd p hbp h
  have Hout := finSigB out _ (fun i => choiceBuild D hd f c (ho.mono ha) q
    (fun i j => Or.inl (Or.inl (Or.inr (bankS_mem i j)))) (fun i j => Or.inr (bankS_mem i j))
    p hbp y (fun j => ha (hy j)) w h hh hg ht hw i)
  refine ⟨fl,out,seq2B hq (seq2B hp (seq2B hker (unionB Hf Hout))),fun x hx => ?_⟩
  have he := extracted_span (hpres x hx) (hspec x hx)
  have hfl : fl x = true ↔ flagP (p x) h := zb_true _
  refine ⟨?_,fun hfl' i => choice_spec _ _ _ _ _ _ (hpres x hx) he (hfl.mp hfl')⟩
  rw [hfl,← he,cardV,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  rfl

def solveCost (g t d h w s c : ℕ) := (low g d).card*c + storedCost g t d h w s c

theorem solveAbstract (A : Set (Sig N)) (hc : ∀ b : Bool, (fun _ => b) ∈ A)
    (f : X N → W g → W t) (c : ℕ) (ho : Oracle A f c)
    (y : X N → W t) (hy : WordIn A y) (d h w : ℕ) (hh : h ≤ g)
    (hg : g+1 ≤ s) (ht : t+1 ≤ s) (hw : w ≤ s) :
    ∃ (flag : Sig N) (out : Fin w → Sig N),
      Build A ({flag} ∪ Set.range out) (solveCost g t d h w s c) ∧
      ∀ x, Anf d (f x) →
        (flag x = true ↔ 2^h ≤ Nat.card (Fiber.dirsSub (f x) (chain (f x) t))) ∧
        (flag x = true → ∀ i, out i x = (Nat.card {u : W g // f x u = y x}).testBit i.val) := by
  let T := sampleBank f d
  have hT := sampleBankBuild A f c d hc ho
  obtain ⟨fl,out,hB,hspec⟩ := solveStored (A ∪ T) (fun b => Or.inl (hc b)) f c
    (ho.mono Set.subset_union_left) y (fun j => Or.inl (hy j))
    d h w hh Set.subset_union_right hg ht hw
  exact ⟨fl,out,seq2B hT hB,hspec⟩

def sizeMajorant (s L E : ℕ) :=
  let c := physicalCost s
  let ex := L*genCost s s + 2^20*(s+s+2)^9*L
  2 + (basisCost s + (L*c + (s*(ex + advCost s s c) + (ex + ((elimCost s s s + s*(s*4)) +
    ((s*rankCost s s+s) + s*choicePrice s c E))))))

lemma majorizes {g t d h w s : ℕ} (hg : g+1 ≤ s) (ht : t+1 ≤ s) (hw : w ≤ s) :
    2 + (basisCost s + solveCost g t d h w s (physicalCost s)) ≤
      sizeMajorant s (low g d).card (2^(g-h)) := by
  have hg' : g ≤ s := by omega
  have ht' : t ≤ s := by omega
  unfold sizeMajorant solveCost storedCost extCost advCost rankCost elimCost genCost
  dsimp only
  gcongr

set_option maxHeartbeats 3000000 in
lemma majorant_bound {s E : ℕ} (L : ℕ) (hs : 0 < s) (he : 0 < E) :
    sizeMajorant s L E ≤ 2^44*s^14*(L+E) := by
  cases s with
  | zero => omega
  | succ s =>
    cases E with
    | zero => omega
    | succ e =>
      unfold sizeMajorant choicePrice onePrice branchPrice hitPrice physicalCost basisCost
        advCost growPickCost rankCost elimCost genCost
      dsimp only
      ring_nf
      omega

def scale (k m t r : ℕ) := k+m+t+r+3

theorem solveRaw (hk : 0 < k) (site : Fin t → Fin k) (col : Fin t → Bool)
    (time : Fin t → Fin (r+1)) (g h d : ℕ) (hh : h ≤ g) (hg : g ≤ min k m) :
    ∃ (C : Circuit) (flag : Fin (InputN k m t r+C.size)) (out : Fin (k+1) → Fin (InputN k m t r+C.size)),
      FanInTwo C ∧ ReadsBack (InputN k m t r) C ∧
      C.size ≤ 2^44*(scale k m t r)^14*((low g d).card+2^(g-h)) ∧
      ∀ x : X (InputN k m t r),
        let f := measured g hk site col time (raw x)
        Anf d f →
        ((C.wires (List.ofFn x)).getD flag.val false = true ↔ 2^h ≤ Nat.card (Fiber.dirsSub f (chain f t))) ∧
        ((C.wires (List.ofFn x)).getD flag.val false = true → ∀ i, (C.wires (List.ofFn x)).getD (out i).val false =
          (Nat.card {u : W g // f u = tarAt (raw x)}).testBit i.val) := by
  let N := InputN k m t r
  let s := scale k m t r
  let A := startSet N
  let v (x : X N) := gg (raw x)
  let rows (x : X N) := firstRows (v x) g
  let B := A ∪ bankS rows
  have hgk := le_trans hg (Nat.min_le_left _ _)
  have hs : g+1 ≤ s ∧ k+1 ≤ s ∧ m ≤ s ∧ t+1 ≤ s ∧ r ≤ s := by dsimp [s,scale]; omega
  obtain ⟨hgs,hks,hms,hts,hrs⟩ := hs
  have H1 := firstRowsBuild A constants0 v (fun i j => field0 (sGen i j)) g (by omega : g ≤ s) hms (by omega : k ≤ s)
  have ho := measuredOracle hk site col time B Set.subset_union_left (fun i j => Or.inr (bankS_mem (v:=rows) i j))
    (by omega : k ≤ s) (by omega : g ≤ s) (by omega : t ≤ s) hrs
  obtain ⟨fl,os,hb,hval⟩ := solveAbstract B (fun b => Or.inl (constants0 b)) _ _ ho
    (fun x => tarAt (raw x)) (fun j => Or.inl (field0 (sTar j))) d h (k+1) hh hgs hts hks
  let outs (i : Fin (k+2)) : Sig N := Fin.lastCases fl os i
  have H := relaxB (seq2B H1 hb) le_rfl (B':=Set.range outs) (by
    rintro _ ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr (Or.inl (by simp [outs]))
    | cast i => exact Or.inr (Or.inr ⟨i,by simp [outs]⟩)) le_rfl
  have Hc := unionB (constB (A:=wires0 N) false) (constB (A:=wires0 N) true)
  obtain ⟨n,hn,hwires⟩ := (seq2B Hc H).run (startSched N) le_rfl
  obtain ⟨C,idx,hfan,hback,hsize,hw⟩ := finishFinBits hwires outs (fun i => Or.inr ⟨i,rfl⟩)
  refine ⟨C,idx (Fin.last (k+1)),fun i => idx i.castSucc,hfan,hback,?_,?_⟩
  · rw [hsize,Nat.zero_add]
    exact hn.trans ((majorizes hgs hts hks).trans (majorant_bound _ (by omega) (Nat.two_pow_pos _)))
  · intro x f hf
    have h := hval x hf
    have hf' : (C.wires (List.ofFn x)).getD (idx (Fin.last (k+1))).val false = fl x := by
      simpa [outs] using hw (Fin.last (k+1)) x
    rw [hf']
    exact ⟨h.1,fun htrue i => (by simpa [outs] using hw i.castSucc x : _ = os i x).trans (h.2 htrue i)⟩

end Solve

end Body

end PEqualNP.Outside.L_meta_131467

open PEqualNP.Outside.L_meta_131467 in
theorem PEqualNP.Outside.L_meta_131467 :
∀ (k m t r g h d : ℕ) (hk : 0 < k), h ≤ g → g ≤ min k m →
  let F := ZMod 2
  let Y := Fin t → F
  let low := Finset.univ.filter (fun S : Finset (Fin g) => S.card ≤ d)
  let W := Fin k → ZMod 2
  let ix := fun index : ℕ => (⟨index % k, Nat.mod_lt _ hk⟩ : Fin k)
  let shift := fun (inputPos : Fin k) (s : ℕ) => ix (inputPos.val+k-s % k)
  let rot := fun (s : ℕ) (word : W) (pos : Fin k) => word (shift pos s)
  ∀ (site : Fin t → Fin k)
    (column : Fin t → Bool) (time : Fin t → Fin (r+1)),
    let delay := fun (b : Bool) => if b then 2 else 1
    let start := fun (b : Bool) => if b then 3 else 1
    let feed := fun (b : Bool) (i : ℕ) => if b then 3*(i+1)+1 else 2*i
    let inputs := (m+3+2*r)*k+t
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (flag : Fin (inputs+C.size))
        (out : Fin (k+1) → Fin (inputs+C.size)),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 2^44 * (k+m+t+r+3)^14 * (low.card + 2^(g-h)) ∧
      ∀ (base : W) (gen : Fin m → W) (u v : W) (cr cc : Fin r → W) (target : Y),
        let D := Submodule.span F (Set.range gen)
        let raw := fun a : Fin m → F => base + ∑ i : Fin m, a i • gen i
        let run := fun (b : Bool) (w : W) (n : ℕ) =>
          ((List.finRange r).take n).foldl (fun z tick =>
            let mix := fun midPos : Fin k =>
              z midPos + z (ix (midPos.val+delay b)) + z (shift midPos (delay b))
            fun j : Fin k =>
              mix j + (1+mix (ix (j.val+1)))*mix (ix (j.val+2)) +
              rot (feed b tick.val) w j + (if b then cc tick else cr tick) j)
            (rot (start b) w + (if b then v else u))
        let pack := fun inputWord : W => List.ofFn (fun bit : Fin k => decide (inputWord bit ≠ 0))
        let bits := pack base ++ (List.ofFn (fun gi => pack (gen gi))).flatten ++
          pack u ++ pack v ++ (List.ofFn (fun ri => pack (cr ri))).flatten ++
          (List.ofFn (fun ci => pack (cc ci))).flatten ++ List.ofFn (fun obsIdx => decide (target obsIdx ≠ 0))
        let probe := fun (word : W) (obsIdx : Fin t) =>
          run (column obsIdx) word (time obsIdx).val (site obsIdx)
        let eval := fun x : D => probe (base+x.val)
        let dirs := fun H : Submodule F Y =>
          {v' : D | ∀ x : D, (eval (x+v') - eval x) - (eval v' - eval 0) ∈ H}
        let grow := fun prior : Submodule F Y =>
          prior ⊔ Submodule.span F (Set.image (fun stepVec : D => eval stepVec - eval 0) (dirs prior))
        let finalSpace := (grow^[t]) (⊥ : Submodule F Y)
        let wire := fun address : Fin (inputs+C.size) => (C.wires bits).getD address.val false
        Module.finrank F D = g →
        (∀ probeIdx : Fin t, ∃ c : Finset (Fin m) → F, ∀ a : Fin m → F,
          probe (raw a) probeIdx =
            ∑ S ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d), c S * ∏ i ∈ S, a i) →
        (wire flag = true ↔ 2^h ≤ Nat.card ↥(dirs finalSpace)) ∧
        (wire flag = true →
          let count := Nat.card {x : D // eval x = target}
          ∀ o : Fin (k+1), wire (out o) = count.testBit o.val) := by
  intro k m t r g h d hk hh hg F0 Y0 low0 W0 ix0 shift0 rot0 site col time delay0 start0 feed0 inputs
  obtain ⟨C,flag,out,hfan,hback,hsize,hval⟩ := solveRaw (m:=m) hk site col time g h d hh hg
  refine ⟨C,flag,out,hfan,hback,hsize,?_⟩
  intro base gen u v cr cc target D rawKey run0 pack bits probe0 eval0 dirs grow finalSpace wire hr hd
  let name (b : Bool) : W k := if b then v else u
  let constants (b : Bool) (i : Fin r) : W k := if b then cc i else cr i
  let z := assignment base gen name constants target
  have H := hval (vec z)
  dsimp only at H
  rw [raw_vec] at H
  have hbits : List.ofFn (vec z) = bits := vec_spec base gen name constants target
  rw [hbits] at H
  let f := measured g hk site col time z
  have hdeg : Anf d f := raw_degree gen base probe0 hr d hd
  have hres := H hdeg
  let B := firstRows gen g
  have hli : LinearIndependent F B := (rank_independent _).mp (firstRows_rank gen (le_of_eq hr.symm))
  let e : W g ≃ₗ[F] D := basisEquiv B D hli (firstRows_full gen hr)
  have heq : f = fun x => eval0 (e x) := rfl
  change (wire flag = true ↔ 2^h ≤ Nat.card (Fiber.dirsSub f (chain f t))) ∧
    (wire flag = true → ∀ i, wire (out i) = (Nat.card {x : W g // f x = target}).testBit i.val) at hres
  rw [heq] at hres
  obtain ⟨hc1,hc2⟩ := pull_cards eval0 e target
  rw [hc1,hc2] at hres
  exact hres
