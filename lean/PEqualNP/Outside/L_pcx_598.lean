import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_598

private abbrev F₂ := ZMod 2
private abbrev Vec (n : ℕ) := Fin n → F₂
private abbrev Gadget (r t : ℕ) := Fin t → Vec r × Vec r

private def validX {r t : ℕ} (x : Gadget r t) : Prop :=
  ∀ i, ((x i).1 ≠ 0 ∧ (x i).2 = 0) ∨ ((x i).1 = 0 ∧ (x i).2 ≠ 0)

private noncomputable def labelV {r t : ℕ} (v : Fin t → Vec r) : F₂ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ i, if v i = 0 then 0 else 1

private noncomputable def labelX {r t : ℕ} (x : Gadget r t) : F₂ :=
  labelV (fun i => (x i).1)

private noncomputable def mixed {r t : ℕ} (δ : Gadget r t) : F₂ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∑ i, if (δ i).1 ≠ 0 ∧ (δ i).2 ≠ 0 then 1 else 0

private def recordPair {r t d k : ℕ} (B : Vec d →ₗ[F₂] Vec k) :
    (Gadget r t × Vec d) →ₗ[F₂] ((Fin t → Vec r) × Vec k) where
  toFun p := (fun i => (p.1 i).1, B p.2)
  map_add' u v := Prod.ext rfl (B.map_add u.2 v.2)
  map_smul' c u := Prod.ext rfl (B.map_smul c u.2)

private def pad {n b : ℕ} : Vec n →ₗ[F₂] Vec b where
  toFun x i := if hi : i.val < n then x ⟨i.val, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i.val < n <;> simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i.val < n <;> simp [hi]

private def unpad {n b : ℕ} (bound : n ≤ b) (x : Vec b) : Vec n :=
  fun i => x (Fin.castLE bound i)

private theorem unpad_pad {n b : ℕ} (bound : n ≤ b) (x : Vec n) :
    unpad bound (pad x) = x := by
  funext i
  change (if hi : i.val < n then x ⟨i.val, hi⟩ else 0) = x i
  simp [i.isLt]

private theorem pcx598_upper {r t d b : ℕ} (R : Set (Vec d)) (h : Vec d → F₂)
    (rhs : ∃ k : ℕ, t * r + k ≤ b ∧
      ∃ (B : Vec d →ₗ[F₂] Vec k) (f : Vec k → F₂), ∀ y ∈ R, f (B y) = h y) :
    ∃ (A : (Gadget r t × Vec d) →ₗ[F₂] Vec b) (g : Vec b → F₂),
      ∀ x y, validX x → y ∈ R → g (A (x,y)) = labelX x + h y := by
  obtain ⟨k, bound, B, f, fit⟩ := rhs
  let D := (Fin t → Vec r) × Vec k
  let equiv : D ≃ₗ[F₂] Vec (t * r + k) := LinearEquiv.ofFinrankEq _ _ (by
    simp [D, Module.finrank_pi_fintype])
  let C : (Gadget r t × Vec d) →ₗ[F₂] D := recordPair B
  let A : (Gadget r t × Vec d) →ₗ[F₂] Vec b :=
    pad.comp (equiv.toLinearMap.comp C)
  let recover (z : Vec b) : D := equiv.symm (unpad bound z)
  refine ⟨A, fun z => labelV (recover z).1 + f (recover z).2, ?_⟩
  intro x y _ hy
  have recovered : recover (A (x, y)) = C (x, y) := by
    change equiv.symm (unpad bound (pad (equiv (C (x, y))))) = C (x, y)
    rw [unpad_pad, equiv.symm_apply_apply]
  change labelV (recover (A (x, y))).1 + f (recover (A (x, y))).2 = labelX x + h y
  rw [recovered]
  change labelX x + f (B y) = labelX x + h y
  rw [fit y hy]

end PEqualNP.Outside.L_pcx_598

namespace PEqualNP.Outside.L_pcx_598

private theorem pcx598_split {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ZMod 2) :
    ∃ u v : Fin r → ZMod 2, u ≠ 0 ∧ v ≠ 0 ∧ u + v = a := by
  classical
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h10 : i₁ ≠ i₀ := by
    intro h
    have := congrArg Fin.val h
    change 1 = 0 at this
    omega
  let e : Fin r → ZMod 2 := fun _ => 1
  let p : Fin r → ZMod 2 := fun i => if i = i₀ then 1 else 0
  have he : e ≠ 0 := by
    intro h
    have h₀ : (1 : ZMod 2) = 0 := congrFun h i₀
    exact one_ne_zero h₀
  have hp : p ≠ 0 := by
    intro h
    have h₀ := congrFun h i₀
    simp [p] at h₀
  have hep : e ≠ p := by
    intro h
    have h₁ := congrFun h i₁
    simp [e, p, h10] at h₁
  have hu : ∃ u : Fin r → ZMod 2, u ≠ 0 ∧ u ≠ a := by
    by_cases h : e = a
    · exact ⟨p, hp, by intro h'; exact hep (h.trans h'.symm)⟩
    · exact ⟨e, he, h⟩
  obtain ⟨u, hu, hua⟩ := hu
  refine ⟨u, a - u, hu, ?_, by exact add_sub_cancel u a⟩
  intro h
  exact hua (sub_eq_zero.mp h).symm

private theorem pcx598_block {r : ℕ} (hr : 2 ≤ r) (a b : Fin r → ZMod 2) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ u v : (Fin r → ZMod 2) × (Fin r → ZMod 2),
      ((u.1 ≠ 0 ∧ u.2 = 0) ∨ (u.1 = 0 ∧ u.2 ≠ 0)) ∧
      ((v.1 ≠ 0 ∧ v.2 = 0) ∨ (v.1 = 0 ∧ v.2 ≠ 0)) ∧
      u + v = (a, b) ∧
      (if u.1 = 0 then (0 : ZMod 2) else 1) +
        (if v.1 = 0 then (0 : ZMod 2) else 1) =
        if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by
  classical
  by_cases ha : a = 0
  · subst a
    obtain ⟨u, v, hu, hv, huv⟩ := pcx598_split hr b
    refine ⟨(0, u), (0, v), Or.inr ⟨rfl, hu⟩, Or.inr ⟨rfl, hv⟩, ?_, ?_⟩
    · change (0 + 0, u + v) = (0, b)
      rw [zero_add, huv]
    · simp
  · by_cases hb : b = 0
    · subst b
      obtain ⟨u, v, hu, hv, huv⟩ := pcx598_split hr a
      refine ⟨(u, 0), (v, 0), Or.inl ⟨hu, rfl⟩, Or.inl ⟨hv, rfl⟩, ?_, ?_⟩
      · change (u + v, 0 + 0) = (a, 0)
        rw [zero_add, huv]
      · simp [hu, hv, show (1 : ZMod 2) + 1 = 0 by decide]
    · refine ⟨(a, 0), (0, b), Or.inl ⟨ha, rfl⟩, Or.inr ⟨rfl, hb⟩, ?_, ?_⟩
      · change (a + 0, 0 + b) = (a, b)
        rw [add_zero, zero_add]
      · simp [ha, hb]

private theorem pcx598_diff {r t : ℕ} (hr : 2 ≤ r)
    (δ : Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2)) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∃ x x' : Fin t → (Fin r → ZMod 2) × (Fin r → ZMod 2),
      (∀ i, ((x i).1 ≠ 0 ∧ (x i).2 = 0) ∨ ((x i).1 = 0 ∧ (x i).2 ≠ 0)) ∧
      (∀ i, ((x' i).1 ≠ 0 ∧ (x' i).2 = 0) ∨ ((x' i).1 = 0 ∧ (x' i).2 ≠ 0)) ∧
      x + x' = δ ∧
      (∑ i, if (x i).1 = 0 then (0 : ZMod 2) else 1) +
        (∑ i, if (x' i).1 = 0 then (0 : ZMod 2) else 1) =
        ∑ i, if (δ i).1 ≠ 0 ∧ (δ i).2 ≠ 0 then (1 : ZMod 2) else 0 := by
  classical
  choose u v hu hv huv hl using fun i : Fin t =>
    pcx598_block hr (δ i).1 (δ i).2
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · funext i
    exact huv i
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hl i

end PEqualNP.Outside.L_pcx_598

namespace PEqualNP.Outside.L_pcx_598

open scoped BigOperators

private theorem pcx598_greedy {V Z : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup Z] [Module (ZMod 2) Z] [FiniteDimensional (ZMod 2) Z]
    (t : ℕ) (A : (Fin t → V × V) →ₗ[ZMod 2] Z)
    (hker : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ x, A x = 0 →
      (∑ i, if (x i).1 ≠ 0 ∧ (x i).2 ≠ 0 then (1 : ZMod 2) else 0) = 0) :
    ∃ U : Submodule (ZMod 2) Z, t * Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U ∧
      ∀ z ∈ U, ∃ x, A x = z ∧ ∀ i, (x i).1 = 0 ∨ (x i).2 = 0 := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  induction t with
  | zero =>
    refine ⟨⊥, by simp, ?_⟩
    intro z hz
    have hz' : z = 0 := by simpa using hz
    exact ⟨0, A.map_zero.trans hz'.symm, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let tail : (Fin n → V × V) →ₗ[ZMod 2] (Fin (n + 1) → V × V) :=
      { toFun := Fin.cons (α := fun _ : Fin (n + 1) => V × V) 0
        map_add' := by
          intro x y
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := by
          intro c x
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    let head : V × V →ₗ[ZMod 2] (Fin (n + 1) → V × V) :=
      LinearMap.single (ZMod 2) (fun _ => V × V) 0
    have tail_apply (x : Fin n → V × V) : tail x = Fin.cons 0 x := rfl
    have combine (x : Fin n → V × V) (p : V × V) :
        tail x + head p = Fin.cons p x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail_apply, head, Fin.succ_ne_zero]
    obtain ⟨U, hdim, hU⟩ := ih (A.comp tail) (by
      intro x hx
      have htail := hker (tail x) hx
      rw [tail_apply, Fin.sum_univ_succ] at htail
      have hzero : ¬ ((0 : V × V).1 ≠ 0 ∧ (0 : V × V).2 ≠ 0) := fun h => h.1 rfl
      simpa only [Fin.cons_zero, Fin.cons_succ, ite_eq_right hzero, zero_add] using htail)
    let C := A.comp head
    have hleft_or_right :
        (∀ u : V, C (u, 0) ∈ U → u = 0) ∨ (∀ v : V, C (0, v) ∈ U → v = 0) := by
      by_contra! h
      obtain ⟨⟨u, hu, hun⟩, ⟨v, hv, hvn⟩⟩ := h
      have huv : C (u, v) ∈ U := by
        have hp : (u, v) = (u, (0 : V)) + ((0 : V), v) := by simp
        rw [hp, map_add]
        exact U.add_mem hu hv
      obtain ⟨x, hx, hpure⟩ := hU _ (U.neg_mem huv)
      have hsum : A (tail x + head (u, v)) = 0 := by
        change A (tail x) = -A (head (u, v)) at hx
        rw [map_add, hx, neg_add_cancel]
      have hrest : (∑ i, if (x i).1 ≠ 0 ∧ (x i).2 ≠ 0 then (1 : ZMod 2) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rcases hpure i with hi | hi <;> simp [hi]
      have hbad := hker _ hsum
      rw [combine, Fin.sum_univ_succ] at hbad
      have hboth : u ≠ 0 ∧ v ≠ 0 := ⟨hun, hvn⟩
      simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_left hboth, hrest, add_zero] at hbad
      exact one_ne_zero hbad
    have extend (L : V →ₗ[ZMod 2] V × V)
        (hgood : ∀ u, C (L u) ∈ U → u = 0)
        (hpure : ∀ u, (L u).1 = 0 ∨ (L u).2 = 0) :
        ∃ U' : Submodule (ZMod 2) Z,
          (n + 1) * Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U' ∧
          ∀ z ∈ U', ∃ x, A x = z ∧ ∀ i, (x i).1 = 0 ∨ (x i).2 = 0 := by
      let D := C.comp L
      have hgood' (u : V) (hu : D u ∈ U) : u = 0 := hgood u hu
      have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp <| (LinearMap.ker D).eq_bot_iff.mpr (by
        intro u hu
        exact hgood' u ((LinearMap.mem_ker.mp hu).symm ▸ U.zero_mem))
      have hdisj : Disjoint U (LinearMap.range D) := Submodule.disjoint_def.mpr (by
        intro z hz hDz
        obtain ⟨u, rfl⟩ := hDz
        rw [hgood' u hz, map_zero])
      refine ⟨U ⊔ LinearMap.range D, ?_, ?_⟩
      · have hrank := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range D)
        rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj] at hrank
        rw [hrank, Nat.succ_mul]
        exact Nat.add_le_add_right hdim _
      · intro z hz
        obtain ⟨w, hw, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hz
        obtain ⟨x, hx, hx_pure⟩ := hU w hw
        change A (tail x) = w at hx
        refine ⟨tail x + head (L u), by rw [map_add, hx]; rfl, ?_⟩
        intro i
        rw [combine]
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hpure u
        · simpa only [Fin.cons_succ] using hx_pure j
    rcases hleft_or_right with hleft | hright
    · exact extend (LinearMap.inl (ZMod 2) V V) hleft (fun _ => Or.inr rfl)
    · exact extend (LinearMap.inr (ZMod 2) V V) hright (fun _ => Or.inl rfl)

end PEqualNP.Outside.L_pcx_598

namespace PEqualNP.Outside.L_pcx_598

private theorem pcx598_factor_fibers {Y C K : Type*} [Zero K]
    (B : Y → C) (R : Set Y) (h : Y → K)
    (hfiber : ∀ y ∈ R, ∀ z ∈ R, B y = B z → h y = h z) :
    ∃ f : C → K, ∀ y ∈ R, f (B y) = h y := by
  classical
  let f : C → K := fun c =>
    if hc : ∃ z ∈ R, B z = c then h (Classical.choose hc) else 0
  refine ⟨f, ?_⟩
  intro y hy
  have hex : ∃ z ∈ R, B z = B y := ⟨y, hy, rfl⟩
  have hchoice := Classical.choose_spec hex
  simpa only [f, dite_eq_left hex] using hfiber _ hchoice.1 y hy hchoice.2

private theorem pcx598_quotient {K X Y : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] {m b : ℕ}
    (A : X × Y →ₗ[K] (Fin b → K)) (g : (Fin b → K) → K)
    (valid : X → Prop) (label : X → K) (R : Set Y) (h : Y → K)
    (hA : ∀ x y, valid x → y ∈ R → g (A (x, y)) = label x + h y)
    (U : Submodule K (Fin b → K)) (hdim : m ≤ Module.finrank K U)
    (hdiff : ∀ u ∈ U, ∃ x x', valid x ∧ valid x' ∧ A (x - x', 0) = u ∧ label x = label x') :
    ∃ k : ℕ, m + k ≤ b ∧
      ∃ (B : Y →ₗ[K] (Fin k → K)) (f : (Fin k → K) → K), ∀ y ∈ R, f (B y) = h y := by
  classical
  let k := Module.finrank K ((Fin b → K) ⧸ U)
  let e : ((Fin b → K) ⧸ U) ≃ₗ[K] (Fin k → K) :=
    (Module.finBasis K ((Fin b → K) ⧸ U)).equivFun
  let B : Y →ₗ[K] (Fin k → K) :=
    e.toLinearMap.comp (U.mkQ.comp (A.comp (LinearMap.inr K X Y)))
  have hdimTotal : k + Module.finrank K U = b := by
    simpa only [k, Module.finrank_fin_fun] using U.finrank_quotient_add_finrank
  refine ⟨k, by omega, B, pcx598_factor_fibers B R h ?_⟩
  intro y hy z hz hyz
  have hq : U.mkQ (A ((0 : X), z)) = U.mkQ (A ((0 : X), y)) := by
    apply e.injective
    exact hyz.symm
  have hzDiff : A ((0 : X), z) - A ((0 : X), y) ∈ U :=
    (Submodule.Quotient.eq U).mp hq
  obtain ⟨x, x', hx, hx', hxx, hlabel⟩ := hdiff _ hzDiff
  have hAy : A (x, y) = A (x', z) := by
    apply sub_eq_zero.mp
    rw [← A.map_sub]
    have hzy : A ((0 : X), y - z) = A ((0 : X), y) - A (0, z) := by
      rw [← A.map_sub]
      simp [Prod.sub_def]
    calc
      A ((x, y) - (x', z)) = A ((x - x', 0) + (0, y - z)) := by simp [Prod.sub_def]
      _ = A (x - x', 0) + A (0, y - z) := A.map_add _ _
      _ = 0 := by rw [hxx, hzy]; abel
  apply add_left_cancel (a := label x)
  calc
    label x + h y = g (A (x, y)) := (hA x y hx hy).symm
    _ = g (A (x', z)) := congrArg g hAy
    _ = label x' + h z := hA x' z hx' hz
    _ = label x + h z := by rw [hlabel]

end PEqualNP.Outside.L_pcx_598

namespace PEqualNP.Outside.L_pcx_598

private theorem mixed_eq_zero {r t : ℕ} (δ : Gadget r t)
    (axes : ∀ i, (δ i).1 = 0 ∨ (δ i).2 = 0) : mixed δ = 0 := by
  unfold mixed
  apply Finset.sum_eq_zero
  intro i _
  rcases axes i with left | right
  · simp [left]
  · simp [right]

private theorem pcx598_lower {r t d b : ℕ} (hr : 2 ≤ r)
    (R : Set (Vec d)) (h : Vec d → F₂) (nonempty : R.Nonempty)
    (lhs : ∃ (A : (Gadget r t × Vec d) →ₗ[F₂] Vec b) (g : Vec b → F₂),
      ∀ x y, validX x → y ∈ R → g (A (x, y)) = labelX x + h y) :
    ∃ k : ℕ, t * r + k ≤ b ∧
      ∃ (B : Vec d →ₗ[F₂] Vec k) (f : Vec k → F₂), ∀ y ∈ R, f (B y) = h y := by
  obtain ⟨A, g, fit⟩ := lhs
  let Ax : Gadget r t →ₗ[F₂] Vec b := A.comp (LinearMap.inl F₂ (Gadget r t) (Vec d))
  obtain ⟨y₀, y₀_mem⟩ := nonempty
  have ker (δ : Gadget r t) (zero : Ax δ = 0) : mixed δ = 0 := by
    obtain ⟨x, x', vx, vx', difference, labels⟩ := pcx598_diff hr δ
    have collision : A (x, y₀) = A (x', y₀) := by
      apply sub_eq_zero.mp
      rw [← A.map_sub]
      change A (x - x', y₀ - y₀) = 0
      rw [ZModModule.sub_eq_add x x', sub_self, difference]
      exact zero
    have sameLabel : labelX x = labelX x' := add_right_cancel
      ((fit x y₀ vx y₀_mem).symm.trans ((congrArg g collision).trans (fit x' y₀ vx' y₀_mem)))
    calc
      mixed δ = labelX x + labelX x' := labels.symm
      _ = labelX x - labelX x' := (ZModModule.sub_eq_add _ _).symm
      _ = 0 := sub_eq_zero.mpr sameLabel
  obtain ⟨U, dim, onlyPure⟩ := pcx598_greedy t Ax ker
  have dim' : t * r ≤ Module.finrank F₂ U := by
    simpa only [Module.finrank_fin_fun] using dim
  refine pcx598_quotient A g validX labelX R h fit U dim' ?_
  intro z hz
  obtain ⟨δ, v, axes⟩ := onlyPure z hz
  obtain ⟨x, x', vx, vx', difference, labels⟩ := pcx598_diff hr δ
  refine ⟨x, x', vx, vx', ?_, ?_⟩
  · rw [ZModModule.sub_eq_add x x', difference]
    exact v
  · apply sub_eq_zero.mp
    calc
      labelX x - labelX x' = labelX x + labelX x' := ZModModule.sub_eq_add _ _
      _ = mixed δ := labels
      _ = 0 := mixed_eq_zero δ axes

end PEqualNP.Outside.L_pcx_598

theorem PEqualNP.Outside.L_pcx_598 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (r t d b : ℕ), 2 ≤ r →
  let F := ZMod 2
  let V := Fin r → F
  let X := Fin t → V × V
  let Y := Fin d → F
  let valid := fun (x : X) => ∀ i,
    ((x i).1 ≠ 0 ∧ (x i).2 = 0) ∨ ((x i).1 = 0 ∧ (x i).2 ≠ 0)
  let label := fun (x : X) => ∑ i, if (x i).1 = 0 then (0 : F) else 1
  ∀ (R : Set Y) (h : Y → F), R.Nonempty →
    ((∃ (A : (X × Y) →ₗ[F] (Fin b → F)) (g : (Fin b → F) → F),
      ∀ x y, valid x → y ∈ R → g (A (x,y)) = label x + h y) ↔
     ∃ k : ℕ, t*r+k ≤ b ∧
       ∃ (B : Y →ₗ[F] (Fin k → F)) (f : (Fin k → F) → F), ∀ y ∈ R, f (B y) = h y)) := by
  dsimp only
  intro r t d b hr R h hR
  exact ⟨PEqualNP.Outside.L_pcx_598.pcx598_lower hr R h hR, PEqualNP.Outside.L_pcx_598.pcx598_upper R h⟩
