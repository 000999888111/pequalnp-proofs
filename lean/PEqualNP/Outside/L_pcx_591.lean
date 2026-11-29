import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_pcx_591_aux

open Finset

section Alg

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem zsq (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
theorem ztwo (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

def pol (g : V → ZMod 2) (x y : V) : ZMod 2 := g (x + y) + g x + g y + g 0

def HasPairs (g : V → ZMod 2) (m : ℕ) : Prop :=
  ∃ (u v : Fin m → Module.Dual (ZMod 2) V) (l : Module.Dual (ZMod 2) V) (c : ZMod 2),
    ∀ x, g x = ∑ a, u a x * v a x + l x + c

theorem pol_eq {g : V → ZMod 2} {m : ℕ} (u v : Fin m → Module.Dual (ZMod 2) V)
    (l : Module.Dual (ZMod 2) V) (c : ZMod 2) (hg : ∀ x, g x = ∑ a, u a x * v a x + l x + c)
    (x y : V) : pol g x y = ∑ a, (u a x * v a y + u a y * v a x) := by
  unfold pol
  rw [hg, hg, hg, hg]
  simp only [map_add, map_zero, mul_zero, Finset.sum_const_zero, zero_add]
  have h1 : ∀ a, (u a x + u a y) * (v a x + v a y) =
      u a x * v a x + u a y * v a y + (u a x * v a y + u a y * v a x) := fun a => by ring
  simp only [h1, Finset.sum_add_distrib]
  ring_nf
  reduce_mod_char

theorem pol_add_left {g : V → ZMod 2} {m : ℕ} (hg : HasPairs g m) (x x' y : V) :
    pol g (x + x') y = pol g x y + pol g x' y := by
  obtain ⟨u, v, l, c, h⟩ := hg
  rw [pol_eq u v l c h, pol_eq u v l c h, pol_eq u v l c h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [map_add]
  ring

theorem pol_zero_left {g : V → ZMod 2} {m : ℕ} (hg : HasPairs g m) (y : V) :
    pol g 0 y = 0 := by
  obtain ⟨u, v, l, c, h⟩ := hg
  rw [pol_eq u v l c h]
  simp

omit [Module (ZMod 2) V] in
theorem pol_symm (g : V → ZMod 2) (x y : V) : pol g x y = pol g y x := by
  unfold pol; rw [add_comm x y]; ring

theorem polDual {g : V → ZMod 2} {m : ℕ} (hg : HasPairs g m) (y : V) :
    ∃ μ : Module.Dual (ZMod 2) V, ∀ x, pol g x y = μ x := by
  obtain ⟨u, v, l, c, h⟩ := hg
  refine ⟨∑ a, ((v a y) • u a + (u a y) • v a), fun x => ?_⟩
  rw [pol_eq u v l c h]
  simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem hasPairs_congr {g g' : V → ZMod 2} {m : ℕ} (h : HasPairs g m) (e : ∀ x, g x = g' x) :
    HasPairs g' m := by
  obtain ⟨u, v, l, c, h⟩ := h
  exact ⟨u, v, l, c, fun x => by rw [← e]; exact h x⟩

theorem z2_ne0 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

theorem solve2 : ∀ U W a b c d R1 R2 : ZMod 2, a * d + b * c = 1 → U * c + a * W + R1 = 0 →
    U * d + b * W + R2 = 0 → U = b * R1 + a * R2 ∧ W = d * R1 + c * R2 := by
  decide

theorem step {g : V → ZMod 2} {m : ℕ} (hg : HasPairs g (m + 1)) (e f : V)
    (hef : pol g e f = 1) :
    HasPairs (fun x => g x + pol g x f * pol g x e) m := by
  obtain ⟨u, v, l, c, hg⟩ := hg
  have hP := pol_eq u v l c hg
  have hef' : ∑ a, (u a e * v a f + u a f * v a e) = 1 := by rw [← hP]; exact hef
  obtain ⟨α, hα⟩ : ∃ α : Module.Dual (ZMod 2) V,
      ∀ x, α x = ∑ a, (u a x * v a f + u a f * v a x) :=
    ⟨∑ a, ((v a f) • u a + (u a f) • v a), fun x => by
      simp only [LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro a _; ring⟩
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual (ZMod 2) V,
      ∀ x, β x = ∑ a, (u a x * v a e + u a e * v a x) :=
    ⟨∑ a, ((v a e) • u a + (u a e) • v a), fun x => by
      simp only [LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro a _; ring⟩
  have hα' : ∀ x, α x = ∑ a, u a x * v a f + ∑ a, u a f * v a x := fun x => by
    rw [hα, Finset.sum_add_distrib]
  have hβ' : ∀ x, β x = ∑ a, u a x * v a e + ∑ a, u a e * v a x := fun x => by
    rw [hβ, Finset.sum_add_distrib]
  have hef'' : ∑ a, u a e * v a f + ∑ a, u a f * v a e = 1 := by
    rw [← Finset.sum_add_distrib]; exact hef'
  have hαp : ∀ x, pol g x f = α x := fun x => by rw [hP, hα]
  have hβp : ∀ x, pol g x e = β x := fun x => by rw [hP, hβ]
  set Qe := ∑ a, u a e * v a e with hQe
  set Qf := ∑ a, u a f * v a f with hQf
  obtain ⟨ut, hut⟩ : ∃ ut : Fin (m + 1) → Module.Dual (ZMod 2) V,
      ∀ a x, ut a x = u a x + u a e * α x + u a f * β x :=
    ⟨fun a => u a + (u a e) • α + (u a f) • β, fun a x => by simp⟩
  obtain ⟨vt, hvt⟩ : ∃ vt : Fin (m + 1) → Module.Dual (ZMod 2) V,
      ∀ a x, vt a x = v a x + v a e * α x + v a f * β x :=
    ⟨fun a => v a + (v a e) • α + (v a f) • β, fun a x => by simp⟩
  -- identity 1
  have I1 : ∀ x, ∑ a, u a x * v a x = ∑ a, ut a x * vt a x + α x * β x + α x * Qe + β x * Qf := by
    intro x
    have key : ∀ a, ut a x * vt a x = u a x * v a x + α x * (u a x * v a e + u a e * v a x)
        + β x * (u a x * v a f + u a f * v a x) + (α x * α x) * (u a e * v a e)
        + (β x * β x) * (u a f * v a f) + (α x * β x) * (u a e * v a f + u a f * v a e) := by
      intro a; rw [hut, hvt]; ring
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hβ', ← hα', ← hQe, ← hQf, hef'', zsq, zsq]
    ring_nf
    reduce_mod_char
  have E1 : ∀ x, ∑ a, (ut a x * v a e + u a e * vt a x) = 0 := by
    intro x
    have key : ∀ a, ut a x * v a e + u a e * vt a x = (u a x * v a e + u a e * v a x)
        + α x * (u a e * v a e + u a e * v a e) + β x * (u a e * v a f + u a f * v a e) := by
      intro a; rw [hut, hvt]; ring
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hβ', hef'', ztwo]
    ring_nf
    reduce_mod_char
  have E2 : ∀ x, ∑ a, (ut a x * v a f + u a f * vt a x) = 0 := by
    intro x
    have key : ∀ a, ut a x * v a f + u a f * vt a x = (u a x * v a f + u a f * v a x)
        + α x * (u a e * v a f + u a f * v a e) + β x * (u a f * v a f + u a f * v a f) := by
      intro a; rw [hut, hvt]; ring
    simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hα', hef'', ztwo]
    ring_nf
    reduce_mod_char
  -- a pivot pair
  obtain ⟨a0, -, ha0'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hef']; decide : ∑ a, (u a e * v a f + u a f * v a e) ≠ 0)
  have ha0 : u a0 e * v a0 f + u a0 f * v a0 e = 1 := z2_ne0 _ ha0'
  set s := a0.succAbove with hs
  obtain ⟨Re, hRe⟩ : ∃ Re : Module.Dual (ZMod 2) V,
      ∀ x, Re x = ∑ j, (ut (s j) x * v (s j) e + u (s j) e * vt (s j) x) :=
    ⟨∑ j, ((v (s j) e) • ut (s j) + (u (s j) e) • vt (s j)), fun x => by
      simp only [LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro a _; ring⟩
  obtain ⟨Rf, hRf⟩ : ∃ Rf : Module.Dual (ZMod 2) V,
      ∀ x, Rf x = ∑ j, (ut (s j) x * v (s j) f + u (s j) f * vt (s j) x) :=
    ⟨∑ j, ((v (s j) f) • ut (s j) + (u (s j) f) • vt (s j)), fun x => by
      simp only [LinearMap.sum_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl; intro a _; ring⟩
  obtain ⟨Vh, hVh⟩ : ∃ Vh : Module.Dual (ZMod 2) V,
      ∀ x, Vh x = v a0 f * Re x + v a0 e * Rf x :=
    ⟨(v a0 f) • Re + (v a0 e) • Rf, fun x => by simp⟩
  have hsolve : ∀ x, ut a0 x = u a0 f * Re x + u a0 e * Rf x ∧ vt a0 x = Vh x := by
    intro x
    have e1 := E1 x
    have e2 := E2 x
    rw [Fin.sum_univ_succAbove _ a0, ← hs, ← hRe x] at e1
    rw [Fin.sum_univ_succAbove _ a0, ← hs, ← hRf x] at e2
    rw [hVh]
    exact solve2 _ _ _ _ _ _ _ _ ha0 (by linear_combination e1) (by linear_combination e2)
  set p : Fin m → ZMod 2 := fun j => u a0 f * v (s j) e + u a0 e * v (s j) f with hp
  set q : Fin m → ZMod 2 := fun j => u a0 f * u (s j) e + u a0 e * u (s j) f with hq
  have hUh : ∀ x, ut a0 x = ∑ j, (p j * ut (s j) x + q j * vt (s j) x) := by
    intro x
    rw [(hsolve x).1, hRe, hRf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _; simp only [hp, hq]; ring
  obtain ⟨uu, huu⟩ : ∃ uu : Fin m → Module.Dual (ZMod 2) V,
      ∀ j x, uu j x = ut (s j) x + q j * Vh x :=
    ⟨fun j => ut (s j) + (q j) • Vh, fun j x => by simp⟩
  obtain ⟨vv, hvv⟩ : ∃ vv : Fin m → Module.Dual (ZMod 2) V,
      ∀ j x, vv j x = vt (s j) x + p j * Vh x :=
    ⟨fun j => vt (s j) + (p j) • Vh, fun j x => by simp⟩
  set cpq := ∑ j, p j * q j with hcpq
  have T : ∀ x, ∑ j, uu j x * vv j x = ∑ j, ut (s j) x * vt (s j) x + Vh x * ut a0 x
      + Vh x * cpq := by
    intro x
    have key : ∀ j, uu j x * vv j x = ut (s j) x * vt (s j) x
        + Vh x * (p j * ut (s j) x + q j * vt (s j) x) + (Vh x * Vh x) * (p j * q j) := by
      intro j; rw [huu, hvv]; ring
    rw [Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← hUh, zsq]
  refine ⟨uu, vv, Qe • α + Qf • β + cpq • Vh + l, c, fun x => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hg x, I1 x, Fin.sum_univ_succAbove _ a0, ← hs, hαp, hβp, T x, (hsolve x).2]
  ring_nf
  reduce_mod_char

theorem pol_step_formula {g : V → ZMod 2} {m : ℕ} (hg : HasPairs g m) (e f x y : V) :
    pol (fun z => g z + pol g z f * pol g z e) x y
      = pol g x y + pol g x f * pol g y e + pol g y f * pol g x e := by
  have hA := pol_add_left hg
  have h0 := pol_zero_left hg
  show (g (x + y) + pol g (x + y) f * pol g (x + y) e) + (g x + pol g x f * pol g x e)
      + (g y + pol g y f * pol g y e) + (g 0 + pol g 0 f * pol g 0 e) = _
  rw [hA, hA, h0, h0, show pol g x y = g (x + y) + g x + g y + g 0 from rfl]
  ring_nf
  reduce_mod_char

theorem iter (k : ℕ) : ∀ (n : ℕ) (g : V → ZMod 2) (e f : Fin n → V),
    HasPairs g (n + k) → (∀ b, pol g (e b) (f b) = 1) →
    (∀ b c, b ≠ c → pol g (e b) (e c) = 0 ∧ pol g (e b) (f c) = 0 ∧
      pol g (f b) (e c) = 0 ∧ pol g (f b) (f c) = 0) →
    HasPairs (fun x => g x + ∑ b, pol g x (f b) * pol g x (e b)) k := by
  intro n
  induction n with
  | zero =>
    intro g e f hg _ _
    simpa using hg
  | succ n ih =>
    intro g e f hg h1 h2
    have hg' : HasPairs g ((n + k) + 1) := by
      rwa [show n + k + 1 = n + 1 + k by omega]
    have hs := step hg' (e (Fin.last n)) (f (Fin.last n)) (h1 _)
    have hpf := pol_step_formula hg (e (Fin.last n)) (f (Fin.last n))
    have hne : ∀ b : Fin n, b.castSucc ≠ Fin.last n := fun b => Fin.castSucc_ne_last b
    have key := ih _ (fun b => e b.castSucc) (fun b => f b.castSucc) hs
      (fun b => by
        try dsimp only
        rw [hpf, h1, (h2 _ _ (hne b)).2.1, (h2 _ _ (hne b)).2.2.2]
        ring)
      (fun b c hbc => by
        have hbc' : b.castSucc ≠ c.castSucc := fun h => hbc (Fin.castSucc_injective _ h)
        try dsimp only
        rw [hpf, hpf, hpf, hpf]
        obtain ⟨a1, a2, a3, a4⟩ := h2 _ _ hbc'
        obtain ⟨b1, b2, b3, b4⟩ := h2 _ _ (hne b)
        obtain ⟨c1, c2, c3, c4⟩ := h2 _ _ (hne c)
        rw [a1, a2, a3, a4, b2, b4, c2, c4]
        refine ⟨by ring, by ring, by ring, by ring⟩)
    apply hasPairs_congr key
    intro x
    try dsimp only
    rw [Fin.sum_univ_castSucc]
    have : ∀ b : Fin n, pol (fun z => g z + pol g z (f (Fin.last n)) * pol g z (e (Fin.last n)))
        x (f b.castSucc) = pol g x (f b.castSucc) ∧
        pol (fun z => g z + pol g z (f (Fin.last n)) * pol g z (e (Fin.last n)))
        x (e b.castSucc) = pol g x (e b.castSucc) := by
      intro b
      obtain ⟨b1, b2, b3, b4⟩ := h2 _ _ (hne b)
      rw [hpf, hpf, b3, b4, b1, b2]
      constructor <;> ring
    rw [Finset.sum_congr rfl (fun b _ => by rw [(this b).1, (this b).2])]
    ring

end Alg


section Board

noncomputable def bit (p : Prop) : ZMod 2 := by classical exact if p then 1 else 0

theorem bit_eq_ite (p : Prop) [Decidable p] : bit p = if p then 1 else 0 := by
  unfold bit; by_cases h : p <;> simp [h]

theorem bit_true {p : Prop} (h : p) : bit p = 1 := by
  classical rw [bit_eq_ite]; simp [h]

theorem bit_false {p : Prop} (h : ¬ p) : bit p = 0 := by
  classical rw [bit_eq_ite]; simp [h]

theorem z2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

theorem bit_eq_one (z : ZMod 2) : bit (z = 1) = z := by
  rcases z2_cases z with rfl | rfl
  · exact bit_false (by decide)
  · exact bit_true rfl

def sgnZ (u : ℤˣ) : ZMod 2 := if u = 1 then 0 else 1

theorem sgnZ_mul (u v : ℤˣ) : sgnZ (u * v) = sgnZ u + sgnZ v := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  unfold sgnZ
  rcases Int.units_eq_one_or u with h | h <;> rcases Int.units_eq_one_or v with h' | h' <;>
    simp [h, h', hne] <;> decide

theorem sgnZ_prod {ι : Type} (s : Finset ι) (f : ι → ℤˣ) :
    sgnZ (∏ i ∈ s, f i) = ∑ i ∈ s, sgnZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgnZ]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, sgnZ_mul, ih]

def sZ {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) : ZMod 2 :=
  sgnZ (Equiv.Perm.sign π)

theorem sZ_mul {α : Type} [Fintype α] [DecidableEq α] (a b : Equiv.Perm α) :
    sZ (a * b) = sZ a + sZ b := by
  unfold sZ; rw [Equiv.Perm.sign_mul, sgnZ_mul]

theorem sZ_one {α : Type} [Fintype α] [DecidableEq α] : sZ (1 : Equiv.Perm α) = 0 := by
  simp [sZ, sgnZ]

theorem s3formula : ∀ τ : Equiv.Perm (Fin 3), sZ τ =
    (if τ 1 = 2 then 1 else 0) + (if τ 0 = 1 then 1 else 0) + (if τ 0 = 2 then 1 else 0)
      + (if τ 1 = 0 then 1 else 0) * (if τ 0 = 2 then 1 else 0) := by
  decide

theorem s3sum : ∑ τ : Equiv.Perm (Fin 3), sZ τ = 1 := by decide

theorem s3col : ∀ c c' : Fin 3, ∑ τ : Equiv.Perm (Fin 3), (if τ c = c' then (1 : ZMod 2) else 0) = 0 := by
  decide

theorem s3const : ∀ K : ZMod 2, ∑ _τ : Equiv.Perm (Fin 3), K = 0 := by decide

noncomputable def rd {α : Type} [Fintype α] (M : Finset (α × α)) (π : Equiv.Perm α) : ZMod 2 :=
  ∑ i, bit ((i, π i) ∈ M)

abbrev Bd (t : ℕ) := Fin t × Fin 3

def Gp {t : ℕ} (J : Finset (Fin t × Fin t)) (e : Bd t × Bd t) : Prop :=
  e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1, e.2.1) ∈ J)

def xv {t : ℕ} (π : Equiv.Perm (Bd t)) : Bd t × Bd t → ZMod 2 :=
  fun e => if π e.1 = e.2 then 1 else 0

def Eb {t : ℕ} (p : Bd t × Bd t) : Bd t × Bd t → ZMod 2 := Pi.single p 1

theorem xv_eq_sum {t : ℕ} (π : Equiv.Perm (Bd t)) : xv π = ∑ i, Eb (i, π i) := by
  funext e
  rw [Finset.sum_apply]
  simp only [Eb, xv]
  rw [Finset.sum_eq_single e.1]
  · obtain ⟨i, j⟩ := e
    by_cases h : π i = j
    · simp [h]
    · have h' : (i, j) ≠ (i, π i) := fun h2 => h (congrArg Prod.snd h2).symm
      simp [h, Pi.single_apply, h']
  · intro b _ hb
    rw [Pi.single_apply, if_neg]
    intro h; exact hb (congrArg Prod.fst h).symm
  · simp

abbrev VV (t : ℕ) := Bd t × Bd t → ZMod 2

theorem dual_xv {t : ℕ} (μ : Module.Dual (ZMod 2) (VV t)) (π : Equiv.Perm (Bd t)) :
    μ (xv π) = ∑ i, μ (Eb (i, π i)) := by
  rw [xv_eq_sum, map_sum]

noncomputable def lin {t : ℕ} (M : Finset (Bd t × Bd t)) : Module.Dual (ZMod 2) (VV t) :=
  ∑ e ∈ M, LinearMap.proj e

theorem lin_xv {t : ℕ} (M : Finset (Bd t × Bd t)) (π : Equiv.Perm (Bd t)) :
    lin M (xv π) = rd M π := by
  classical
  rw [dual_xv]
  unfold rd
  apply Finset.sum_congr rfl
  intro i _
  simp only [lin, LinearMap.sum_apply, LinearMap.proj_apply, Eb]
  rw [Finset.sum_pi_single', bit_eq_ite]

def πs {t : ℕ} (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Bd t) :=
  ((Equiv.prodComm (Fin 3) (Fin t)).symm.trans (Equiv.Perm.prodExtendRight (0 : Fin 3) σ)).trans
    (Equiv.prodComm (Fin 3) (Fin t))

theorem πs_apply {t : ℕ} (σ : Equiv.Perm (Fin t)) (a : Fin t) (c : Fin 3) :
    πs σ (a, c) = if c = 0 then (σ a, c) else (a, c) := by
  unfold πs
  by_cases h : c = 0
  · subst h; simp [Equiv.Perm.prodExtendRight_apply_eq]
  · simp [Equiv.Perm.prodExtendRight_apply_ne _ h, h]

theorem sZ_πs {t : ℕ} (σ : Equiv.Perm (Fin t)) : sZ (πs σ) = sZ σ := by
  unfold sZ πs; rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_prodExtendRight]

def ρb {t : ℕ} (b : Fin t) (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Bd t) :=
  Equiv.Perm.prodExtendRight b τ

theorem ρb_apply {t : ℕ} (b : Fin t) (τ : Equiv.Perm (Fin 3)) (a : Fin t) (c : Fin 3) :
    ρb b τ (a, c) = if a = b then (a, τ c) else (a, c) := by
  unfold ρb
  by_cases h : a = b
  · subst h; simp [Equiv.Perm.prodExtendRight_apply_eq]
  · simp [Equiv.Perm.prodExtendRight_apply_ne _ h, h]

theorem sZ_ρb {t : ℕ} (b : Fin t) (τ : Equiv.Perm (Fin 3)) : sZ (ρb b τ) = sZ τ := by
  unfold sZ ρb; rw [Equiv.Perm.sign_prodExtendRight]

theorem comp_cases {α : Type} (π1 π2 : Equiv.Perm α) (h : ∀ i, π1 i = i ∨ π2 i = i) (i : α) :
    ((π1 * π2) i = π1 i ∧ π2 i = i) ∨ ((π1 * π2) i = π2 i ∧ π1 i = i) := by
  rw [Equiv.Perm.mul_apply]
  by_cases h2 : π2 i = i
  · left; rw [h2]; exact ⟨rfl, rfl⟩
  · right
    have h1 : π1 i = i := (h i).resolve_right h2
    have h3 : π2 (π2 i) ≠ π2 i := fun h' => h2 (π2.injective h')
    exact ⟨(h (π2 i)).resolve_right h3, h1⟩

theorem c2a : ∀ A B : ZMod 2, A = A + B + B := by decide
theorem c2b : ∀ A B : ZMod 2, A = B + A + B := by decide

theorem xv_comp {t : ℕ} (π1 π2 : Equiv.Perm (Bd t)) (h : ∀ i, π1 i = i ∨ π2 i = i) :
    xv (π1 * π2) = xv π1 + xv π2 + xv 1 := by
  funext e
  simp only [Pi.add_apply, xv]
  rcases comp_cases π1 π2 h e.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, Equiv.Perm.one_apply]; exact c2a _ _
  · rw [h1, h2, Equiv.Perm.one_apply]; exact c2b _ _

theorem gp_comp {t : ℕ} {J : Finset (Fin t × Fin t)} (π1 π2 : Equiv.Perm (Bd t))
    (h : ∀ i, π1 i = i ∨ π2 i = i) (h1 : ∀ i, Gp J (i, π1 i)) (h2 : ∀ i, Gp J (i, π2 i)) :
    ∀ i, Gp J (i, (π1 * π2) i) := by
  intro i
  rcases comp_cases π1 π2 h i with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact h1 i
  · rw [e]; exact h2 i

theorem gp_πs {t : ℕ} {J : Finset (Fin t × Fin t)} (σ : Equiv.Perm (Fin t))
    (hσ : ∀ i, (i, σ i) ∈ J) : ∀ v, Gp J (v, πs σ v) := by
  rintro ⟨a, c⟩
  rw [πs_apply]
  by_cases hc : c = 0
  · subst hc; simp only [if_true]; right; exact ⟨rfl, rfl, hσ a⟩
  · rw [if_neg hc]; left; rfl

theorem gp_ρb {t : ℕ} {J : Finset (Fin t × Fin t)} (b : Fin t) (τ : Equiv.Perm (Fin 3)) :
    ∀ v, Gp J (v, ρb b τ v) := by
  rintro ⟨a, c⟩
  rw [ρb_apply]
  left
  split_ifs <;> rfl

theorem vv2 {ι : Type} (x : ι → ZMod 2) : x + x = 0 := by
  funext e; exact ztwo _

theorem c8 : ∀ A B C D E F G H : ZMod 2, A + B + G + H = (C + D + G + H) + (E + F + G + H) →
    A + B + C + D = E + F + G + H := by decide

theorem sec_diff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {g : V → ZMod 2} {m : ℕ}
    (hg : HasPairs g m) (y d1 d2 : V) :
    g (y + d1 + d2) + g (y + d1) + g (y + d2) + g y = pol g d1 d2 := by
  have := pol_add_left hg y d1 d2
  unfold pol at this ⊢
  exact c8 _ _ _ _ _ _ _ _ this

/-- the second difference vanishes for disjointly supported board moves -/
theorem disj_pol {t : ℕ} {J : Finset (Fin t × Fin t)} {Φ : VV t → ZMod 2} {m : ℕ}
    (hΦ : HasPairs Φ m) (hyp : ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) → sZ π = Φ (xv π))
    (π1 π2 : Equiv.Perm (Bd t)) (h : ∀ i, π1 i = i ∨ π2 i = i)
    (h1 : ∀ i, Gp J (i, π1 i)) (h2 : ∀ i, Gp J (i, π2 i)) :
    pol Φ (xv π1 + xv 1) (xv π2 + xv 1) = 0 := by
  rw [← sec_diff hΦ (xv 1)]
  have e1 : xv 1 + (xv π1 + xv 1) = xv π1 := by
    rw [add_comm (xv π1), ← add_assoc, vv2, zero_add]
  have e2 : xv 1 + (xv π2 + xv 1) = xv π2 := by
    rw [add_comm (xv π2), ← add_assoc, vv2, zero_add]
  have e3 : xv 1 + (xv π1 + xv 1) + (xv π2 + xv 1) = xv (π1 * π2) := by
    rw [e1, xv_comp π1 π2 h]; abel
  rw [e3, e1, e2]
  have g1 : ∀ i, Gp J (i, (1 : Equiv.Perm (Bd t)) i) := by
    intro i; left; rfl
  rw [← hyp _ (gp_comp π1 π2 h h1 h2), ← hyp _ h1, ← hyp _ h2, ← hyp _ g1, sZ_mul, sZ_one]
  ring_nf
  reduce_mod_char

theorem c4 : ∀ A B C D : ZMod 2, A + B + C + D = 0 → A + D = B + D + (C + D) := by decide

theorem sum_add_of_pol {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {g : V → ZMod 2}
    {m : ℕ} (hg : HasPairs g m) {ι : Type} (δ : ι → V)
    (h0 : ∀ i j, pol g (δ i) (δ j) = 0) (s : Finset ι) :
    g (∑ i ∈ s, δ i) + g 0 = ∑ i ∈ s, (g (δ i) + g 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ztwo]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hp : pol g (δ a) (∑ i ∈ s, δ i) = 0 := by
      obtain ⟨μ, hμ⟩ := polDual hg (δ a)
      rw [pol_symm, hμ, map_sum]
      exact Finset.sum_eq_zero (fun i _ => by rw [← hμ, pol_symm, h0])
    unfold pol at hp
    exact c4 _ _ _ _ hp

theorem block_pair {t : ℕ} {J : Finset (Fin t × Fin t)} {Φ : VV t → ZMod 2} {m : ℕ}
    (hΦ : HasPairs Φ m) (hyp : ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) → sZ π = Φ (xv π))
    (b : Fin t) :
    ∃ τ1 τ2 : Equiv.Perm (Fin 3), pol Φ (xv (ρb b τ1) + xv 1) (xv (ρb b τ2) + xv 1) = 1 := by
  by_contra hcon
  push_neg at hcon
  have h0 : ∀ τ1 τ2 : Equiv.Perm (Fin 3),
      pol Φ (xv (ρb b τ1) + xv 1) (xv (ρb b τ2) + xv 1) = 0 := by
    intro τ1 τ2
    have := hcon τ1 τ2
    generalize pol Φ (xv (ρb b τ1) + xv 1) (xv (ρb b τ2) + xv 1) = z at this ⊢
    revert z; decide
  set δ : Equiv.Perm (Fin 3) → VV t := fun τ => xv (ρb b τ) + xv 1 with hδ
  have hsum : ∑ τ, δ τ = 0 := by
    funext e
    rw [Finset.sum_apply]
    obtain ⟨⟨a, c⟩, ⟨a', c'⟩⟩ := e
    simp only [hδ, Pi.add_apply, Pi.zero_apply, xv, ρb_apply, Equiv.Perm.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [if_true]
      rw [Finset.sum_add_distrib, s3const]
      by_cases ha' : a = a'
      · subst ha'
        simp only [Prod.mk.injEq, true_and]
        rw [s3col]; simp
      · simp [ha']
    · simp only [hab, if_false]
      exact Finset.sum_eq_zero (fun _ _ => ztwo _)
  have hA := sum_add_of_pol hΦ δ h0 Finset.univ
  rw [hsum] at hA
  -- each sign value
  have hτ : ∀ τ, sZ τ = pol Φ (xv 1) (δ τ) + Φ (xv 1) + (Φ (δ τ) + Φ 0) := by
    intro τ
    rw [← sZ_ρb b τ, hyp _ (gp_ρb b τ)]
    have : xv (ρb b τ) = xv 1 + δ τ := by
      simp only [hδ]; rw [add_comm (xv (ρb b τ)), ← add_assoc, vv2, zero_add]
    rw [this]
    unfold pol
    ring_nf
    reduce_mod_char
  have hs := s3sum
  rw [Finset.sum_congr rfl (fun τ _ => hτ τ), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← hA, s3const, ztwo] at hs
  obtain ⟨μ, hμ⟩ := polDual hΦ (xv 1)
  have : ∑ τ, pol Φ (xv 1) (δ τ) = 0 := by
    simp only [fun τ => pol_symm Φ (xv 1) (δ τ), hμ]
    rw [← map_sum, hsum, map_zero]
  rw [this] at hs
  exact absurd hs (by decide)

end Board


section Fwd

theorem z2_move {a b c : ZMod 2} (h : a + b = c) : a = c + b := by
  rw [← h, add_assoc, ztwo, add_zero]

theorem eval_d {t : ℕ} (ν : Module.Dual (ZMod 2) (VV t)) (σ : Equiv.Perm (Fin t)) :
    ν (xv (πs σ) + xv 1) = ∑ a, (ν (Eb ((a, 0), (σ a, 0))) + ν (Eb ((a, 0), (a, 0)))) := by
  rw [map_add, dual_xv, dual_xv, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]
  simp only [πs_apply, Equiv.Perm.one_apply]
  simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, show (2 : Fin 3) ≠ 0 by decide]
  ring_nf
  reduce_mod_char

noncomputable def Mw {t : ℕ} (w : Fin t × Fin t → ZMod 2) : Finset (Fin t × Fin t) :=
  Finset.univ.filter (fun p => w p = 1)

theorem rd_Mw {t : ℕ} (w : Fin t × Fin t → ZMod 2) (σ : Equiv.Perm (Fin t)) :
    rd (Mw w) σ = ∑ i, w (i, σ i) := by
  unfold rd Mw
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact bit_eq_one _

noncomputable def wν {t : ℕ} (ν : Module.Dual (ZMod 2) (VV t)) (p : Fin t × Fin t) : ZMod 2 :=
  ν (Eb ((p.1, 0), (p.2, 0))) + ν (Eb ((p.1, 0), (p.1, 0)))

theorem rd_wν {t : ℕ} (ν : Module.Dual (ZMod 2) (VV t)) (σ : Equiv.Perm (Fin t)) :
    rd (Mw (wν ν)) σ = ν (xv (πs σ) + xv 1) := by
  rw [rd_Mw, eval_d]; rfl

theorem forward (t k : ℕ) (J : Finset (Fin t × Fin t))
    (C : Finset (Bd t × Bd t)) (fl : ZMod 2) (U V : Fin (t + k) → Finset (Bd t × Bd t))
    (h : ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) →
      sZ π = fl + rd C π + ∑ a, rd (U a) π * rd (V a) π) :
    ∃ (D : Finset (Fin t × Fin t)) (fl' : ZMod 2) (A B : Fin t → Finset (Fin t × Fin t))
      (P Q : Fin k → Finset (Fin t × Fin t)),
      (∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) →
        sZ σ = fl' + rd D σ + ∑ a, rd (A a) σ * rd (B a) σ + ∑ j, rd (P j) σ * rd (Q j) σ) ∧
      (∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) → ∀ i, σ i = i →
        rd (A i) σ = 0 ∧ rd (B i) σ = 0) := by
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : VV t → ZMod 2,
      ∀ x, Φ x = ∑ a, lin (U a) x * lin (V a) x + lin C x + fl := ⟨_, fun x => rfl⟩
  have hΦ : HasPairs Φ (t + k) :=
    ⟨fun a => lin (U a), fun a => lin (V a), lin C, fl, hΦdef⟩
  have hyp : ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) → sZ π = Φ (xv π) := by
    intro π hπ
    rw [h π hπ, hΦdef]
    simp only [lin_xv]
    ring
  choose τ1 τ2 hτ using block_pair hΦ hyp
  obtain ⟨e, he⟩ : ∃ e : Fin t → VV t, ∀ b, e b = xv (ρb b (τ1 b)) + xv 1 := ⟨_, fun b => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin t → VV t, ∀ b, f b = xv (ρb b (τ2 b)) + xv 1 := ⟨_, fun b => rfl⟩
  have horth : ∀ (b c : Fin t), b ≠ c → ∀ τ τ' : Equiv.Perm (Fin 3),
      pol Φ (xv (ρb b τ) + xv 1) (xv (ρb c τ') + xv 1) = 0 := by
    intro b c hbc τ τ'
    apply disj_pol hΦ hyp _ _ _ (gp_ρb b τ) (gp_ρb c τ')
    rintro ⟨a, c'⟩
    rw [ρb_apply, ρb_apply]
    by_cases hab : a = b
    · right
      have hac : a ≠ c := by rw [hab]; exact hbc
      rw [if_neg hac]
    · left
      rw [if_neg hab]
  have hit := iter k t Φ e f hΦ (fun b => by rw [he, hf]; exact hτ b)
    (fun b c hbc => by
      rw [he, he, hf, hf]
      exact ⟨horth b c hbc _ _, horth b c hbc _ _, horth b c hbc _ _, horth b c hbc _ _⟩)
  obtain ⟨p, q, l, c, hpq⟩ := hit
  choose α hα using fun b => polDual hΦ (f b)
  choose β hβ using fun b => polDual hΦ (e b)
  obtain ⟨μ0, hμ0⟩ := polDual hΦ (xv 1)
  refine ⟨Mw (wν (μ0 + l)), Φ (xv 1) + Φ 0 + c, fun b => Mw (wν (α b)),
    fun b => Mw (wν (β b)), fun j => Mw (wν (p j)), fun j => Mw (wν (q j)), ?_, ?_⟩
  · intro σ hσ
    simp only [rd_wν]
    obtain ⟨d, hd⟩ : ∃ d, d = xv (πs σ) + xv 1 := ⟨_, rfl⟩
    rw [← hd]
    have hxs : xv (πs σ) = xv 1 + d := by
      rw [hd, add_comm (xv (πs σ)), ← add_assoc, vv2, zero_add]
    rw [← sZ_πs, hyp _ (gp_πs σ hσ), hxs]
    have E1 : Φ (xv 1 + d) = pol Φ (xv 1) d + Φ (xv 1) + Φ d + Φ 0 := by
      unfold pol
      ring_nf
      reduce_mod_char
    have E2 : Φ d = ∑ j, p j d * q j d + l d + c + ∑ b, α b d * β b d := by
      have := hpq d
      simp only [hα, hβ] at this
      exact z2_move this
    rw [E1, E2, pol_symm Φ (xv 1) d, hμ0, LinearMap.add_apply]
    ring
  · intro σ hσ i hi
    simp only [rd_wν]
    rw [← hα, ← hβ, hf, he]
    have hdisj : ∀ τ : Equiv.Perm (Fin 3), ∀ v, πs σ v = v ∨ ρb i τ v = v := by
      intro τ v
      obtain ⟨a, c'⟩ := v
      by_cases hai : a = i
      · left
        rw [πs_apply, hai, hi]
        split_ifs with hc
        · rw [hc]
        · rfl
      · right
        rw [ρb_apply, if_neg hai]
    exact ⟨disj_pol hΦ hyp _ _ (hdisj _) (gp_πs σ hσ) (gp_ρb i _),
      disj_pol hΦ hyp _ _ (hdisj _) (gp_πs σ hσ) (gp_ρb i _)⟩

end Fwd

section Conv

theorem decomp {t : ℕ} {J : Finset (Fin t × Fin t)} (hJ : ∀ i, (i, i) ∈ J)
    (π : Equiv.Perm (Bd t)) (hπ : ∀ v, Gp J (v, π v)) :
    ∃ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) ∧ (∀ a, σ a = (π (a, 0)).1) ∧
      ∃ ρ : Fin t → Equiv.Perm (Fin 3), (∀ a c, π (a, c) = πs σ (a, ρ a c)) ∧
        sZ π = sZ σ + ∑ a, sZ (ρ a) := by
  have F1 : ∀ a c, c ≠ 0 → (π (a, c)).1 = a := by
    intro a c hc
    rcases hπ (a, c) with h | h
    · exact h.symm
    · exact absurd h.1 hc
  have F2 : ∀ a, (π (a, 0)).1 ≠ a → (π (a, 0)).2 = 0 ∧ (a, (π (a, 0)).1) ∈ J := by
    intro a ha
    rcases hπ (a, 0) with h | h
    · exact absurd h.symm ha
    · exact ⟨h.2.1, h.2.2⟩
  have L : ∀ a a', (π (a, 0)).1 = a → (π (a', 0)).1 = a → a' = a := by
    intro a a' ha ha'
    by_contra hne
    have hz := (F2 a' (by rw [ha']; exact fun h => hne h.symm)).1
    have hp' : π (a', 0) = (a, 0) := Prod.ext ha' hz
    have hblk : ∀ c, (π (a, c)).1 = a := by
      intro c
      by_cases hc : c = 0
      · rw [hc]; exact ha
      · exact F1 a c hc
    have hinj : Function.Injective (fun c => (π (a, c)).2) := by
      intro c c' hcc
      have h2 : π (a, c) = π (a, c') := Prod.ext (by rw [hblk, hblk]) hcc
      exact congrArg Prod.snd (π.injective h2)
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hinj) 0
    have h3 : π (a, c) = (a, 0) := Prod.ext (hblk c) hc
    have h4 := π.injective (h3.trans hp'.symm)
    exact hne (congrArg Prod.fst h4).symm
  have inj : Function.Injective (fun a => (π (a, 0)).1) := by
    intro a a' h
    simp only at h
    by_cases ha : (π (a, 0)).1 = a
    · exact (L a a' ha (h.symm.trans ha)).symm
    · by_cases ha' : (π (a', 0)).1 = a'
      · exact L a' a ha' (h.trans ha')
      · have h5 : π (a, 0) = π (a', 0) :=
          Prod.ext h (by rw [(F2 a ha).1, (F2 a' ha').1])
        exact congrArg Prod.fst (π.injective h5)
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin t), ∀ a, σ a = (π (a, 0)).1 :=
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), fun a => rfl⟩
  have hσJ : ∀ i, (i, σ i) ∈ J := by
    intro i
    rw [hσ]
    by_cases hi : (π (i, 0)).1 = i
    · rw [hi]; exact hJ i
    · exact (F2 i hi).2
  have W : ∀ a c (w : Bd t), πs σ w = π (a, c) → w.1 = a := by
    intro a c w hw'
    obtain ⟨w1, w2⟩ := w
    show w1 = a
    rw [πs_apply] at hw'
    by_cases hw2 : w2 = 0
    · rw [if_pos hw2] at hw'
      by_cases hc : c = 0
      · subst hc
        have h6 : σ w1 = σ a := by rw [hσ a, ← hw']
        exact σ.injective h6
      · have h1 : σ w1 = a := by rw [← F1 a c hc, ← hw']
        by_contra hne
        have hm : (π (w1, 0)).1 ≠ w1 := by rw [← hσ, h1]; exact fun h => hne h.symm
        have hz := (F2 w1 hm).1
        have h7 : π (w1, 0) = π (a, c) :=
          Prod.ext (by rw [← hσ, h1, F1 a c hc]) (by rw [hz, ← hw', hw2])
        have h8 := congrArg Prod.snd (π.injective h7)
        exact hc h8.symm
    · rw [if_neg hw2] at hw'
      by_cases hc : c = 0
      · subst hc
        by_contra hne
        have hm : (π (a, 0)).1 ≠ a := by rw [← hw']; exact hne
        have hz := (F2 a hm).1
        rw [← hw'] at hz
        exact hw2 hz
      · rw [← F1 a c hc, ← hw']
  have W' : ∀ a c, ((πs σ).symm (π (a, c))).1 = a :=
    fun a c => W a c _ (Equiv.apply_symm_apply _ _)
  have injρ : ∀ a, Function.Injective (fun c => ((πs σ).symm (π (a, c))).2) := by
    intro a c c' h
    have h1 : (πs σ).symm (π (a, c)) = (πs σ).symm (π (a, c')) :=
      Prod.ext (by rw [W', W']) h
    have h2 := π.injective ((πs σ).symm.injective h1)
    exact congrArg Prod.snd h2
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : Fin t → Equiv.Perm (Fin 3),
      ∀ a c, ρ a c = ((πs σ).symm (π (a, c))).2 :=
    ⟨fun a => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (injρ a)),
      fun a c => rfl⟩
  have hρ : ∀ a c, π (a, c) = πs σ (a, ρ a c) := by
    intro a c
    have h1 : (a, ρ a c) = (πs σ).symm (π (a, c)) := Prod.ext (W' a c).symm (hρdef a c)
    rw [h1, Equiv.apply_symm_apply]
  refine ⟨σ, hσJ, hσ, ρ, hρ, ?_⟩
  have hdec : πs σ * Equiv.prodCongrRight (fun a => ρ a) = π := by
    ext ⟨a, c⟩ : 1
    rw [Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply, ← hρ]
  calc sZ π = sZ (πs σ * Equiv.prodCongrRight (fun a => ρ a)) := by rw [hdec]
    _ = sZ σ + ∑ a, sZ (ρ a) := by
      rw [sZ_mul, sZ_πs]
      unfold sZ
      rw [Equiv.Perm.sign_prodCongrRight, sgnZ_prod]

noncomputable def liftW {t : ℕ} (M : Finset (Fin t × Fin t)) (e : Bd t × Bd t) : ZMod 2 :=
  bit (e.1.2 = 0 ∧ (e.1.1, e.2.1) ∈ M)

noncomputable def ΛW {t : ℕ} (e : Bd t × Bd t) : ZMod 2 :=
  bit (e.1.2 = 1 ∧ e.2 = (e.1.1, 2)) + bit (e.1.2 = 0 ∧ e.2 = (e.1.1, 1))
    + bit (e.1.2 = 0 ∧ e.2 = (e.1.1, 2))

noncomputable def Mv {t : ℕ} (w : Bd t × Bd t → ZMod 2) : Finset (Bd t × Bd t) :=
  Finset.univ.filter (fun e => w e = 1)

theorem rd_Mv {t : ℕ} (w : Bd t × Bd t → ZMod 2) (π : Equiv.Perm (Bd t)) :
    rd (Mv w) π = ∑ v, w (v, π v) := by
  unfold rd Mv
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact bit_eq_one _

theorem sum_bd {t : ℕ} (F : Bd t → ZMod 2) :
    ∑ v, F v = ∑ a, (F (a, 0) + F (a, 1) + F (a, 2)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.sum_univ_three]

theorem bit_congr {p q : Prop} (h : p ↔ q) : bit p = bit q := by rw [propext h]

theorem bit_False : bit False = 0 := bit_false id

theorem lift_sum {t : ℕ} (M : Finset (Fin t × Fin t)) (π : Equiv.Perm (Bd t))
    (σ : Equiv.Perm (Fin t)) (hσ : ∀ a, σ a = (π (a, 0)).1) :
    ∑ v, liftW M (v, π v) = rd M σ := by
  rw [sum_bd]
  unfold rd
  apply Finset.sum_congr rfl
  intro a _
  have z2 : ∀ q : Prop, bit ((1 : Fin 3) = 0 ∧ q) = 0 := fun q => bit_false (by simp)
  have z3 : ∀ q : Prop, bit ((2 : Fin 3) = 0 ∧ q) = 0 := fun q => bit_false (by simp)
  have o1 : ∀ q : Prop, bit ((0 : Fin 3) = 0 ∧ q) = bit q := fun q => bit_congr (by simp)
  simp only [liftW, z2, z3, o1, true_and, false_and, bit_False, add_zero, hσ]

theorem Λ_sum {t : ℕ} (π : Equiv.Perm (Bd t)) :
    ∑ v, ΛW (v, π v) = ∑ a, (bit (π (a, 1) = (a, 2)) + bit (π (a, 0) = (a, 1))
      + bit (π (a, 0) = (a, 2))) := by
  rw [sum_bd]
  apply Finset.sum_congr rfl
  intro a _
  have z1 : ∀ q : Prop, bit ((0 : Fin 3) = 1 ∧ q) = 0 := fun q => bit_false (by simp)
  have z2 : ∀ q : Prop, bit ((1 : Fin 3) = 0 ∧ q) = 0 := fun q => bit_false (by simp)
  have z3 : ∀ q : Prop, bit ((2 : Fin 3) = 0 ∧ q) = 0 := fun q => bit_false (by simp)
  have z4 : ∀ q : Prop, bit ((2 : Fin 3) = 1 ∧ q) = 0 := fun q => bit_false (by simp)
  have o1 : ∀ q : Prop, bit ((0 : Fin 3) = 0 ∧ q) = bit q := fun q => bit_congr (by simp)
  have o2 : ∀ q : Prop, bit ((1 : Fin 3) = 1 ∧ q) = bit q := fun q => bit_congr (by simp)
  simp only [ΛW, z1, z2, z3, z4, o1, o2, true_and, false_and, bit_False]
  ring

theorem bit_iff_ite {p q : Prop} [Decidable q] (h : p ↔ q) : bit p = if q then 1 else 0 := by
  rw [bit_congr h, bit_eq_ite]

theorem converse (t k : ℕ) (J : Finset (Fin t × Fin t)) (hJ : ∀ i, (i, i) ∈ J)
    (D : Finset (Fin t × Fin t)) (fl : ZMod 2) (A B : Fin t → Finset (Fin t × Fin t))
    (P Q : Fin k → Finset (Fin t × Fin t))
    (h1 : ∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) →
        sZ σ = fl + rd D σ + ∑ a, rd (A a) σ * rd (B a) σ + ∑ j, rd (P j) σ * rd (Q j) σ)
    (h2 : ∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) → ∀ i, σ i = i →
        rd (A i) σ = 0 ∧ rd (B i) σ = 0) :
    ∃ (C : Finset (Bd t × Bd t)) (fl' : ZMod 2) (U V : Fin (t + k) → Finset (Bd t × Bd t)),
      ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) →
        sZ π = fl' + rd C π + ∑ a, rd (U a) π * rd (V a) π := by
  refine ⟨Mv (fun e => liftW D e + ΛW e), fl,
    Fin.append (fun a => Mv (fun e => liftW (A a) e + bit (e = ((a, 1), (a, 0)))))
      (fun j => Mv (liftW (P j))),
    Fin.append (fun a => Mv (fun e => liftW (B a) e + bit (e = ((a, 0), (a, 2)))))
      (fun j => Mv (liftW (Q j))), ?_⟩
  intro π hπ
  obtain ⟨σ, hσJ, hσ, ρ, hρ, hs⟩ := decomp hJ π hπ
  have hsingle : ∀ (p : Bd t × Bd t), ∑ v, bit ((v, π v) = p) = bit (π p.1 = p.2) := by
    intro p
    rw [Finset.sum_eq_single p.1]
    · exact bit_congr ⟨fun h => by rw [← h], fun h => by rw [h]⟩
    · intro b _ hb
      exact bit_false (fun h => hb (congrArg Prod.fst h))
    · simp
  have hedge : ∀ a c (c' : Fin 3), c' ≠ 0 → (π (a, c) = (a, c') ↔ ρ a c = c') := by
    intro a c c' hc'
    rw [hρ, πs_apply]
    split_ifs with h
    · constructor
      · intro h'; exact absurd ((congrArg Prod.snd h').symm.trans h) hc'
      · intro h'; exact absurd (h'.symm.trans h) hc'
    · simp
  have hfst1 : ∀ a, (π (a, 1)).1 = a := by
    intro a
    rcases hπ (a, 1) with h | h
    · exact h.symm
    · exact absurd h.1 (by decide : (1 : Fin 3) ≠ 0)
  have hedge10 : ∀ a, (π (a, 1) = (a, 0) ↔ ρ a 1 = 0) := by
    intro a
    constructor
    · intro h
      by_contra hne
      have := (hedge a 1 (ρ a 1) hne).2 rfl
      rw [h] at this
      exact hne (congrArg Prod.snd this).symm
    · intro h
      have h' := hρ a 1
      rw [πs_apply, if_pos h, h] at h'
      have h9 : σ a = a := by
        have h10 := hfst1 a
        rw [h'] at h10
        exact h10
      rw [h', h9]
  have hblock : ∀ a, sZ (ρ a) = bit (π (a, 1) = (a, 2)) + bit (π (a, 0) = (a, 1))
      + bit (π (a, 0) = (a, 2)) + bit (π (a, 1) = (a, 0)) * bit (π (a, 0) = (a, 2)) := by
    intro a
    rw [s3formula, bit_iff_ite (hedge a 1 2 (by decide)), bit_iff_ite (hedge a 0 1 (by decide)),
      bit_iff_ite (hedge a 0 2 (by decide)), bit_iff_ite (hedge10 a)]
  have hcross : ∀ a, (rd (A a) σ + bit (π (a, 1) = (a, 0))) *
      (rd (B a) σ + bit (π (a, 0) = (a, 2))) =
      rd (A a) σ * rd (B a) σ + bit (π (a, 1) = (a, 0)) * bit (π (a, 0) = (a, 2)) := by
    intro a
    by_cases hfix : σ a = a
    · obtain ⟨hA, hB⟩ := h2 σ hσJ a hfix
      rw [hA, hB]; ring
    · have l2 : bit (π (a, 0) = (a, 2)) = 0 := by
        apply bit_false
        intro h
        apply hfix
        rw [hσ, h]
      have l1 : bit (π (a, 1) = (a, 0)) = 0 := by
        apply bit_false
        intro h
        have h' := hρ a 1
        rw [h, πs_apply] at h'
        split_ifs at h' with hz
        · exact hfix (congrArg Prod.fst h').symm
        · exact hz (congrArg Prod.snd h').symm
      rw [l1, l2]; ring
  rw [hs, h1 σ hσJ, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, rd_Mv, Finset.sum_add_distrib,
    lift_sum _ π σ hσ, Λ_sum, hsingle, hblock, hcross]
  ring

end Conv

def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

theorem chi_add : ∀ a b : ZMod 2, chi (a + b) = chi a * chi b := by decide

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem chi_inj' : ∀ a b : ZMod 2, chi a = chi b → a = b := by decide

theorem chi_inj {a b : ZMod 2} (h : chi a = chi b) : a = b := chi_inj' a b h

theorem chi_one_iff : ∀ a : ZMod 2, chi a = 1 ↔ a = 0 := by decide

theorem chi_sgn {α : Type} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) = chi (sZ π) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  unfold sZ sgnZ chi
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, hne]

theorem sign_chi {α : Type} [Fintype α] [inst : DecidableEq α] (i2 : DecidableEq α)
    (π : Equiv.Perm α) :
    ((@Equiv.Perm.sign α i2 _ π : ℤˣ) : ℤ) = chi (@sZ α _ inst π) := by
  obtain rfl : i2 = inst := Subsingleton.elim _ _
  exact chi_sgn π

theorem chi_mc : ∀ a b : ZMod 2, (chi a = -1 ∧ chi b = -1 → -1 = chi (a * b)) ∧
    (¬(chi a = -1 ∧ chi b = -1) → 1 = chi (a * b)) := by decide

theorem chi_mulcond (a b : ZMod 2) {inst : Decidable (chi a = -1 ∧ chi b = -1)} :
    @ite ℤ (chi a = -1 ∧ chi b = -1) inst (-1) 1 = chi (a * b) := by
  by_cases h : chi a = -1 ∧ chi b = -1
  · rw [if_pos h]; exact (chi_mc a b).1 h
  · rw [if_neg h]; exact (chi_mc a b).2 h

theorem chi_dec : ∀ z : ZMod 2, (if decide (z = 1) then (-1 : ℤ) else 1) = chi z := by decide

def bB (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bB_dec : ∀ z : ZMod 2, bB (decide (z = 1)) = z := by decide

theorem ite_bool_chi (b : Bool) {inst : Decidable (b = true)} :
    @ite ℤ (b = true) inst (-1) 1 = chi (bB b) := by
  cases b
  · rw [if_neg Bool.false_ne_true]; decide
  · rw [if_pos rfl]; decide

theorem core_fwd (t k : ℕ) (J : Finset (Fin t × Fin t))
    (C : Finset (Bd t × Bd t)) (flip : Bool) (U V : Fin (t + k) → Finset (Bd t × Bd t))
    (h : ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) →
      chi (sZ π) = chi (bB flip) * chi (rd C π) *
        chi (∑ a, rd (U a) π * rd (V a) π)) :
    ∃ (D : Finset (Fin t × Fin t)) (f : Bool) (A B : Fin t → Finset (Fin t × Fin t))
      (P Q : Fin k → Finset (Fin t × Fin t)),
      (∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) →
        chi (sZ σ) = chi (bB f) * chi (rd D σ) *
          chi (∑ a, rd (A a) σ * rd (B a) σ) * chi (∑ j, rd (P j) σ * rd (Q j) σ)) ∧
      (∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) → ∀ i, σ i = i →
        chi (rd (A i) σ) = 1 ∧ chi (rd (B i) σ) = 1) := by
  obtain ⟨D, fl', A, B, P, Q, h1, h2⟩ := forward t k J C (bB flip) U V (fun π hπ => by
    apply chi_inj
    rw [chi_add, chi_add]
    exact h π hπ)
  refine ⟨D, decide (fl' = 1), A, B, P, Q, fun σ hσ => ?_, fun σ hσ i hi => ?_⟩
  · rw [h1 σ hσ, chi_add, chi_add, chi_add, bB_dec]
  · obtain ⟨a1, a2⟩ := h2 σ hσ i hi
    rw [a1, a2]
    exact ⟨rfl, rfl⟩

theorem core_conv (t k : ℕ) (J : Finset (Fin t × Fin t)) (hJ : ∀ i, (i, i) ∈ J)
    (D : Finset (Fin t × Fin t)) (f : Bool) (A B : Fin t → Finset (Fin t × Fin t))
    (P Q : Fin k → Finset (Fin t × Fin t))
    (h1 : ∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) →
        chi (sZ σ) = chi (bB f) * chi (rd D σ) *
          chi (∑ a, rd (A a) σ * rd (B a) σ) * chi (∑ j, rd (P j) σ * rd (Q j) σ))
    (h2 : ∀ σ : Equiv.Perm (Fin t), (∀ i, (i, σ i) ∈ J) → ∀ i, σ i = i →
        chi (rd (A i) σ) = 1 ∧ chi (rd (B i) σ) = 1) :
    ∃ (C : Finset (Bd t × Bd t)) (flip : Bool) (U V : Fin (t + k) → Finset (Bd t × Bd t)),
      ∀ π : Equiv.Perm (Bd t), (∀ i, Gp J (i, π i)) →
        chi (sZ π) = chi (bB flip) * chi (rd C π) *
          chi (∑ a, rd (U a) π * rd (V a) π) := by
  obtain ⟨C, fl', U, V, h⟩ := converse t k J hJ D (bB f) A B P Q
    (fun σ hσ => by
      apply chi_inj
      rw [chi_add, chi_add, chi_add]
      exact h1 σ hσ)
    (fun σ hσ i hi => ⟨(chi_one_iff _).1 (h2 σ hσ i hi).1, (chi_one_iff _).1 (h2 σ hσ i hi).2⟩)
  refine ⟨C, decide (fl' = 1), U, V, fun π hπ => ?_⟩
  rw [h π hπ, chi_add, chi_add, bB_dec]

end PEqualNP.Outside.L_pcx_591_aux

open PEqualNP.Outside.L_pcx_591_aux in
theorem PEqualNP.Outside.L_pcx_591 :
    letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
    let read := fun {I : Type} [Fintype I] [DecidableEq I]
      (M : Finset (I × I)) (π : Equiv.Perm I) =>
        ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
    let corrections := fun {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}
      (U V : Fin g → Finset (I × I)) (π : Equiv.Perm I) =>
        ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then (-1 : ℤ) else 1
    ∀ (t k : ℕ) (J : Finset (Fin t × Fin t)), (∀ i, (i,i) ∈ J) →
      let I := Fin t × Fin 3
      let G := Finset.univ.filter (fun e : I × I =>
        e.1.1 = e.2.1 ∨ (e.1.2 = 0 ∧ e.2.2 = 0 ∧ (e.1.1,e.2.1) ∈ J))
      (∃ (C : Finset (I × I)) (flip : Bool) (U V : Fin (t+k) → Finset (I × I)),
        ∀ π : Equiv.Perm I, (∀ i, (i,π i) ∈ G) →
          (Equiv.Perm.sign π : ℤ) = (if flip then -1 else 1) * read C π * corrections U V π) ↔
      ∃ (D : Finset (Fin t × Fin t)) (f : Bool) (A B : Fin t → Finset (Fin t × Fin t))
        (P Q : Fin k → Finset (Fin t × Fin t)),
        (∀ σ : Equiv.Perm (Fin t), (∀ i, (i,σ i) ∈ J) →
          (Equiv.Perm.sign σ : ℤ) = (if f then -1 else 1) * read D σ *
            corrections A B σ * corrections P Q σ) ∧
        (∀ σ : Equiv.Perm (Fin t), (∀ i, (i,σ i) ∈ J) → ∀ i, σ i = i →
          read (A i) σ = 1 ∧ read (B i) σ = 1) := by
  intro read corrections t k J hJ
  dsimp only
  have hR : ∀ {α : Type} {i1 : Fintype α} {i2 : DecidableEq α} (M : Finset (α × α))
      (π : Equiv.Perm α), @read α i1 i2 M π = chi (@rd α i1 M π) := by
    intro α i1 i2 M π
    unfold rd
    rw [chi_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases h : (i, π i) ∈ M
    · rw [if_pos h, bit_true h]; rfl
    · rw [if_neg h, bit_false h]; rfl
  have hC : ∀ {α : Type} {i1 : Fintype α} {i2 : DecidableEq α} {g : ℕ}
      (U V : Fin g → Finset (α × α)) (π : Equiv.Perm α),
      @corrections α i1 i2 g U V π = chi (∑ a, @rd α i1 (U a) π * @rd α i1 (V a) π) := by
    intro α i1 i2 g U V π
    rw [chi_sum]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    try dsimp only
    simp only [hR]
    exact chi_mulcond _ _
  simp only [hR, hC, sign_chi, Finset.mem_filter, Finset.mem_univ, true_and, ite_bool_chi]
  constructor
  · rintro ⟨C, flip, U, V, h⟩
    exact core_fwd t k J C flip U V h
  · rintro ⟨D, f, A, B, P, Q, h1, h2⟩
    exact core_conv t k J hJ D f A B P Q h1 h2
