import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2458

open Finset

abbrev Sh {a b : ℕ} (n : Fin a × Fin b → ℕ) := (p : Fin a × Fin b) × Fin (n p)

def src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
def dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]

noncomputable def good {a b : ℕ} (n : Fin a × Fin b → ℕ) : Finset (Fin 9 → Equiv.Perm (Sh n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun w : Fin 9 → Equiv.Perm (Sh n) =>
    (∀ e x, (e.val < 4 → (w e x).1.1 = x.1.1) ∧
      (4 ≤ e.val → e.val < 8 → (w e x).1.2 = x.1.2)) ∧
    (∀ p, (Finset.univ.filter (fun x : Sh n => (x.1.1,(w 8 x).1.2) = p)).card = n p) ∧
    let arc := fun (x y : Fin 8 × Sh n) => ∃ e, x.1 = src e ∧ y.1 = dst e ∧ w e x.2 = y.2
    ∀ x y, Relation.ReflTransGen (fun v z => arc v z ∨ arc z v) x y)

noncomputable def orbitW {a b : ℕ} (n : Fin a × Fin b → ℕ) (w : Fin 9 → Equiv.Perm (Sh n)) :
    Finset (Fin 9 → Equiv.Perm (Sh n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun v : Fin 9 → Equiv.Perm (Sh n) =>
    ∃ g : Fin 8 → Equiv.Perm (Sh n),
      (∀ z x, if z.val < 4 then (g z x).1.1 = x.1.1 else (g z x).1.2 = x.1.2) ∧
      ∀ e x, v e (g (src e) x) = g (dst e) (w e x))

noncomputable def Tset {a b : ℕ} (m : Fin a × Fin b → ℕ) : Finset (Equiv.Perm (Sh m) × Equiv.Perm (Sh m)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun z : Equiv.Perm (Sh m) × Equiv.Perm (Sh m) =>
    (∀ x, (z.1 x).1.1 = x.1.1 ∧ (z.2 x).1.2 = x.1.2) ∧
    ∀ x y, Relation.ReflTransGen (fun v w =>
      z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y)

noncomputable def Jf (l r : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ.filter (fun f : Fin r → Fin l =>
    Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) = 1)).card

noncomputable def Hset {a b : ℕ} (n : Fin a × Fin b → ℕ) : Finset (Equiv.Perm (Sh n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun h : Equiv.Perm (Sh n) => ∀ x, (h x).1 = x.1)

def Comm {α : Type*} (h : Equiv.Perm α) (z : Equiv.Perm α × Equiv.Perm α) : Prop :=
  h * z.1 = z.1 * h ∧ h * z.2 = z.2 * h

noncomputable def fixC {a b : ℕ} (n : Fin a × Fin b → ℕ) (h : Equiv.Perm (Sh n)) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Tset n).filter (fun z => Comm h z)).card

noncomputable def orbH {a b : ℕ} (n : Fin a × Fin b → ℕ) (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) :
    Finset (Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Tset n).filter (fun z' => ∃ h ∈ Hset n, z'.1 = h * z.1 * h⁻¹ ∧ z'.2 = h * z.2 * h⁻¹)

def Unif {α : Type*} (h : Equiv.Perm α) (l : ℕ) : Prop := ∀ x, Function.minimalPeriod h x = l

noncomputable def cntW {a b : ℕ} (n : Fin a × Fin b → ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((good n).image (orbitW n)).card

noncomputable def cntH {a b : ℕ} (n : Fin a × Fin b → ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Tset n).image (orbH n)).card

noncomputable def unifSet {a b : ℕ} (n : Fin a × Fin b → ℕ) (l : ℕ) : Finset (Equiv.Perm (Sh n)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Hset n).filter (fun h => Unif h l)

theorem A2_ai {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

theorem A2_ia {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

theorem A2_rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ x y, r x y → r y x) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem A2_card_eq {α β γ δ : Type*} {_ : DecidableEq β} {_ : DecidableEq γ}
    (s : Finset α) (t : Finset δ) (f : α → β) (g : δ → γ) (φ : δ → α)
    (hφ : ∀ z ∈ t, φ z ∈ s) (hsurj : ∀ w ∈ s, ∃ z ∈ t, f (φ z) = f w)
    (hk : ∀ z ∈ t, ∀ z' ∈ t, (f (φ z) = f (φ z') ↔ g z = g z')) :
    (s.image f).card = (t.image g).card := by
  have h1 : s.image f = t.image (fun z => f (φ z)) := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, e⟩ := hsurj w hw
      exact ⟨z, hz, e⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨φ z, hφ z hz, rfl⟩
  rw [h1]
  apply Finset.card_bij (fun c hc => g (Classical.choose (Finset.mem_image.mp hc)))
  · intro c hc
    exact Finset.mem_image_of_mem g (Classical.choose_spec (Finset.mem_image.mp hc)).1
  · intro c1 hc1 c2 hc2 heq
    have e1 := Classical.choose_spec (Finset.mem_image.mp hc1)
    have e2 := Classical.choose_spec (Finset.mem_image.mp hc2)
    rw [← e1.2, ← e2.2]
    exact (hk _ e1.1 _ e2.1).2 heq
  · intro d hd
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hd
    have hc : f (φ z) ∈ t.image (fun z => f (φ z)) := Finset.mem_image_of_mem _ hz
    refine ⟨f (φ z), hc, ?_⟩
    have e1 := Classical.choose_spec (Finset.mem_image.mp hc)
    exact (hk _ e1.1 _ hz).1 e1.2

def A2_psi {a b : ℕ} (n : Fin a × Fin b → ℕ) (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) :
    Fin 9 → Equiv.Perm (Sh n) := ![1, 1, 1, z.1, 1, 1, 1, z.2, 1]

def A2_gauge {a b : ℕ} (n : Fin a × Fin b → ℕ) (g : Fin 8 → Equiv.Perm (Sh n)) : Prop :=
  (∀ z : Fin 8, z.val < 4 → ∀ x, (g z x).1.1 = x.1.1) ∧
    (∀ z : Fin 8, 4 ≤ z.val → ∀ x, (g z x).1.2 = x.1.2)

def A2_rel {a b : ℕ} (n : Fin a × Fin b → ℕ) (v w : Fin 9 → Equiv.Perm (Sh n)) : Prop :=
  ∃ g : Fin 8 → Equiv.Perm (Sh n), A2_gauge n g ∧ ∀ e x, v e (g (src e) x) = g (dst e) (w e x)

def A2_T {a b : ℕ} (n : Fin a × Fin b → ℕ) (w : Fin 9 → Equiv.Perm (Sh n))
    (v u : Fin 8 × Sh n) : Prop :=
  (∃ e, v.1 = src e ∧ u.1 = dst e ∧ w e v.2 = u.2) ∨
    (∃ e, u.1 = src e ∧ v.1 = dst e ∧ w e u.2 = v.2)

theorem A2_mem_orbitW {a b : ℕ} (n : Fin a × Fin b → ℕ) (v w : Fin 9 → Equiv.Perm (Sh n)) :
    v ∈ orbitW n w ↔ A2_rel n v w := by
  simp only [orbitW, Finset.mem_filter, Finset.mem_univ, true_and, A2_rel, A2_gauge]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, ⟨fun z hz x => ?_, fun z hz x => ?_⟩, he⟩
    · have := hg z x
      split_ifs at this
      exact this
    · have := hg z x
      split_ifs at this with h <;> first | exact this | omega
  · rintro ⟨g, ⟨h1, h2⟩, he⟩
    refine ⟨g, fun z x => ?_, he⟩
    split_ifs with hz
    · exact h1 z hz x
    · exact h2 z (by omega) x

theorem A2_rel_refl {a b : ℕ} (n : Fin a × Fin b → ℕ) (v : Fin 9 → Equiv.Perm (Sh n)) :
    A2_rel n v v :=
  ⟨fun _ => 1, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩

theorem A2_rel_symm {a b : ℕ} (n : Fin a × Fin b → ℕ) (v w : Fin 9 → Equiv.Perm (Sh n))
    (h : A2_rel n v w) : A2_rel n w v := by
  obtain ⟨g, ⟨hr, hc⟩, he⟩ := h
  refine ⟨fun z => (g z)⁻¹, ⟨fun z hz x => ?_, fun z hz x => ?_⟩, fun e x => ?_⟩
  · have := hr z hz ((g z)⁻¹ x)
    rw [A2_ai] at this
    exact this.symm
  · have := hc z hz ((g z)⁻¹ x)
    rw [A2_ai] at this
    exact this.symm
  · have h := he e ((g (src e))⁻¹ x)
    rw [A2_ai] at h
    show w e ((g (src e))⁻¹ x) = (g (dst e))⁻¹ (v e x)
    rw [h, A2_ia]

theorem A2_rel_trans {a b : ℕ} (n : Fin a × Fin b → ℕ) (u v w : Fin 9 → Equiv.Perm (Sh n))
    (h1 : A2_rel n u v) (h2 : A2_rel n v w) : A2_rel n u w := by
  obtain ⟨g, ⟨hr, hc⟩, he⟩ := h1
  obtain ⟨g', ⟨hr', hc'⟩, he'⟩ := h2
  refine ⟨fun z => g z * g' z, ⟨fun z hz x => ?_, fun z hz x => ?_⟩, fun e x => ?_⟩
  · show (g z (g' z x)).1.1 = x.1.1
    rw [hr z hz, hr' z hz]
  · show (g z (g' z x)).1.2 = x.1.2
    rw [hc z hz, hc' z hz]
  · show u e (g (src e) (g' (src e) x)) = g (dst e) (g' (dst e) (w e x))
    rw [he, he']

theorem A2_orbitW_eq_iff {a b : ℕ} (n : Fin a × Fin b → ℕ) (v w : Fin 9 → Equiv.Perm (Sh n)) :
    orbitW n v = orbitW n w ↔ A2_rel n v w := by
  constructor
  · intro h
    have : v ∈ orbitW n v := (A2_mem_orbitW n v v).2 (A2_rel_refl n v)
    rw [h] at this
    exact (A2_mem_orbitW n v w).1 this
  · intro h
    ext u
    rw [A2_mem_orbitW, A2_mem_orbitW]
    exact ⟨fun h1 => A2_rel_trans n u v w h1 h,
      fun h1 => A2_rel_trans n u w v h1 (A2_rel_symm n v w h)⟩

theorem A2_mem_Hset {a b : ℕ} (n : Fin a × Fin b → ℕ) (h : Equiv.Perm (Sh n)) :
    h ∈ Hset n ↔ ∀ x, (h x).1 = x.1 := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]

theorem A2_Hset_mul {a b : ℕ} (n : Fin a × Fin b → ℕ) (h k : Equiv.Perm (Sh n))
    (hh : h ∈ Hset n) (hk : k ∈ Hset n) : h * k ∈ Hset n := by
  rw [A2_mem_Hset] at hh hk ⊢
  intro x
  rw [Equiv.Perm.mul_apply, hh, hk]

theorem A2_Hset_inv {a b : ℕ} (n : Fin a × Fin b → ℕ) (h : Equiv.Perm (Sh n))
    (hh : h ∈ Hset n) : h⁻¹ ∈ Hset n := by
  rw [A2_mem_Hset] at hh ⊢
  intro x
  have := hh (h⁻¹ x)
  rw [A2_ai] at this
  exact this.symm

theorem A2_mem_orbH {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z z' : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) :
    z' ∈ orbH n z ↔ z' ∈ Tset n ∧ ∃ h ∈ Hset n, z'.1 = h * z.1 * h⁻¹ ∧ z'.2 = h * z.2 * h⁻¹ := by
  simp only [orbH, Finset.mem_filter]

theorem A2_orbH_eq_iff {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z z' : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) (_hz : z ∈ Tset n) (hz' : z' ∈ Tset n) :
    orbH n z = orbH n z' ↔ ∃ h ∈ Hset n, z'.1 = h * z.1 * h⁻¹ ∧ z'.2 = h * z.2 * h⁻¹ := by
  constructor
  · intro heq
    have h1 : (1 : Equiv.Perm (Sh n)) ∈ Hset n := by
      rw [A2_mem_Hset]
      intro x
      rfl
    have : z' ∈ orbH n z' := (A2_mem_orbH n z' z').2 ⟨hz', 1, h1, by simp, by simp⟩
    rw [← heq] at this
    exact ((A2_mem_orbH n z z').1 this).2
  · rintro ⟨h, hh, h1, h2⟩
    ext u
    rw [A2_mem_orbH, A2_mem_orbH]
    constructor
    · rintro ⟨hu, k, hk, k1, k2⟩
      refine ⟨hu, k * h⁻¹, A2_Hset_mul n _ _ hk (A2_Hset_inv n _ hh), ?_, ?_⟩
      · rw [k1, h1]
        group
      · rw [k2, h2]
        group
    · rintro ⟨hu, k, hk, k1, k2⟩
      refine ⟨hu, k * h, A2_Hset_mul n _ _ hk hh, ?_, ?_⟩
      · rw [k1, h1]
        group
      · rw [k2, h2]
        group

theorem A2_psi_rel_iff {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z z' : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) :
    A2_rel n (A2_psi n z) (A2_psi n z') ↔
      ∃ h ∈ Hset n, z.1 = h * z'.1 * h⁻¹ ∧ z.2 = h * z'.2 * h⁻¹ := by
  obtain ⟨s, t⟩ := z
  obtain ⟨s', t'⟩ := z'
  constructor
  · rintro ⟨g, ⟨hr, hc⟩, he⟩
    have e0 : ∀ x, g 0 x = g 1 x := fun x => he 0 x
    have e1 : ∀ x, g 1 x = g 2 x := fun x => he 1 x
    have e2 : ∀ x, g 2 x = g 3 x := fun x => he 2 x
    have e3 : ∀ x, s (g 3 x) = g 0 (s' x) := fun x => he 3 x
    have e4 : ∀ x, g 4 x = g 5 x := fun x => he 4 x
    have e5 : ∀ x, g 5 x = g 6 x := fun x => he 5 x
    have e6 : ∀ x, g 6 x = g 7 x := fun x => he 6 x
    have e7 : ∀ x, t (g 7 x) = g 4 (t' x) := fun x => he 7 x
    have e8 : ∀ x, g 0 x = g 4 x := fun x => he 8 x
    have hs : ∀ x, s (g 0 x) = g 0 (s' x) := fun x => by rw [e0, e1, e2, e3]
    have ht : ∀ x, t (g 0 x) = g 0 (t' x) := fun x => by rw [e8, e4, e5, e6, e7, ← e8]
    refine ⟨g 0, (A2_mem_Hset n _).2 fun x => Prod.ext (hr 0 (by decide) x) ?_, ?_, ?_⟩
    · rw [e8]
      exact hc 4 (by decide) x
    · show s = g 0 * s' * (g 0)⁻¹
      refine Equiv.ext fun y => ?_
      have := hs ((g 0)⁻¹ y)
      rw [A2_ai] at this
      rw [this]
      rfl
    · show t = g 0 * t' * (g 0)⁻¹
      refine Equiv.ext fun y => ?_
      have := ht ((g 0)⁻¹ y)
      rw [A2_ai] at this
      rw [this]
      rfl
  · rintro ⟨h, hh, h1, h2⟩
    rw [A2_mem_Hset] at hh
    change s = h * s' * h⁻¹ at h1
    change t = h * t' * h⁻¹ at h2
    subst h1 h2
    refine ⟨fun _ => h, ⟨fun _ _ x => congrArg Prod.fst (hh x),
      fun _ _ x => congrArg Prod.snd (hh x)⟩, ?_⟩
    intro e x
    fin_cases e <;> simp [A2_psi]

theorem A2_T_symm {a b : ℕ} (n : Fin a × Fin b → ℕ) (w : Fin 9 → Equiv.Perm (Sh n)) :
    ∀ x y, A2_T n w x y → A2_T n w y x := fun _ _ h => Or.symm h

theorem A2_step {a b : ℕ} (n : Fin a × Fin b → ℕ) (w : Fin 9 → Equiv.Perm (Sh n)) (e : Fin 9)
    (i j : Fin 8) (hi : src e = i) (hj : dst e = j) (x y : Sh n) (h : w e x = y) :
    Relation.ReflTransGen (A2_T n w) (i, x) (j, y) := by
  subst hi hj
  exact Relation.ReflTransGen.single (Or.inl ⟨e, rfl, rfl, h⟩)

theorem A2_rtg_of_eq {α : Type*} {r : α → α → Prop} {x y : α} (h : x = y) :
    Relation.ReflTransGen r x y := h ▸ Relation.ReflTransGen.refl

theorem A2_conn_psi {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n))
    (hconn : ∀ x y, Relation.ReflTransGen
      (fun v w => z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y) :
    ∀ X Y, Relation.ReflTransGen (A2_T n (A2_psi n z)) X Y := by
  have hsym : ∀ {X Y}, Relation.ReflTransGen (A2_T n (A2_psi n z)) X Y →
      Relation.ReflTransGen (A2_T n (A2_psi n z)) Y X := fun h => A2_rtg_symm (A2_T_symm n _) h
  have h0 : ∀ i x, Relation.ReflTransGen (A2_T n (A2_psi n z)) (0, x) (i, x) := by
    intro i x
    have s1 := A2_step n (A2_psi n z) 0 0 1 rfl rfl x x rfl
    have s2 := A2_step n (A2_psi n z) 1 1 2 rfl rfl x x rfl
    have s3 := A2_step n (A2_psi n z) 2 2 3 rfl rfl x x rfl
    have s4 := A2_step n (A2_psi n z) 8 0 4 rfl rfl x x rfl
    have s5 := A2_step n (A2_psi n z) 4 4 5 rfl rfl x x rfl
    have s6 := A2_step n (A2_psi n z) 5 5 6 rfl rfl x x rfl
    have s7 := A2_step n (A2_psi n z) 6 6 7 rfl rfl x x rfl
    fin_cases i
    · exact Relation.ReflTransGen.refl
    · exact s1
    · exact s1.trans s2
    · exact (s1.trans s2).trans s3
    · exact s4
    · exact s4.trans s5
    · exact (s4.trans s5).trans s6
    · exact ((s4.trans s5).trans s6).trans s7
  have hs : ∀ x, Relation.ReflTransGen (A2_T n (A2_psi n z)) (0, x) (0, z.1 x) := fun x =>
    (h0 3 x).trans (A2_step n (A2_psi n z) 3 3 0 rfl rfl x (z.1 x) rfl)
  have ht : ∀ x, Relation.ReflTransGen (A2_T n (A2_psi n z)) (0, x) (0, z.2 x) := fun x =>
    ((h0 7 x).trans (A2_step n (A2_psi n z) 7 7 4 rfl rfl x (z.2 x) rfl)).trans
      (hsym (h0 4 (z.2 x)))
  have hR : ∀ x y, (z.1 x = y ∨ z.2 x = y ∨ z.1 y = x ∨ z.2 y = x) →
      Relation.ReflTransGen (A2_T n (A2_psi n z)) (0, x) (0, y) := by
    rintro x y (rfl | rfl | rfl | rfl)
    · exact hs x
    · exact ht x
    · exact hsym (hs y)
    · exact hsym (ht y)
  have hlift : ∀ x y, Relation.ReflTransGen
      (fun v w => z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y →
      Relation.ReflTransGen (A2_T n (A2_psi n z)) (0, x) (0, y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (hR _ _ hbc)
  intro X Y
  exact ((hsym (h0 X.1 X.2)).trans (hlift X.2 Y.2 (hconn X.2 Y.2))).trans (h0 Y.1 Y.2)

theorem A2_conn_transport {a b : ℕ} (n : Fin a × Fin b → ℕ) (v w : Fin 9 → Equiv.Perm (Sh n))
    (hvw : A2_rel n v w) (hw : ∀ X Y, Relation.ReflTransGen (A2_T n w) X Y) :
    ∀ X Y, Relation.ReflTransGen (A2_T n v) X Y := by
  obtain ⟨g, _, he⟩ := hvw
  have hstep : ∀ X Y, A2_T n w X Y → A2_T n v (X.1, g X.1 X.2) (Y.1, g Y.1 Y.2) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩)
    · change i = src e at h1
      change j = dst e at h2
      change w e x = y at h3
      subst h1 h2 h3
      exact Or.inl ⟨e, rfl, rfl, he e x⟩
    · change j = src e at h1
      change i = dst e at h2
      change w e y = x at h3
      subst h1 h2 h3
      exact Or.inr ⟨e, rfl, rfl, he e y⟩
  have hlift : ∀ X Y, Relation.ReflTransGen (A2_T n w) X Y →
      Relation.ReflTransGen (A2_T n v) (X.1, g X.1 X.2) (Y.1, g Y.1 Y.2) := by
    intro X Y hXY
    induction hXY with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (Relation.ReflTransGen.single (hstep _ _ hbc))
  intro X Y
  have := hlift (X.1, (g X.1)⁻¹ X.2) (Y.1, (g Y.1)⁻¹ Y.2) (hw _ _)
  simpa using this

theorem A2_psi_cases {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) (e : Fin 9) (x : Sh n) :
    A2_psi n z e x = x ∨ A2_psi n z e x = z.1 x ∨ A2_psi n z e x = z.2 x := by
  fin_cases e <;> simp [A2_psi]

theorem A2_trans_of_psi {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n))
    (hc : ∀ X Y, Relation.ReflTransGen (A2_T n (A2_psi n z)) X Y) :
    ∀ x y, Relation.ReflTransGen
      (fun v w => z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y := by
  have hstep : ∀ X Y, A2_T n (A2_psi n z) X Y → Relation.ReflTransGen
      (fun v w => z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) X.2 Y.2 := by
    rintro X Y (⟨e, -, -, h⟩ | ⟨e, -, -, h⟩)
    · rcases A2_psi_cases n z e X.2 with h' | h' | h'
      · exact A2_rtg_of_eq (h'.symm.trans h)
      · exact Relation.ReflTransGen.single (Or.inl (h'.symm.trans h))
      · exact Relation.ReflTransGen.single (Or.inr (Or.inl (h'.symm.trans h)))
    · rcases A2_psi_cases n z e Y.2 with h' | h' | h'
      · exact A2_rtg_of_eq (h'.symm.trans h).symm
      · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl (h'.symm.trans h))))
      · exact Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (h'.symm.trans h))))
  have hlift : ∀ X Y, Relation.ReflTransGen (A2_T n (A2_psi n z)) X Y →
      Relation.ReflTransGen
        (fun v w => z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) X.2 Y.2 := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)
  intro x y
  exact hlift (0, x) (0, y) (hc _ _)

theorem A2_psi_good {a b : ℕ} (n : Fin a × Fin b → ℕ)
    (z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)) (hz : z ∈ Tset n) : A2_psi n z ∈ good n := by
  classical
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨hrc, hconn⟩ := hz
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_, A2_conn_psi n z hconn⟩
  · intro e x
    fin_cases e <;> simp [A2_psi, (hrc x).1, (hrc x).2]
  · intro p
    have h1 : Fintype.card {x : Sh n // x.1 = p} = n p := by
      rw [Fintype.card_congr (Equiv.sigmaSubtype p), Fintype.card_fin]
    rw [← h1, Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

theorem A2_row_inv {a b : ℕ} {n : Fin a × Fin b → ℕ} (σ : Equiv.Perm (Sh n))
    (h : ∀ x, (σ x).1.1 = x.1.1) : ∀ x, (σ.symm x).1.1 = x.1.1 := by
  intro x
  have := h (σ⁻¹ x)
  rw [A2_ai] at this
  exact this.symm

theorem A2_col_inv {a b : ℕ} {n : Fin a × Fin b → ℕ} (σ : Equiv.Perm (Sh n))
    (h : ∀ x, (σ x).1.2 = x.1.2) : ∀ x, (σ.symm x).1.2 = x.1.2 := by
  intro x
  have := h (σ⁻¹ x)
  rw [A2_ai] at this
  exact this.symm

theorem A2_normal {a b : ℕ} (n : Fin a × Fin b → ℕ) (w : Fin 9 → Equiv.Perm (Sh n))
    (hw : w ∈ good n) : ∃ z ∈ Tset n, A2_rel n (A2_psi n z) w := by
  classical
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨hpres, hcount, hconn⟩ := hw
  have hr0 : ∀ x, (w 0 x).1.1 = x.1.1 := fun x => (hpres 0 x).1 (by decide)
  have hr1 : ∀ x, (w 1 x).1.1 = x.1.1 := fun x => (hpres 1 x).1 (by decide)
  have hr2 : ∀ x, (w 2 x).1.1 = x.1.1 := fun x => (hpres 2 x).1 (by decide)
  have hr3 : ∀ x, (w 3 x).1.1 = x.1.1 := fun x => (hpres 3 x).1 (by decide)
  have hc4 : ∀ x, (w 4 x).1.2 = x.1.2 := fun x => (hpres 4 x).2 (by decide) (by decide)
  have hc5 : ∀ x, (w 5 x).1.2 = x.1.2 := fun x => (hpres 5 x).2 (by decide) (by decide)
  have hc6 : ∀ x, (w 6 x).1.2 = x.1.2 := fun x => (hpres 6 x).2 (by decide) (by decide)
  have hc7 : ∀ x, (w 7 x).1.2 = x.1.2 := fun x => (hpres 7 x).2 (by decide) (by decide)
  have hr0' := A2_row_inv (w 0) hr0
  have hr1' := A2_row_inv (w 1) hr1
  have hr2' := A2_row_inv (w 2) hr2
  have hc4' := A2_col_inv (w 4) hc4
  have hc5' := A2_col_inv (w 5) hc5
  have hc6' := A2_col_inv (w 6) hc6
  have hcard : ∀ p, Fintype.card {x : Sh n // (x.1.1, (w 8 x).1.2) = p} =
      Fintype.card {x : Sh n // x.1 = p} := by
    intro p
    rw [Fintype.card_congr (Equiv.sigmaSubtype p), Fintype.card_fin, Fintype.card_subtype]
    convert hcount p
  obtain ⟨g0, hg0⟩ : ∃ g0 : Equiv.Perm (Sh n), ∀ x, (g0 x).1 = (x.1.1, (w 8 x).1.2) :=
    ⟨Equiv.ofFiberEquiv (fun p => Fintype.equivOfCardEq (hcard p)),
      fun x => Equiv.ofFiberEquiv_map _ x⟩
  have hg0r : ∀ x, (g0 x).1.1 = x.1.1 := fun x => by rw [hg0]
  have hg0c : ∀ x, (g0 x).1.2 = (w 8 x).1.2 := fun x => by rw [hg0]
  have hg0r' := A2_row_inv g0 hg0r
  have hg0c' : ∀ x, (w 8 (g0.symm x)).1.2 = x.1.2 := fun x => by
    rw [← hg0c, Equiv.apply_symm_apply]
  have hrel : A2_rel n (A2_psi n (g0 * w 3 * (g0 * (w 0)⁻¹ * (w 1)⁻¹ * (w 2)⁻¹)⁻¹,
      g0 * (w 8)⁻¹ * w 7 * (g0 * (w 8)⁻¹ * (w 4)⁻¹ * (w 5)⁻¹ * (w 6)⁻¹)⁻¹)) w := by
    refine ⟨![g0, g0 * (w 0)⁻¹, g0 * (w 0)⁻¹ * (w 1)⁻¹, g0 * (w 0)⁻¹ * (w 1)⁻¹ * (w 2)⁻¹,
      g0 * (w 8)⁻¹, g0 * (w 8)⁻¹ * (w 4)⁻¹, g0 * (w 8)⁻¹ * (w 4)⁻¹ * (w 5)⁻¹,
      g0 * (w 8)⁻¹ * (w 4)⁻¹ * (w 5)⁻¹ * (w 6)⁻¹], ⟨?_, ?_⟩, ?_⟩
    · intro z hz x
      revert hz
      fin_cases z <;> simp [hg0r, hr0', hr1', hr2']
    · intro z hz x
      revert hz
      fin_cases z <;> simp [hg0c, hc4', hc5', hc6']
    · intro e x
      fin_cases e <;> simp [A2_psi, src, dst]
  refine ⟨_, ?_, hrel⟩
  simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun x => ⟨?_, ?_⟩, A2_trans_of_psi n _ (A2_conn_transport n _ w hrel hconn)⟩
  · simp [hg0r, hr3, hr0, hr1, hr2, hg0r']
  · simp [hg0c, hc7, hc4, hc5, hc6, hg0c']

theorem lemA {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) :
    cntW n = cntH n := by
  unfold cntW cntH
  apply A2_card_eq (good n) (Tset n) (orbitW n) (orbH n) (A2_psi n)
  · exact fun z hz => A2_psi_good n z hz
  · intro w hw
    obtain ⟨z, hz, hrel⟩ := A2_normal n w hw
    exact ⟨z, hz, (A2_orbitW_eq_iff n _ _).2 hrel⟩
  · intro z hz z' hz'
    rw [A2_orbitW_eq_iff, A2_psi_rel_iff, ← A2_orbH_eq_iff n z' z hz' hz]
    exact eq_comm

theorem B_memH {a b : ℕ} {n : Fin a × Fin b → ℕ} {h : Equiv.Perm (Sh n)} :
    h ∈ Hset n ↔ ∀ x, (h x).1 = x.1 := by
  simp [Hset]

theorem B_memT {a b : ℕ} {n : Fin a × Fin b → ℕ} {z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)} :
    z ∈ Tset n ↔ (∀ x, (z.1 x).1.1 = x.1.1 ∧ (z.2 x).1.2 = x.1.2) ∧
      ∀ x y, Relation.ReflTransGen (fun v w =>
        z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y := by
  simp [Tset]

theorem B_mul_mem {a b : ℕ} {n : Fin a × Fin b → ℕ} {g h : Equiv.Perm (Sh n)}
    (hg : g ∈ Hset n) (hh : h ∈ Hset n) : g * h ∈ Hset n :=
  B_memH.2 fun x => by rw [Equiv.Perm.mul_apply, B_memH.1 hg, B_memH.1 hh]

theorem B_inv_mem {a b : ℕ} {n : Fin a × Fin b → ℕ} {h : Equiv.Perm (Sh n)}
    (hh : h ∈ Hset n) : h⁻¹ ∈ Hset n :=
  B_memH.2 fun x => by
    have e := B_memH.1 hh (h⁻¹ x)
    simpa using e.symm

theorem B_conj_mem {a b : ℕ} {n : Fin a × Fin b → ℕ} {h : Equiv.Perm (Sh n)}
    {z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)} (hh : h ∈ Hset n) (hz : z ∈ Tset n) :
    (h * z.1 * h⁻¹, h * z.2 * h⁻¹) ∈ Tset n := by
  rw [B_memT] at hz ⊢
  have hi := B_memH.1 (B_inv_mem hh)
  have h1 := B_memH.1 hh
  have e1 : ∀ y, (z.1 y).1.1 = y.1.1 := fun y => (hz.1 y).1
  have e2 : ∀ y, (z.2 y).1.2 = y.1.2 := fun y => (hz.1 y).2
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simp only [Equiv.Perm.mul_apply, h1, e1, e2, hi, and_self]
  · have := Relation.ReflTransGen.lift h (p := fun v w =>
      (h * z.1 * h⁻¹) v = w ∨ (h * z.2 * h⁻¹) v = w ∨
        (h * z.1 * h⁻¹) w = v ∨ (h * z.2 * h⁻¹) w = v)
      (fun v w hvw => by simpa [Function.onFun, Equiv.Perm.mul_apply] using hvw) _ _ (hz.2 (h⁻¹ x) (h⁻¹ y))
    simpa [Function.onFun] using this

theorem B_comm_iff {α : Type*} (h : Equiv.Perm α) (z : Equiv.Perm α × Equiv.Perm α) :
    Comm h z ↔ (h * z.1 * h⁻¹, h * z.2 * h⁻¹) = z := by
  rw [Comm, Prod.ext_iff]
  simp only [mul_inv_eq_iff_eq_mul]

theorem B_conj_mul {α : Type*} (g h : Equiv.Perm α) (z : Equiv.Perm α × Equiv.Perm α) :
    ((g * h) * z.1 * (g * h)⁻¹, (g * h) * z.2 * (g * h)⁻¹) =
      (g * (h * z.1 * h⁻¹, h * z.2 * h⁻¹).1 * g⁻¹, g * (h * z.1 * h⁻¹, h * z.2 * h⁻¹).2 * g⁻¹) := by
  simp [mul_assoc]

theorem B_orbH_eq {a b : ℕ} {n : Fin a × Fin b → ℕ} {z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)}
    (hz : z ∈ Tset n) :
    orbH n z = (Hset n).image (fun h => (h * z.1 * h⁻¹, h * z.2 * h⁻¹)) := by
  ext z'
  simp only [orbH, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, h, hh, e1, e2⟩
    exact ⟨h, hh, Prod.ext e1.symm e2.symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨B_conj_mem hh hz, h, hh, rfl, rfl⟩

theorem B_self_mem {a b : ℕ} {n : Fin a × Fin b → ℕ} {z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)}
    (hz : z ∈ Tset n) : z ∈ orbH n z := by
  rw [B_orbH_eq hz, Finset.mem_image]
  exact ⟨1, B_memH.2 fun x => rfl, by simp⟩

theorem B_orbH_sub {a b : ℕ} {n : Fin a × Fin b → ℕ} {z z' : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)}
    (hz' : z' ∈ orbH n z) : z' ∈ Tset n := by
  simp only [orbH, Finset.mem_filter] at hz'
  exact hz'.1

theorem B_orbH_of_mem {a b : ℕ} {n : Fin a × Fin b → ℕ}
    {z z' : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)}
    (hz : z ∈ Tset n) (hz' : z' ∈ orbH n z) : orbH n z' = orbH n z := by
  have hT := B_orbH_sub hz'
  rw [B_orbH_eq hz] at hz' ⊢
  rw [B_orbH_eq hT]
  obtain ⟨h0, hh0, rfl⟩ := Finset.mem_image.1 hz'
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * h0, B_mul_mem hh hh0, B_conj_mul h h0 z⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨g * h0⁻¹, B_mul_mem hg (B_inv_mem hh0), ?_⟩
    simp [mul_assoc]

theorem B_orbit_stab {a b : ℕ} {n : Fin a × Fin b → ℕ}
    {z : Equiv.Perm (Sh n) × Equiv.Perm (Sh n)} (hz : z ∈ Tset n) :
    (orbH n z).card * ((Hset n).filter
      (fun h => (h * z.1 * h⁻¹, h * z.2 * h⁻¹) = z)).card = (Hset n).card := by
  rw [B_orbH_eq hz, Finset.card_eq_sum_card_image (fun h => (h * z.1 * h⁻¹, h * z.2 * h⁻¹))
    (Hset n), ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h0, hh0, rfl⟩ := Finset.mem_image.1 hy
  refine Finset.card_nbij' (fun h => h0 * h) (fun h => h0⁻¹ * h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter] at hh ⊢
    refine ⟨B_mul_mem hh0 hh.1, ?_⟩
    rw [B_conj_mul, hh.2]
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter] at hh ⊢
    refine ⟨B_mul_mem (B_inv_mem hh0) hh.1, ?_⟩
    rw [B_conj_mul, hh.2]
    simp [mul_assoc]
  · intro h _
    simp
  · intro h _
    simp

theorem lemB {a b : ℕ} (n : Fin a × Fin b → ℕ) :
    cntH n * (Hset n).card = ∑ h ∈ Hset n, fixC n h := by
  classical
  have key : ∑ h ∈ Hset n, fixC n h = ∑ z ∈ Tset n, ((Hset n).filter
      (fun h => (h * z.1 * h⁻¹, h * z.2 * h⁻¹) = z)).card := by
    simp only [fixC, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ =>
      if_congr (B_comm_iff h z) rfl rfl
  rw [key, cntH, ← smul_eq_mul, ← Finset.sum_const (Hset n).card]
  refine Finset.sum_image' _ fun z hz => ?_
  have hf : (Tset n).filter (fun z' => orbH n z' = orbH n z) = orbH n z := by
    ext z'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz', e⟩
      rw [← e]
      exact B_self_mem hz'
    · intro hz'
      exact ⟨B_orbH_sub hz', B_orbH_of_mem hz hz'⟩
  rw [hf, ← B_orbit_stab hz, ← smul_eq_mul,
    ← Finset.sum_const ((Hset n).filter (fun h => (h * z.1 * h⁻¹, h * z.2 * h⁻¹) = z)).card]
  refine Finset.sum_congr rfl fun z' hz' => ?_
  have h1 := B_orbit_stab (B_orbH_sub hz')
  have h2 := B_orbit_stab hz
  rw [B_orbH_of_mem hz hz', ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (Finset.card_pos.2 ⟨z, B_self_mem hz⟩) h1.symm

theorem C1_mp_eq {α : Type*} (h f : Equiv.Perm α) (hc : h * f = f * h) (x : α) :
    Function.minimalPeriod h (f x) = Function.minimalPeriod h x := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  have hk : (h ^ k) * f = f * (h ^ k) := (show Commute h f from hc).pow_left k
  have hx : (⇑h)^[k] (f x) = f ((⇑h)^[k] x) := by
    rw [← Equiv.Perm.coe_pow]
    exact congrArg (fun g : Equiv.Perm α => g x) hk
  show (⇑h)^[k] (f x) = f x ↔ (⇑h)^[k] x = x
  rw [hx]
  exact f.injective.eq_iff

theorem C1_const {α : Type*} (h : Equiv.Perm α) (z : Equiv.Perm α × Equiv.Perm α)
    (hc : Comm h z) (x y : α) (hr : Relation.ReflTransGen (fun v w =>
      z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y) :
    Function.minimalPeriod h y = Function.minimalPeriod h x := by
  induction hr with
  | refl => rfl
  | tail _ hvw ih =>
    rw [← ih]
    rcases hvw with e | e | e | e
    · rw [← e]; exact C1_mp_eq h z.1 hc.1 _
    · rw [← e]; exact C1_mp_eq h z.2 hc.2 _
    · rw [← e]; exact (C1_mp_eq h z.1 hc.1 _).symm
    · rw [← e]; exact (C1_mp_eq h z.2 hc.2 _).symm

theorem C1_pos {α : Type*} [Finite α] (h : Equiv.Perm α) (x : α) :
    0 < Function.minimalPeriod h x := by
  apply Function.minimalPeriod_pos_of_mem_periodicPts
  apply Function.mk_mem_periodicPts (orderOf_pos h)
  show (⇑h)^[orderOf h] x = x
  rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
  rfl

theorem lemC1 {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) (h : Equiv.Perm (Sh n))
    (hh : h ∈ Hset n) (hf : 0 < fixC n h) : ∃ l, 0 < l ∧ Unif h l := by
  have hp : ∃ p, 0 < n p := by
    by_contra hne
    have h0 : ∑ p, n p = 0 :=
      Finset.sum_eq_zero (fun p _ => Nat.eq_zero_of_not_pos (fun hq => hne ⟨p, hq⟩))
    omega
  obtain ⟨p, hp⟩ := hp
  let x0 : Sh n := ⟨p, ⟨0, hp⟩⟩
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  unfold fixC at hf
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hf
  rw [Finset.mem_filter] at hz
  obtain ⟨hzT, hc⟩ := hz
  unfold Tset at hzT
  rw [Finset.mem_filter] at hzT
  have hconn := hzT.2.2
  exact ⟨Function.minimalPeriod h x0, C1_pos h x0, fun x => C1_const h z hc x0 x (hconn x0 x)⟩

def C2_lift {Q : Type*} {l : ℕ} (sb : Equiv.Perm Q) (a : Q → ZMod l) : Equiv.Perm (Q × ZMod l) where
  toFun x := (sb x.1, x.2 + a x.1)
  invFun y := (sb.symm y.1, y.2 - a (sb.symm y.1))
  left_inv x := by rcases x with ⟨q, i⟩; simp
  right_inv y := by rcases y with ⟨q, i⟩; simp

@[simp] theorem C2_lift_apply {Q : Type*} {l : ℕ} (sb : Equiv.Perm Q) (a : Q → ZMod l)
    (x : Q × ZMod l) : C2_lift sb a x = (sb x.1, x.2 + a x.1) := rfl

theorem C2_lift_comm {Q : Type*} {l : ℕ} (sb : Equiv.Perm Q) (a : Q → ZMod l) (x : Q × ZMod l) :
    C2_lift sb a (x.1, x.2 + 1) = ((C2_lift sb a x).1, (C2_lift sb a x).2 + 1) := by
  simp [add_right_comm]

theorem C2_lift_inj {Q : Type*} {l : ℕ} {sb sb' : Equiv.Perm Q} {a a' : Q → ZMod l}
    (h : C2_lift sb a = C2_lift sb' a') : sb = sb' ∧ a = a' := by
  constructor
  · ext1 q
    have := congrArg (fun f => (f (q, 0)).1) h
    simpa using this
  · funext q
    have := congrArg (fun f => (f (q, 0)).2) h
    simpa using this

theorem C2_comm_form {Q : Type*} {l : ℕ} [NeZero l] (s : Equiv.Perm (Q × ZMod l))
    (hs : ∀ x, s (x.1, x.2 + 1) = ((s x).1, (s x).2 + 1)) :
    ∃ sb : Equiv.Perm Q, ∃ a : Q → ZMod l, s = C2_lift sb a := by
  have key : ∀ q (k : ℕ), s (q, (k : ZMod l)) = ((s (q, 0)).1, (s (q, 0)).2 + k) := by
    intro q k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hs (q, (k : ZMod l))
      simp only at this
      rw [Nat.cast_succ, this, ih, add_assoc]
  have key2 : ∀ q i, s (q, i) = ((s (q, 0)).1, i + (s (q, 0)).2) := by
    intro q i
    have := key q i.val
    rw [ZMod.natCast_zmod_val] at this
    rw [this, add_comm]
  have hinj : Function.Injective (fun q => (s (q, 0)).1) := by
    intro q q' hq
    simp only at hq
    have h1 := key2 q (-(s (q, 0)).2)
    have h2 := key2 q' (-(s (q', 0)).2)
    rw [neg_add_cancel, hq] at h1
    rw [neg_add_cancel] at h2
    have := s.injective (h1.trans h2.symm)
    exact congrArg Prod.fst this
  have hsurj : Function.Surjective (fun q => (s (q, 0)).1) := by
    intro q'
    obtain ⟨x, hx⟩ := s.surjective (q', 0)
    refine ⟨x.1, ?_⟩
    have := key2 x.1 x.2
    rw [Prod.mk.eta, hx] at this
    exact (congrArg Prod.fst this).symm
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun q => (s (q, 0)).2, ?_⟩
  refine Equiv.ext fun x => ?_
  rcases x with ⟨q, i⟩
  rw [key2]
  rfl

theorem C2_pow_mod {α : Type*} (h : Equiv.Perm α) (l : ℕ) (hu : Unif h l) (y : α) (i j : ℕ)
    (hij : i % l = j % l) : (h ^ i) y = (h ^ j) y := by
  rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow, ← Function.iterate_mod_minimalPeriod_eq (n := i),
    ← Function.iterate_mod_minimalPeriod_eq (n := j), hu y, hij]

theorem C2_equiv {a b : ℕ} (n : Fin a × Fin b → ℕ) (h : Equiv.Perm (Sh n))
    (hh : ∀ x, (h x).1 = x.1) (l : ℕ) (hl : 0 < l) (hu : Unif h l) :
    ∃ e : Sh n ≃ Sh (fun p => n p / l) × ZMod l,
      (∀ x, (e x).1.1 = x.1) ∧ ∀ x, e (h x) = ((e x).1, (e x).2 + 1) := by
  classical
  have : NeZero l := ⟨hl.ne'⟩
  have hcell : ∀ (j : ℕ) (y : Sh n), ((h ^ j) y).1 = y.1 := by
    intro j y
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hh, ih]
  let Ω := Quotient (Equiv.Perm.SameCycle.setoid h)
  let f : Ω × ZMod l → Sh n := fun y => (h ^ y.2.val) y.1.out
  have hf1 : ∀ y, (f y).1 = y.1.out.1 := fun y => hcell _ _
  have hfinj : Function.Injective f := by
    rintro ⟨ω, k⟩ ⟨ω', k'⟩ hyy
    simp only [f] at hyy
    have hsc : Equiv.Perm.SameCycle h ω.out ω'.out := by
      have h1 : Equiv.Perm.SameCycle h ω.out ((h ^ k.val) ω.out) :=
        Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
      have h2 : Equiv.Perm.SameCycle h ω'.out ((h ^ k'.val) ω'.out) :=
        Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
      rw [hyy] at h1
      exact h1.trans h2.symm
    have hω : ω = ω' := by
      rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
      exact Quotient.sound hsc
    subst hω
    have hk : k.val = k'.val := by
      rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at hyy
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by rw [hu]; exact ZMod.val_lt k) (by rw [hu]; exact ZMod.val_lt k')).1 hyy
    rw [ZMod.val_injective l hk]
  have hfsurj : Function.Surjective f := by
    intro x
    have hsc : Equiv.Perm.SameCycle h (Quotient.mk (Equiv.Perm.SameCycle.setoid h) x).out x := by
      have := Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid h) x))
      exact this
    obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
    refine ⟨(Quotient.mk _ x, (i : ZMod l)), ?_⟩
    show (h ^ ((i : ZMod l)).val) (Quotient.mk (Equiv.Perm.SameCycle.setoid h) x).out = x
    exact (C2_pow_mod h l hu _ ((i : ZMod l).val) i (by rw [ZMod.val_natCast, Nat.mod_mod])).trans hi
  let F := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hcard : ∀ p, Fintype.card {ω : Ω // ω.out.1 = p} = n p / l := by
    intro p
    have e1 : {x : Sh n // x.1 = p} ≃ {ω : Ω // ω.out.1 = p} × ZMod l :=
      (F.subtypeEquiv (p := fun y => y.1.out.1 = p) (q := fun x => x.1 = p)
        (fun y => by show _ ↔ (f y).1 = p; rw [hf1])).symm.trans
        (Equiv.prodSubtypeFstEquivSubtypeProd (α := Ω) (β := ZMod l) (p := fun ω : Ω => ω.out.1 = p))
    have e2 : {x : Sh n // x.1 = p} ≃ Fin (n p) := Equiv.sigmaSubtype p
    have := Fintype.card_congr (e2.symm.trans e1)
    rw [Fintype.card_fin, Fintype.card_prod, ZMod.card] at this
    rw [this, Nat.mul_div_cancel _ hl]
  let EΩ : Ω ≃ Sh (fun p => n p / l) :=
    (Equiv.sigmaFiberEquiv (fun ω : Ω => ω.out.1)).symm.trans
      (Equiv.sigmaCongrRight fun p => Fintype.equivFinOfCardEq (hcard p))
  have hE : ∀ ω, (EΩ ω).1 = ω.out.1 := fun ω => rfl
  refine ⟨F.symm.trans (Equiv.prodCongr EΩ (Equiv.refl _)), ?_, ?_⟩
  · intro x
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, hE]
    rw [← hf1]
    exact congrArg Sigma.fst (F.apply_symm_apply x)
  · intro x
    have key : F.symm (h x) = ((F.symm x).1, (F.symm x).2 + 1) := by
      rw [Equiv.symm_apply_eq]
      conv_lhs => rw [← F.apply_symm_apply x]
      show h ((h ^ (F.symm x).2.val) (F.symm x).1.out) =
        (h ^ ((F.symm x).2 + 1).val) (F.symm x).1.out
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      refine C2_pow_mod h l hu _ _ _ ?_
      rw [← ZMod.val_natCast l ((F.symm x).2.val + 1), Nat.cast_add, Nat.cast_one,
        ZMod.natCast_zmod_val]
      exact (Nat.mod_eq_of_lt (ZMod.val_lt _)).symm
    simp only [Equiv.trans_apply, key]
    rfl

def C2_conn {α : Type*} (s t : Equiv.Perm α) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v w => s v = w ∨ t v = w ∨ s w = v ∨ t w = v) x y

theorem C2_conn_of_map {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (s t : Equiv.Perm α) (s' t' : Equiv.Perm β) (hs : ∀ x, f (s x) = s' (f x))
    (ht : ∀ x, f (t x) = t' (f x)) (hc : C2_conn s t) : C2_conn s' t' := by
  intro x y
  obtain ⟨x0, rfl⟩ := hf x
  obtain ⟨y0, rfl⟩ := hf y
  refine (hc x0 y0).lift f (fun v w hvw => ?_)
  rcases hvw with h1 | h1 | h1 | h1 <;> subst h1
  · exact Or.inl (hs v).symm
  · exact Or.inr (Or.inl (ht v).symm)
  · exact Or.inr (Or.inr (Or.inl (hs w).symm))
  · exact Or.inr (Or.inr (Or.inr (ht w).symm))

theorem C2_mem_Tset {a b : ℕ} (m : Fin a × Fin b → ℕ) (z : Equiv.Perm (Sh m) × Equiv.Perm (Sh m)) :
    z ∈ Tset m ↔ (∀ x, (z.1 x).1.1 = x.1.1 ∧ (z.2 x).1.2 = x.1.2) ∧ C2_conn z.1 z.2 := by
  unfold Tset C2_conn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem C2_card_prod {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (T : Finset X)
    (P : X → Y → Prop) [∀ x, DecidablePred (P x)] (c : ℕ)
    (hc : ∀ x ∈ T, (Finset.univ.filter (P x)).card = c) :
    (Finset.univ.filter (fun y : X × Y => y.1 ∈ T ∧ P y.1 y.2)).card = T.card * c := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc ∑ x, ∑ y, (if x ∈ T ∧ P x y then 1 else 0) = ∑ x, (if x ∈ T then c else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases hx : x ∈ T
        · rw [← hc x hx, Finset.card_filter]
          simp only [hx, true_and, ↓reduceIte]
        · simp only [hx, false_and, ↓reduceIte, Finset.sum_const_zero]
    _ = T.card * c := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

theorem C2_gauge {Q : Type*} {l : ℕ} (sb tb : Equiv.Perm Q) (va vb c : Q → ZMod l)
    (hc : C2_conn (C2_lift sb va) (C2_lift tb vb)) :
    C2_conn (C2_lift sb (fun q => va q + c (sb q) - c q))
      (C2_lift tb (fun q => vb q + c (tb q) - c q)) := by
  refine C2_conn_of_map (fun x : Q × ZMod l => (x.1, x.2 + c x.1))
    (fun y => ⟨(y.1, y.2 - c y.1), by simp⟩) _ _ _ _ (fun x => ?_) (fun x => ?_) hc
  · simp only [C2_lift_apply, Prod.mk.injEq, true_and]
    ring
  · simp only [C2_lift_apply, Prod.mk.injEq, true_and]
    ring

theorem C2_gauge_iff {Q : Type*} {l : ℕ} (sb tb : Equiv.Perm Q) (va vb c : Q → ZMod l) :
    C2_conn (C2_lift sb (fun q => va q + c (sb q) - c q))
      (C2_lift tb (fun q => vb q + c (tb q) - c q)) ↔ C2_conn (C2_lift sb va) (C2_lift tb vb) := by
  refine ⟨fun hc => ?_, C2_gauge sb tb va vb c⟩
  have := C2_gauge sb tb _ _ (fun q => -c q) hc
  convert this using 3 <;> ring

theorem C2_gcd2_mem {l : ℕ} (H : AddSubgroup (ZMod l)) (x y : ℕ) (hx : ((x : ℕ) : ZMod l) ∈ H)
    (hy : ((y : ℕ) : ZMod l) ∈ H) : ((Nat.gcd x y : ℕ) : ZMod l) ∈ H := by
  have key : (((Nat.gcd x y : ℕ) : ℤ) : ZMod l) ∈ H := by
    rw [Nat.gcd_eq_gcd_ab, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, mul_comm ((x : ℕ) : ZMod l), mul_comm ((y : ℕ) : ZMod l),
      ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact H.add_mem (H.zsmul_mem hx _) (H.zsmul_mem hy _)
  exact_mod_cast key

theorem C2_gcd_mem {l : ℕ} (H : AddSubgroup (ZMod l)) {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i ∈ s, ((g i : ℕ) : ZMod l) ∈ H) : ((s.gcd g : ℕ) : ZMod l) ∈ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.gcd_insert]
    exact C2_gcd2_mem H _ _ (hg i (Finset.mem_insert_self i s))
      (ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)))

theorem C2_gcd_closure {l r : ℕ} (hl : 0 < l) (f : Fin r → ZMod l) :
    AddSubgroup.closure (Set.range f) = ⊤ ↔
      Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) = 1 := by
  have : NeZero l := ⟨hl.ne'⟩
  have hdH : ((Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) : ℕ) : ZMod l) ∈
      AddSubgroup.closure (Set.range f) := by
    refine C2_gcd2_mem _ _ _ (by rw [ZMod.natCast_self]; exact AddSubgroup.zero_mem _) ?_
    refine C2_gcd_mem _ _ _ (fun i _ => ?_)
    rw [ZMod.natCast_zmod_val]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  constructor
  · intro htop
    have h1 : (1 : ZMod l) ∈ AddSubgroup.closure (Set.range f) := by
      rw [htop]
      exact AddSubgroup.mem_top 1
    have hle : AddSubgroup.closure (Set.range f) ≤
        AddSubgroup.zmultiples ((Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) : ℕ) : ZMod l) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := (Nat.gcd_dvd_right l _).trans (Finset.gcd_dvd (Finset.mem_univ i) :
        Finset.univ.gcd (fun i => (f i).val) ∣ (f i).val)
      refine ⟨(k : ℤ), ?_⟩
      dsimp only
      rw [← ZMod.natCast_zmod_val (f i), hk, zsmul_eq_mul]
      push_cast
      ring
    obtain ⟨k, hk⟩ := hle h1
    dsimp only at hk
    rw [zsmul_eq_mul] at hk
    have h2 : (((k * (Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) : ℕ) - 1 : ℤ)) : ZMod l) = 0 := by
      push_cast
      rw [hk, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have hdl : ((Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) : ℕ) : ℤ) ∣ (l : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_left _ _
    have h3 := Int.dvd_sub (dvd_mul_left _ k) (hdl.trans h2)
    rw [sub_sub_cancel] at h3
    have h4 : Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) ∣ 1 := by exact_mod_cast h3
    exact Nat.dvd_one.mp h4
  · intro hd
    rw [hd, Nat.cast_one] at hdH
    rw [eq_top_iff]
    intro x _
    rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
    exact AddSubgroup.nsmul_mem _ hdH _

theorem C2_Jf_eq {l r : ℕ} [NeZero l] :
    Jf l r = (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      (Finset.univ.filter (fun f : Fin r → ZMod l =>
        AddSubgroup.closure (Set.range f) = ⊤)).card) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  unfold Jf
  refine Finset.card_bij (fun f _ => (f : Fin r → ZMod (l' + 1))) ?_ ?_ ?_
  · intro f hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (C2_gcd_closure hl f).2 (Finset.mem_filter.1 hf).2⟩
  · intro f _ g _ hfg
    exact hfg
  · intro g hg
    exact ⟨(g : Fin r → Fin (l' + 1)),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (C2_gcd_closure hl g).1 (Finset.mem_filter.1 hg).2⟩, rfl⟩

theorem V2_rtg_symm {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (hR _ _ hst) ih

theorem V2_conn_iff {l : ℕ} {Q : Type*} (sb tb : Equiv.Perm Q) (r : Q) (d : Q → ℕ) (par : Q → Q)
    (va vb : Q → ZMod l) (hd : ∀ q, q ≠ r → d (par q) < d q)
    (htree : ∀ q, q ≠ r → ∃ e : Bool × Q, (if e.1 then vb e.2 else va e.2) = 0 ∧
      ((e.2 = q ∧ (if e.1 then tb e.2 else sb e.2) = par q) ∨
       (e.2 = par q ∧ (if e.1 then tb e.2 else sb e.2) = q))) :
    C2_conn (C2_lift sb va) (C2_lift tb vb) ↔
      AddSubgroup.closure (Set.range va ∪ Set.range vb) = ⊤ := by
  have hva : ∀ q, va q ∈ AddSubgroup.closure (Set.range va ∪ Set.range vb) :=
    fun q => AddSubgroup.subset_closure (Or.inl ⟨q, rfl⟩)
  have hvb : ∀ q, vb q ∈ AddSubgroup.closure (Set.range va ∪ Set.range vb) :=
    fun q => AddSubgroup.subset_closure (Or.inr ⟨q, rfl⟩)
  constructor
  · intro hc
    have h2 := C2_conn_of_map
      (fun x : Q × ZMod l => (QuotientAddGroup.mk x.2 :
        ZMod l ⧸ AddSubgroup.closure (Set.range va ∪ Set.range vb)))
      (fun y => by
        obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact ⟨(r, z), rfl⟩) _ _ (Equiv.refl _) (Equiv.refl _)
      (fun x => by
        simp only [C2_lift_apply, Equiv.refl_apply]
        rw [QuotientAddGroup.eq]
        have : -(x.2 + va x.1) + x.2 = -va x.1 := by abel
        rw [this]
        exact AddSubgroup.neg_mem _ (hva x.1))
      (fun x => by
        simp only [C2_lift_apply, Equiv.refl_apply]
        rw [QuotientAddGroup.eq]
        have : -(x.2 + vb x.1) + x.2 = -vb x.1 := by abel
        rw [this]
        exact AddSubgroup.neg_mem _ (hvb x.1)) hc
    have hrefl : ∀ a b : ZMod l ⧸ AddSubgroup.closure (Set.range va ∪ Set.range vb),
        Relation.ReflTransGen (fun v w => (Equiv.refl _) v = w ∨ (Equiv.refl _) v = w ∨
          (Equiv.refl _) w = v ∨ (Equiv.refl _) w = v) a b → a = b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hst ih =>
        rcases hst with h | h | h | h <;> simp only [Equiv.refl_apply] at h <;> rw [ih, h]
    rw [eq_top_iff]
    intro z _
    have h4 := hrefl _ _ (h2 (QuotientAddGroup.mk z) (QuotientAddGroup.mk 0))
    have h5 := QuotientAddGroup.eq.mp h4
    simpa using AddSubgroup.neg_mem _ h5
  · intro htop
    have hsymm : ∀ v w : Q × ZMod l, (C2_lift sb va v = w ∨ C2_lift tb vb v = w ∨
        C2_lift sb va w = v ∨ C2_lift tb vb w = v) → (C2_lift sb va w = v ∨ C2_lift tb vb w = v ∨
        C2_lift sb va v = w ∨ C2_lift tb vb v = w) := by
      intro v w h
      rcases h with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hL : ∀ n, ∀ q, d q = n → ∀ i, Relation.ReflTransGen
        (fun v w => C2_lift sb va v = w ∨ C2_lift tb vb v = w ∨ C2_lift sb va w = v ∨
          C2_lift tb vb w = v) (q, i) (r, i) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro q hq i
        by_cases hqr : q = r
        · subst hqr
          exact Relation.ReflTransGen.refl
        obtain ⟨⟨b, x⟩, h1, h2⟩ := htree q hqr
        refine Relation.ReflTransGen.head ?_
          (ih (d (par q)) (by have := hd q hqr; omega) (par q) rfl i)
        cases b <;> rcases h2 with ⟨rfl, h4⟩ | ⟨rfl, h4⟩ <;> simp at h1 h4
        · exact Or.inl (by simp [h1, h4])
        · exact Or.inr (Or.inr (Or.inl (by simp [h1, h4])))
        · exact Or.inr (Or.inl (by simp [h1, h4]))
        · exact Or.inr (Or.inr (Or.inr (by simp [h1, h4])))
    have hK : ∀ x ∈ AddSubgroup.closure (Set.range va ∪ Set.range vb), ∀ i,
        Relation.ReflTransGen (fun v w => C2_lift sb va v = w ∨ C2_lift tb vb v = w ∨
          C2_lift sb va w = v ∨ C2_lift tb vb w = v) (r, i) (r, i + x) := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        intro i
        rcases hx with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact (V2_rtg_symm hsymm (hL _ q rfl i)).trans
            (Relation.ReflTransGen.head (Or.inl rfl) (hL _ (sb q) rfl (i + va q)))
        · exact (V2_rtg_symm hsymm (hL _ q rfl i)).trans
            (Relation.ReflTransGen.head (Or.inr (Or.inl rfl)) (hL _ (tb q) rfl (i + vb q)))
      | zero =>
        intro i
        rw [add_zero]
      | add x y _ _ hx hy =>
        intro i
        rw [← add_assoc]
        exact (hx i).trans (hy (i + x))
      | neg x _ hx =>
        intro i
        have h6 := hx (i + -x)
        rw [neg_add_cancel_right] at h6
        exact V2_rtg_symm hsymm h6
    intro x y
    have h1 := (hL _ x.1 rfl x.2).trans (hK (y.2 - x.2) (by rw [htop]; exact AddSubgroup.mem_top _) x.2)
    have h7 : x.2 + (y.2 - x.2) = y.2 := by abel
    rw [h7] at h1
    exact h1.trans (V2_rtg_symm hsymm (hL _ y.1 rfl y.2))

theorem V2_tree {Q : Type*} [Fintype Q] (sb tb : Equiv.Perm Q) (hc : C2_conn sb tb) (r : Q) :
    ∃ (d : Q → ℕ) (par : Q → Q) (τ : Q → Bool × Q), ∀ q, q ≠ r → d (par q) < d q ∧
      (((τ q).2 = q ∧ (if (τ q).1 then tb (τ q).2 else sb (τ q).2) = par q) ∨
       ((τ q).2 = par q ∧ (if (τ q).1 then tb (τ q).2 else sb (τ q).2) = q)) := by
  classical
  have : Nonempty Q := ⟨r⟩
  set G := SimpleGraph.fromRel (fun x y : Q => sb x = y ∨ tb x = y) with hG
  have hreach : ∀ q, G.Reachable q r := by
    intro q
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ a b, Relation.ReflTransGen
        (fun v w => sb v = w ∨ tb v = w ∨ sb w = v ∨ tb w = v) a b →
        Relation.ReflTransGen G.Adj a b := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b' c' _ hst ih =>
        by_cases hbc : b' = c'
        · subst hbc
          exact ih
        · refine ih.tail ?_
          rw [hG, SimpleGraph.fromRel_adj]
          refine ⟨hbc, ?_⟩
          rcases hst with h | h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
    exact key q r (hc q r)
  have key : ∀ q, q ≠ r → ∃ p : Q, ∃ e : Bool × Q, G.dist p r < G.dist q r ∧
      ((e.2 = q ∧ (if e.1 then tb e.2 else sb e.2) = p) ∨
        (e.2 = p ∧ (if e.1 then tb e.2 else sb e.2) = q)) := by
    intro q hq
    obtain ⟨w, hw⟩ := (hreach q).exists_walk_length_eq_dist
    revert hw
    cases w with
    | nil =>
      intro _
      exact absurd rfl hq
    | @cons _ p _ hadj w' =>
      intro hw
      refine ⟨p, ?_⟩
      have hlt : G.dist p r < G.dist q r := by
        have := SimpleGraph.dist_le w'
        rw [SimpleGraph.Walk.length_cons] at hw
        omega
      rw [hG, SimpleGraph.fromRel_adj] at hadj
      obtain ⟨_, h | h⟩ := hadj
      · rcases h with h | h
        · exact ⟨(false, q), hlt, Or.inl ⟨rfl, by simpa using h⟩⟩
        · exact ⟨(true, q), hlt, Or.inl ⟨rfl, by simpa using h⟩⟩
      · rcases h with h | h
        · exact ⟨(false, p), hlt, Or.inr ⟨rfl, by simpa using h⟩⟩
        · exact ⟨(true, p), hlt, Or.inr ⟨rfl, by simpa using h⟩⟩
  choose! par τ hpar hτ using key
  exact ⟨fun q => G.dist q r, par, τ, fun q hq => ⟨hpar q hq, hτ q hq⟩⟩

theorem C2V_main {l : ℕ} [NeZero l] (Q : Type) [Fintype Q] [DecidableEq Q] (hQ : Nonempty Q)
    (sb tb : Equiv.Perm Q) (hc : C2_conn sb tb) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (Finset.univ.filter (fun v : (Q → ZMod l) × (Q → ZMod l) =>
        C2_conn (C2_lift sb v.1) (C2_lift tb v.2))).card) =
    l ^ (Fintype.card Q - 1) * (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      (Finset.univ.filter (fun f : Fin (Fintype.card Q + 1) → ZMod l =>
        AddSubgroup.closure (Set.range f) = ⊤)).card) := by
  classical
  obtain ⟨r⟩ := hQ
  obtain ⟨d, par, τ, hτ⟩ := V2_tree sb tb hc r
  try dsimp only
  have hk : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨r⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : {q // q ≠ r} → Bool × Q, ∀ q, τ' q = τ q.1 := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective τ' := by
    rintro ⟨q, hq⟩ ⟨q', hq'⟩ he
    rw [hτ', hτ'] at he
    obtain ⟨hd1, h1⟩ := hτ q hq
    obtain ⟨hd2, h2⟩ := hτ q' hq'
    rw [he] at h1
    refine Subtype.ext ?_
    show q = q'
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact a1.symm.trans a2
    · exfalso
      have e1 : q = par q' := a1.symm.trans a2
      have e2 : par q = q' := b1.symm.trans b2
      rw [← e1] at hd2
      rw [e2] at hd1
      omega
    · exfalso
      have e1 : par q = q' := a1.symm.trans a2
      have e2 : q = par q' := b1.symm.trans b2
      rw [e1] at hd1
      rw [← e2] at hd2
      omega
    · exact b1.symm.trans b2
  obtain ⟨g, hg⟩ : ∃ g : ({e : Bool × Q // e ∉ Set.range τ'} → ZMod l) → Bool × Q → ZMod l,
      ∀ w e, g w e = if h : e ∈ Set.range τ' then 0 else w ⟨e, h⟩ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ({q // q ≠ r} → ZMod l) → Q → ZMod l,
      (∀ c, ch c r = 0) ∧ ∀ c (q : {q // q ≠ r}), ch c q.1 = c q :=
    ⟨fun c q => if h : q = r then 0 else c ⟨q, h⟩, fun c => by simp,
      fun c q => by simp [q.2]⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ({q // q ≠ r} → ZMod l) × ({e : Bool × Q // e ∉ Set.range τ'} → ZMod l) →
      (Q → ZMod l) × (Q → ZMod l), ∀ x, Ψ x = ((fun q => g x.2 (false, q) + ch x.1 (sb q) - ch x.1 q),
        (fun q => g x.2 (true, q) + ch x.1 (tb q) - ch x.1 q)) := ⟨_, fun _ => rfl⟩
  have hev : ∀ x (e : Bool × Q), (if e.1 then (Ψ x).2 e.2 else (Ψ x).1 e.2) =
      g x.2 e + ch x.1 (if e.1 then tb e.2 else sb e.2) - ch x.1 e.2 := by
    rintro x ⟨b, q⟩
    cases b <;> simp [hΨ]
  have hgev : ∀ w (e : Bool × Q), (if e.1 then g w (true, e.2) else g w (false, e.2)) = g w e := by
    rintro w ⟨b, y⟩
    cases b <;> simp
  have hΨinj : Function.Injective Ψ := by
    rintro ⟨c, w⟩ ⟨c', w'⟩ hx
    have hE : ∀ e : Bool × Q, g w e + ch c (if e.1 then tb e.2 else sb e.2) - ch c e.2 =
        g w' e + ch c' (if e.1 then tb e.2 else sb e.2) - ch c' e.2 := by
      intro e
      have h1 := hev (c, w) e
      have h2 := hev (c', w') e
      rw [hx] at h1
      exact h1.symm.trans h2
    have hcq : ∀ n, ∀ q, d q = n → ch c q = ch c' q := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro q hq
        by_cases hqr : q = r
        · subst hqr
          rw [hch.1, hch.1]
        have hp := ih _ (by have := (hτ q hqr).1; omega) (par q) rfl
        have hT : τ q ∈ Set.range τ' := ⟨⟨q, hqr⟩, hτ' _⟩
        have h0 := hE (τ q)
        simp only [hg, dif_pos hT, zero_add] at h0
        rcases (hτ q hqr).2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rw [b1, a1] at h0
        · linear_combination hp - h0
        · linear_combination h0 + hp
    have hcc : ∀ q, ch c q = ch c' q := fun q => hcq _ q rfl
    have hc' : c = c' := by
      funext q
      rw [← hch.2 c q, ← hch.2 c' q, hcc]
    have hw' : w = w' := by
      funext x
      rcases x with ⟨e, he⟩
      have h0 := hE e
      simp only [hg, dif_neg he, hcc] at h0
      linear_combination h0
    rw [hc', hw']
  have hcardQ' : Fintype.card {q // q ≠ r} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  have hcardT : Fintype.card {e : Bool × Q // e ∈ Set.range τ'} = Fintype.card Q - 1 := by
    rw [← hcardQ']
    convert (Fintype.card_congr (Equiv.ofInjective τ' hinj)).symm using 1
  have hcardN : Fintype.card {e : Bool × Q // e ∉ Set.range τ'} = Fintype.card Q + 1 := by
    rw [Fintype.card_subtype_compl, hcardT, Fintype.card_prod, Fintype.card_bool]
    omega
  have hΨbij : Function.Bijective Ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hΨinj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, hcardN, hcardQ']
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hconn : ∀ x, C2_conn (C2_lift sb (Ψ x).1) (C2_lift tb (Ψ x).2) ↔
      AddSubgroup.closure (Set.range x.2) = ⊤ := by
    intro x
    rw [hΨ]
    refine (C2_gauge_iff sb tb (fun q => g x.2 (false, q)) (fun q => g x.2 (true, q))
      (ch x.1)).trans ?_
    refine (V2_conn_iff sb tb r d par (fun q => g x.2 (false, q)) (fun q => g x.2 (true, q))
      (fun q hq => (hτ q hq).1) ?_).trans ?_
    · intro q hq
      refine ⟨τ q, ?_, (hτ q hq).2⟩
      have hT : τ q ∈ Set.range τ' := ⟨⟨q, hq⟩, hτ' _⟩
      show (if (τ q).1 then g x.2 (true, (τ q).2) else g x.2 (false, (τ q).2)) = 0
      rw [hgev, hg, dif_pos hT]
    have hcl : AddSubgroup.closure (Set.range (fun q => g x.2 (false, q)) ∪
        Set.range (fun q => g x.2 (true, q))) = AddSubgroup.closure (Set.range x.2) := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        have h0 : ∀ e, g x.2 e ∈ AddSubgroup.closure (Set.range x.2) := by
          intro e
          rw [hg]
          split_ifs with h
          · exact AddSubgroup.zero_mem _
          · exact AddSubgroup.subset_closure ⟨_, rfl⟩
        rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
        · exact h0 _
        · exact h0 _
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨⟨⟨b, q⟩, he⟩, rfl⟩
        have h1 : x.2 ⟨(b, q), he⟩ = g x.2 (b, q) := by rw [hg, dif_neg he]
        rw [h1]
        cases b
        · exact AddSubgroup.subset_closure (Or.inl ⟨q, rfl⟩)
        · exact AddSubgroup.subset_closure (Or.inr ⟨q, rfl⟩)
    rw [hcl]
  obtain ⟨eN⟩ : Nonempty ({e : Bool × Q // e ∉ Set.range τ'} ≃ Fin (Fintype.card Q + 1)) :=
    ⟨Fintype.equivFinOfCardEq hcardN⟩
  have hstep1 : (Finset.univ.filter (fun x : ({q // q ≠ r} → ZMod l) ×
      ({e : Bool × Q // e ∉ Set.range τ'} → ZMod l) =>
        AddSubgroup.closure (Set.range x.2) = ⊤)).card =
      (Finset.univ.filter (fun v : (Q → ZMod l) × (Q → ZMod l) =>
        C2_conn (C2_lift sb v.1) (C2_lift tb v.2))).card := by
    refine Finset.card_bij (fun x _ => Ψ x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hconn x).2 hx
    · intro x _ y _ h
      exact hΨinj h
    · intro v hv
      obtain ⟨x, rfl⟩ := hΨbij.2 v
      refine ⟨x, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (hconn x).1 hv
  have hprod : (Finset.univ.filter (fun x : ({q // q ≠ r} → ZMod l) ×
      ({e : Bool × Q // e ∉ Set.range τ'} → ZMod l) =>
        AddSubgroup.closure (Set.range x.2) = ⊤)) = Finset.univ ×ˢ (Finset.univ.filter
          (fun w : {e : Bool × Q // e ∉ Set.range τ'} → ZMod l =>
            AddSubgroup.closure (Set.range w) = ⊤)) := by
    ext x
    simp
  have hstep3 : (Finset.univ.filter
          (fun w : {e : Bool × Q // e ∉ Set.range τ'} → ZMod l =>
            AddSubgroup.closure (Set.range w) = ⊤)).card = (Finset.univ.filter
          (fun f : Fin (Fintype.card Q + 1) → ZMod l =>
            AddSubgroup.closure (Set.range f) = ⊤)).card := by
    refine Finset.card_bij (fun w _ => w ∘ eN.symm) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [Function.Surjective.range_comp eN.symm.surjective]
      exact hw
    · intro w _ w' _ h
      funext n
      have := congrFun h (eN n)
      simpa using this
    · intro f hf
      refine ⟨f ∘ eN, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        rw [Function.Surjective.range_comp eN.surjective]
        exact hf
      · funext n
        simp
  have hfinal : (Finset.univ.filter (fun v : (Q → ZMod l) × (Q → ZMod l) =>
        C2_conn (C2_lift sb v.1) (C2_lift tb v.2))).card = l ^ (Fintype.card Q - 1) *
      (Finset.univ.filter (fun f : Fin (Fintype.card Q + 1) → ZMod l =>
        AddSubgroup.closure (Set.range f) = ⊤)).card := by
    rw [← hstep1, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, ZMod.card,
      hcardQ', hstep3]
  convert hfinal

theorem lemC2 {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) (h : Equiv.Perm (Sh n))
    (hh : h ∈ Hset n) (l : ℕ) (hl : 0 < l) (hu : Unif h l) :
    fixC n h = (Tset (fun p => n p / l)).card * l ^ ((∑ p, n p) / l - 1) * Jf l ((∑ p, n p) / l + 1) := by
  classical
  have hh' : ∀ x, (h x).1 = x.1 := by
    intro x
    unfold Hset at hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact hh x
  obtain ⟨e, he1, he2⟩ := C2_equiv n h hh' l hl hu
  have : NeZero l := ⟨hl.ne'⟩
  have hk : Fintype.card (Sh (fun p => n p / l)) = (∑ p, n p) / l := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod, ZMod.card, Fintype.card_sigma] at this
    simp only [Fintype.card_fin] at this
    rw [this, Nat.mul_div_cancel _ hl]
  rw [← hk]
  have hvolt_gen : ∀ (Q : Type) [Fintype Q] [DecidableEq Q], Nonempty Q →
      ∀ sb tb : Equiv.Perm Q, C2_conn sb tb →
      (Finset.univ.filter (fun v : (Q → ZMod l) × (Q → ZMod l) =>
        C2_conn (C2_lift sb v.1) (C2_lift tb v.2))).card =
      l ^ (Fintype.card Q - 1) * Jf l (Fintype.card Q + 1) := by
    intro Q _ _ hQ sb tb hc
    rw [C2_Jf_eq]
    convert C2V_main Q hQ sb tb hc using 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : Nonempty (Sh (fun p => n p / l)) := by
    have hpos : 0 < Fintype.card (Sh n) := by
      rw [Fintype.card_sigma]
      simpa using hN
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 hpos
    exact ⟨(e x).1⟩
  have hvolt : ∀ z ∈ Tset (fun p => n p / l),
      (Finset.univ.filter (fun v : (Sh (fun p => n p / l) → ZMod l) × (Sh (fun p => n p / l) → ZMod l) =>
        C2_conn (C2_lift z.1 v.1) (C2_lift z.2 v.2))).card =
      l ^ (Fintype.card (Sh (fun p => n p / l)) - 1) * Jf l (Fintype.card (Sh (fun p => n p / l)) + 1) :=
    fun z hz => hvolt_gen _ hne z.1 z.2 ((C2_mem_Tset _ z).1 hz).2
  let cj : Equiv.Perm (Sh (fun p => n p / l) × ZMod l) → Equiv.Perm (Sh n) :=
    fun g => (e.trans g).trans e.symm
  have hcj : ∀ g x, e (cj g x) = g (e x) := fun g x => by simp [cj]
  have hcell : ∀ (sb : Equiv.Perm (Sh (fun p => n p / l))) (va : Sh (fun p => n p / l) → ZMod l) x,
      (cj (C2_lift sb va) x).1 = (sb (e x).1).1 := fun sb va x => by
    rw [← he1 (cj _ x), hcj]
    rfl
  have hconn_iff : ∀ g g', C2_conn (cj g) (cj g') ↔ C2_conn g g' := by
    intro g g'
    constructor
    · exact C2_conn_of_map e e.surjective _ _ g g' (hcj g) (hcj g')
    · exact C2_conn_of_map e.symm e.symm.surjective g g' _ _ (fun w => by simp [cj])
        (fun w => by simp [cj])
  have hproj : ∀ (sb tb : Equiv.Perm (Sh (fun p => n p / l))) (va vb : Sh (fun p => n p / l) → ZMod l),
      C2_conn (C2_lift sb va) (C2_lift tb vb) → C2_conn sb tb := fun sb tb va vb hc =>
    C2_conn_of_map Prod.fst (fun q => ⟨(q, 0), rfl⟩) _ _ sb tb (fun w => rfl) (fun w => rfl) hc
  have hcomm : ∀ (sb : Equiv.Perm (Sh (fun p => n p / l))) (va : Sh (fun p => n p / l) → ZMod l),
      h * cj (C2_lift sb va) = cj (C2_lift sb va) * h := by
    intro sb va
    refine Equiv.ext fun x => e.injective ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he2, hcj, hcj, he2, C2_lift_comm]
  have hform : ∀ s : Equiv.Perm (Sh n), h * s = s * h →
      ∃ sb va, s = cj (C2_lift sb va) := by
    intro s hc
    have hcs : ∀ y, s (h y) = h (s y) := fun y => by
      have := congrArg (fun f : Equiv.Perm (Sh n) => f y) hc
      simp only [Equiv.Perm.mul_apply] at this
      exact this.symm
    obtain ⟨sb, va, hsb⟩ := C2_comm_form ((e.symm.trans s).trans e) (fun w => by
      simp only [Equiv.trans_apply]
      have hw : e.symm (w.1, w.2 + 1) = h (e.symm w) := by
        rw [e.symm_apply_eq, he2, e.apply_symm_apply]
      rw [hw, hcs, he2])
    refine ⟨sb, va, ?_⟩
    rw [← hsb]
    refine Equiv.ext fun x => ?_
    simp [cj]
  let Φ : (Equiv.Perm (Sh (fun p => n p / l)) × Equiv.Perm (Sh (fun p => n p / l))) ×
      ((Sh (fun p => n p / l) → ZMod l) × (Sh (fun p => n p / l) → ZMod l)) →
      Equiv.Perm (Sh n) × Equiv.Perm (Sh n) :=
    fun y => (cj (C2_lift y.1.1 y.2.1), cj (C2_lift y.1.2 y.2.2))
  have hΦinj : Function.Injective Φ := by
    rintro ⟨⟨sb, tb⟩, ⟨va, vb⟩⟩ ⟨⟨sb', tb'⟩, ⟨va', vb'⟩⟩ hy
    simp only [Φ, Prod.mk.injEq] at hy
    have hc : ∀ g g', cj g = cj g' → g = g' := by
      intro g g' hg
      refine Equiv.ext fun w => ?_
      have := congrArg (fun f => e (f (e.symm w))) hg
      simpa [hcj] using this
    obtain ⟨h1, h2⟩ := C2_lift_inj (hc _ _ hy.1)
    obtain ⟨h3, h4⟩ := C2_lift_inj (hc _ _ hy.2)
    subst h1 h2 h3 h4
    rfl
  have hfix : fixC n h = ((Finset.univ.filter (fun y : (Equiv.Perm (Sh (fun p => n p / l)) ×
      Equiv.Perm (Sh (fun p => n p / l))) ×
      ((Sh (fun p => n p / l) → ZMod l) × (Sh (fun p => n p / l) → ZMod l)) =>
      y.1 ∈ Tset (fun p => n p / l) ∧ C2_conn (C2_lift y.1.1 y.2.1) (C2_lift y.1.2 y.2.2))).image Φ).card := by
    unfold fixC
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz, hc⟩
      obtain ⟨s, t⟩ := z
      obtain ⟨sb, va, rfl⟩ := hform s hc.1
      obtain ⟨tb, vb, rfl⟩ := hform t hc.2
      rw [C2_mem_Tset] at hz
      refine ⟨((sb, tb), (va, vb)), ⟨?_, hconn_iff _ _ |>.1 hz.2⟩, rfl⟩
      rw [C2_mem_Tset]
      refine ⟨fun q => ?_, hproj _ _ _ _ (hconn_iff _ _ |>.1 hz.2)⟩
      have h1 := hz.1 (e.symm (q, 0))
      rw [hcell, hcell, ← he1 (e.symm (q, 0)), e.apply_symm_apply] at h1
      exact h1
    · rintro ⟨⟨⟨sb, tb⟩, ⟨va, vb⟩⟩, hy, rfl⟩
      rw [C2_mem_Tset] at hy
      rw [C2_mem_Tset]
      refine ⟨⟨fun x => ?_, (hconn_iff _ _).2 hy.2⟩, hcomm _ _, hcomm _ _⟩
      show (cj (C2_lift sb va) x).1.1 = x.1.1 ∧ (cj (C2_lift tb vb) x).1.2 = x.1.2
      rw [hcell, hcell, ← he1 x]
      exact hy.1.1 (e x).1
  rw [hfix, Finset.card_image_of_injective _ hΦinj, mul_assoc,
    ← C2_card_prod (Tset (fun p => n p / l))
      (fun (z : Equiv.Perm (Sh (fun p => n p / l)) × Equiv.Perm (Sh (fun p => n p / l)))
        (v : (Sh (fun p => n p / l) → ZMod l) × (Sh (fun p => n p / l) → ZMod l)) =>
        C2_conn (C2_lift z.1 v.1) (C2_lift z.2 v.2)) _ hvolt]
  congr 1
  ext y
  simp only [Finset.mem_filter]

theorem U_iter_mem {α : Type*} (h : Equiv.Perm α) (s : Finset α) (hs : ∀ x, x ∈ s ↔ h x ∈ s)
    (x : α) (hx : x ∈ s) (i : ℕ) : h^[i] x ∈ s := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (hs _).1 ih

theorem U_dvd {α : Type*} [DecidableEq α] (h : Equiv.Perm α) (l : ℕ) (hl : 0 < l)
    (hu : ∀ x, Function.minimalPeriod h x = l) :
    ∀ s : Finset α, (∀ x, x ∈ s ↔ h x ∈ s) → l ∣ s.card := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · subst he
      simp
    · set O : Finset α := (Finset.range l).image (fun i => h^[i] x) with hO
      have hOs : O ⊆ s := by
        intro y hy
        rw [hO, Finset.mem_image] at hy
        obtain ⟨i, -, rfl⟩ := hy
        exact U_iter_mem h s hs x hx i
      have hxO : x ∈ O := by
        rw [hO, Finset.mem_image]
        exact ⟨0, Finset.mem_range.2 hl, rfl⟩
      have hper : h^[l] x = x := by
        have := Function.isPeriodicPt_minimalPeriod h x
        rw [hu x] at this
        exact this
      have hOc : O.card = l := by
        rw [hO, Finset.card_image_of_injOn, Finset.card_range]
        intro i hi j hj hij
        have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := h) (x := x)
        rw [hu x] at hinj
        exact hinj (Set.mem_Iio.2 (Finset.mem_range.1 (Finset.mem_coe.1 hi)))
          (Set.mem_Iio.2 (Finset.mem_range.1 (Finset.mem_coe.1 hj))) hij
      have hinv : ∀ y, y ∈ s \ O ↔ h y ∈ s \ O := by
        intro y
        have hyO : y ∈ O ↔ h y ∈ O := by
          constructor
          · intro hy
            rw [hO, Finset.mem_image] at hy ⊢
            obtain ⟨i, hi, rfl⟩ := hy
            rw [Finset.mem_range] at hi
            by_cases hil : i + 1 < l
            · exact ⟨i + 1, Finset.mem_range.2 hil, Function.iterate_succ_apply' _ _ _⟩
            · refine ⟨0, Finset.mem_range.2 hl, ?_⟩
              have hi1 : i + 1 = l := by omega
              rw [← Function.iterate_succ_apply' h i x, Nat.succ_eq_add_one, hi1, hper]
              rfl
          · intro hy
            rw [hO, Finset.mem_image] at hy ⊢
            obtain ⟨i, hi, hiy⟩ := hy
            rw [Finset.mem_range] at hi
            rcases Nat.eq_zero_or_pos i with h0 | hpos
            · subst h0
              refine ⟨l - 1, Finset.mem_range.2 (by omega), ?_⟩
              apply h.injective
              rw [← Function.iterate_succ_apply' h (l - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hl, hper]
              exact hiy
            · refine ⟨i - 1, Finset.mem_range.2 (by omega), ?_⟩
              apply h.injective
              rw [← Function.iterate_succ_apply' h (i - 1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
              exact hiy
        rw [Finset.mem_sdiff, Finset.mem_sdiff, hs y, hyO]
      have hlt : s \ O ⊂ s := Finset.sdiff_ssubset hOs ⟨x, hxO⟩
      have hd := ih (s \ O) hlt hinv
      rw [← Finset.card_sdiff_add_card_eq_card hOs, hOc]
      exact dvd_add hd (dvd_refl l)

theorem U_cell_card {a b : ℕ} (n : Fin a × Fin b → ℕ) (p : Fin a × Fin b) :
    (Finset.univ.filter (fun x : Sh n => x.1 = p)).card = n p := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype p), Fintype.card_fin]

theorem lemU {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) (h : Equiv.Perm (Sh n))
    (hh : h ∈ Hset n) (l : ℕ) (hl : 0 < l) (hu : Unif h l) :
    (∀ p, l ∣ n p) ∧ l ≤ ∑ p, n p := by
  have hc : ∀ x, (h x).1 = x.1 := by
    unfold Hset at hh
    exact ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).1 hh).2
  have hdiv : ∀ p, l ∣ n p := by
    intro p
    rw [← U_cell_card n p]
    apply U_dvd h l hl hu
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc x]
  refine ⟨hdiv, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, 0 < n p := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h0 : ∑ p, n p = 0 := Finset.sum_eq_zero (fun p _ => Nat.le_zero.mp (hcon p))
    omega
  calc l ≤ n p := Nat.le_of_dvd hp (hdiv p)
    _ ≤ ∑ q, n q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

theorem DH_mp_eq {α : Type*} [Fintype α] [DecidableEq α] (f : Equiv.Perm α) (x : α)
    (hx : f x ≠ x) : Function.minimalPeriod f x = (f.cycleOf x).support.card := by
  have hc := Equiv.Perm.isCycle_cycleOf f hx
  apply Nat.dvd_antisymm
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    show (⇑f)^[_] x = x
    rw [Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.cycleOf_pow_apply_self, ← hc.orderOf,
      pow_orderOf_eq_one]
    rfl
  · rw [← hc.orderOf, orderOf_dvd_iff_pow_eq_one,
      hc.pow_eq_one_iff' (x := x) (by rwa [Equiv.Perm.cycleOf_apply_self]),
      Equiv.Perm.cycleOf_pow_apply_self, ← Equiv.Perm.iterate_eq_pow]
    exact Function.isPeriodicPt_minimalPeriod f x

theorem DH_unif_iff {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) (l : ℕ)
    (hl : 2 ≤ l) (hd : l ∣ Fintype.card α) :
    Unif τ l ↔ τ.cycleType = Multiset.replicate (Fintype.card α / l) l := by
  constructor
  · intro hu
    have hne : ∀ x, τ x ≠ x := by
      intro x hx
      have h1 : Function.minimalPeriod τ x = 1 :=
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hx
      rw [hu x] at h1
      omega
    have hsupp : τ.support = Finset.univ := by
      ext x
      simp [Equiv.Perm.mem_support, hne x]
    have hall : ∀ b ∈ τ.cycleType, b = l := by
      intro b hb
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      have hc' : c ∈ τ.cycleFactorsFinset := hc
      obtain ⟨a, ha⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc').1.nonempty_support
      have hca : c = τ.cycleOf a := Equiv.Perm.cycle_is_cycleOf ha hc'
      subst hca
      simp only [Function.comp_apply]
      rw [← DH_mp_eq τ a (hne a), hu a]
    have hrep := Multiset.eq_replicate_of_mem hall
    have hsum := Equiv.Perm.sum_cycleType τ
    rw [hsupp, Finset.card_univ, hrep, Multiset.sum_replicate, smul_eq_mul] at hsum
    rw [hrep]
    congr 1
    rw [← hsum, Nat.mul_div_cancel _ (by omega)]
  · intro hct x
    have hsum := Equiv.Perm.sum_cycleType τ
    rw [hct, Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd] at hsum
    have hsupp : τ.support = Finset.univ := Finset.eq_univ_of_card _ hsum.symm
    have hx : x ∈ τ.support := by rw [hsupp]; exact Finset.mem_univ x
    rw [DH_mp_eq τ x (Equiv.Perm.mem_support.mp hx)]
    have hmem : (τ.cycleOf x).support.card ∈ τ.cycleType := by
      rw [Equiv.Perm.cycleType_def, Multiset.mem_map]
      exact ⟨τ.cycleOf x, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx, rfl⟩
    rw [hct] at hmem
    exact Multiset.eq_of_mem_replicate hmem

theorem DH_count {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ) (hl : 0 < l)
    (hd : l ∣ Fintype.card α) [DecidablePred (fun τ : Equiv.Perm α => Unif τ l)] :
    (Finset.univ.filter (fun τ : Equiv.Perm α => Unif τ l)).card *
      ((Fintype.card α / l).factorial * l ^ (Fintype.card α / l)) =
      (Fintype.card α).factorial := by
  classical
  rcases Nat.lt_or_ge l 2 with h1 | h2
  · have hl1 : l = 1 := by omega
    subst hl1
    have hf : (Finset.univ.filter (fun τ : Equiv.Perm α => Unif τ 1)) = {1} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Unif,
        Function.minimalPeriod_eq_one_iff_isFixedPt, Function.IsFixedPt]
      constructor
      · intro h; ext x; simp [h x]
      · rintro rfl x; rfl
    rw [hf, Finset.card_singleton, Nat.div_one, one_pow]
    ring
  · have hf : (Finset.univ.filter (fun τ : Equiv.Perm α => Unif τ l)) =
        (Finset.univ.filter (fun τ : Equiv.Perm α =>
          τ.cycleType = Multiset.replicate (Fintype.card α / l) l)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact DH_unif_iff τ l h2 hd
    rw [hf]
    have key := Equiv.Perm.card_of_cycleType_mul_eq α (Multiset.replicate (Fintype.card α / l) l)
    have hs : (Multiset.replicate (Fintype.card α / l) l).sum = Fintype.card α := by
      rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd]
    have hcond : (Multiset.replicate (Fintype.card α / l) l).sum ≤ Fintype.card α ∧
        ∀ a ∈ Multiset.replicate (Fintype.card α / l) l, 2 ≤ a :=
      ⟨hs.le, fun a ha => by rw [Multiset.eq_of_mem_replicate ha]; exact h2⟩
    split_ifs at key
    rw [← key, hs, Nat.sub_self, Nat.factorial_zero, one_mul, Multiset.prod_replicate,
      Multiset.toFinset_replicate]
    congr 1
    split_ifs with h0
    · rw [h0]; simp
    · rw [Finset.prod_singleton, Multiset.count_replicate_self]
      ring

theorem DH_iter {a b : ℕ} (n : Fin a × Fin b → ℕ) (σ : ∀ p, Equiv.Perm (Fin (n p)))
    (p : Fin a × Fin b) (i : Fin (n p)) (k : ℕ) :
    (⇑(Equiv.Perm.sigmaCongrRight σ))^[k] (⟨p, i⟩ : Sh n) = ⟨p, (⇑(σ p))^[k] i⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

theorem DH_mp_sigma {a b : ℕ} (n : Fin a × Fin b → ℕ) (σ : ∀ p, Equiv.Perm (Fin (n p)))
    (p : Fin a × Fin b) (i : Fin (n p)) :
    Function.minimalPeriod (Equiv.Perm.sigmaCongrRight σ) (⟨p, i⟩ : Sh n) =
      Function.minimalPeriod (σ p) i := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro k
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, DH_iter, Sigma.mk.inj_iff, heq_eq_eq,
    true_and]

theorem DH_unif_sigma {a b : ℕ} (n : Fin a × Fin b → ℕ) (σ : ∀ p, Equiv.Perm (Fin (n p)))
    (l : ℕ) : Unif (Equiv.Perm.sigmaCongrRight σ) l ↔ ∀ p, Unif (σ p) l := by
  constructor
  · intro h p i
    rw [← DH_mp_sigma n σ p i]
    exact h ⟨p, i⟩
  · rintro h ⟨p, i⟩
    rw [DH_mp_sigma n σ p i]
    exact h p i

theorem DH_inj {a b : ℕ} (n : Fin a × Fin b → ℕ) :
    Function.Injective (fun σ : (∀ p, Equiv.Perm (Fin (n p))) =>
      (Equiv.Perm.sigmaCongrRight σ : Equiv.Perm (Sh n))) :=
  fun _ _ h => Equiv.Perm.sigmaCongrRightHom_injective h

theorem DH_hset_card {a b : ℕ} (n : Fin a × Fin b → ℕ) : (Hset n).card = ∏ p, (n p).factorial := by
  classical
  have h1 : (Hset n).card = Fintype.card {g : Equiv.Perm (Sh n) // Sigma.fst ∘ g = Sigma.fst} := by
    rw [Fintype.card_subtype]
    unfold Hset
    congr 1
    ext g
    simp [funext_iff]
  rw [h1, DomMulAct.stabilizer_card]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Fintype.card_congr (Equiv.sigmaSubtype p), Fintype.card_fin]

theorem DH_hset_eq {a b : ℕ} (n : Fin a × Fin b → ℕ) :
    Hset n = Finset.univ.map ⟨_, DH_inj n⟩ := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro h hh
    rw [Finset.mem_map] at hh
    obtain ⟨σ, -, rfl⟩ := hh
    unfold Hset
    simp
  · rw [DH_hset_card, Finset.card_map, Finset.card_univ, Fintype.card_pi]
    refine le_of_eq (Finset.prod_congr rfl (fun p _ => ?_))
    rw [Fintype.card_perm, Fintype.card_fin]

theorem lemD {a b : ℕ} (n : Fin a × Fin b → ℕ) (l : ℕ) (hl : 0 < l) (hd : ∀ p, l ∣ n p) :
    (unifSet n l).card * ((∏ p, (n p / l).factorial) * l ^ ((∑ p, n p) / l)) =
      ∏ p, (n p).factorial := by
  classical
  have hu : (unifSet n l).card = ∏ p,
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin (n p)) => Unif τ l)).card := by
    unfold unifSet
    rw [DH_hset_eq, Finset.filter_map, Finset.card_map, ← Fintype.card_piFinset]
    congr 1
    ext σ
    simp [Fintype.mem_piFinset, DH_unif_sigma]
  have hsum : (∑ p, n p) / l = ∑ p, n p / l := by
    have : ∑ p, n p = l * ∑ p, n p / l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => (Nat.mul_div_cancel' (hd p)).symm)
    rw [this, Nat.mul_div_cancel_left _ hl]
  rw [hu, hsum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  have := DH_count (α := Fin (n p)) l hl (by rw [Fintype.card_fin]; exact hd p)
  simpa only [Fintype.card_fin] using this

theorem lemH {a b : ℕ} (n : Fin a × Fin b → ℕ) : (Hset n).card = ∏ p, (n p).factorial :=
  DH_hset_card n

theorem E_nonempty {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) : Nonempty (Sh n) := by
  by_contra hc
  apply Nat.lt_irrefl 0
  calc 0 < ∑ p, n p := hN
    _ = 0 := Finset.sum_eq_zero (fun p _ => by
      by_contra hp
      exact hc ⟨⟨p, ⟨0, Nat.pos_of_ne_zero hp⟩⟩⟩)

theorem E_unif_unique {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p)
    (h : Equiv.Perm (Sh n)) (l l' : ℕ) (hl : Unif h l) (hl' : Unif h l') : l = l' := by
  obtain ⟨x⟩ := E_nonempty n hN
  exact (hl x).symm.trans (hl' x)

theorem E_sum_split {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p)
    (D : Finset ℕ) (hD : ∀ l, l ∈ D ↔ l ∈ Finset.Icc 1 (∑ p, n p) ∧ ∀ p, l ∣ n p) :
    ∑ h ∈ Hset n, fixC n h = ∑ l ∈ D, ∑ h ∈ unifSet n l, fixC n h := by
  classical
  have hdisj : (D : Set ℕ).PairwiseDisjoint (unifSet n) := by
    intro l _ l' _ hne
    refine Finset.disjoint_left.2 (fun h h1 h2 => hne ?_)
    unfold unifSet at h1 h2
    exact E_unif_unique n hN h l l' (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  rw [← Finset.sum_biUnion hdisj]
  symm
  apply Finset.sum_subset
  · intro h hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨l, -, hl⟩ := hm
    unfold unifSet at hl
    exact (Finset.mem_filter.1 hl).1
  · intro h hh hnot
    by_contra hne
    have hpos : 0 < fixC n h := Nat.pos_of_ne_zero hne
    obtain ⟨l0, hl0, hu0⟩ := lemC1 n hN h hh hpos
    obtain ⟨hdiv, hle⟩ := lemU n hN h hh l0 hl0 hu0
    apply hnot
    rw [Finset.mem_biUnion]
    refine ⟨l0, (hD l0).2 ⟨Finset.mem_Icc.2 ⟨hl0, hle⟩, hdiv⟩, ?_⟩
    unfold unifSet
    exact Finset.mem_filter.2 ⟨hh, hu0⟩

theorem E_alg (cU T J P L k F : ℕ) (hl : 0 < L) (hP : 0 < P)
    (hF : cU * (P * (L ^ k * L)) = F) (hFp : 0 < F) :
    ((cU * (T * L ^ k * J) : ℕ) : ℚ) / (F : ℚ) = ((T : ℚ) * (J : ℚ)) / ((L : ℚ) * (P : ℚ)) := by
  subst hF
  have hcU : 0 < cU := by
    rcases Nat.eq_zero_or_pos cU with h | h
    · subst h
      simp at hFp
    · exact h
  have h1 : (0 : ℚ) < cU := by exact_mod_cast hcU
  have h2 : (0 : ℚ) < L := by exact_mod_cast hl
  have h3 : (0 : ℚ) < P := by exact_mod_cast hP
  push_cast
  rw [div_eq_div_iff (mul_pos h1 (mul_pos h3 (mul_pos (pow_pos h2 k) h2))).ne' (mul_pos h2 h3).ne']
  ring

theorem E_term {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p) (l : ℕ)
    (hl : 1 ≤ l) (hle : l ≤ ∑ p, n p) (hdiv : ∀ p, l ∣ n p) :
    ((∑ h ∈ unifSet n l, fixC n h : ℕ) : ℚ) / (∏ p, ((n p).factorial : ℚ)) =
      (((Tset (fun p => n p / l)).card : ℚ) * (Jf l ((∑ p, n p) / l + 1) : ℚ)) /
        ((l : ℚ) * (∏ p, ((n p / l).factorial : ℚ))) := by
  have hl0 : 0 < l := hl
  have hsum : ∑ h ∈ unifSet n l, fixC n h =
      (unifSet n l).card * ((Tset (fun p => n p / l)).card * l ^ ((∑ p, n p) / l - 1) *
        Jf l ((∑ p, n p) / l + 1)) := by
    apply Finset.sum_const_nat
    intro h hm
    classical
    unfold unifSet at hm
    have hm' := Finset.mem_filter.1 hm
    exact lemC2 n hN h hm'.1 l hl0 hm'.2
  have hDl := lemD n l hl0 hdiv
  have hk : 1 ≤ (∑ p, n p) / l := (Nat.one_le_div_iff hl0).2 hle
  have hpow : l ^ ((∑ p, n p) / l) = l ^ ((∑ p, n p) / l - 1) * l := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow] at hDl
  have hFp : 0 < ∏ p, (n p).factorial := Finset.prod_pos (fun p _ => Nat.factorial_pos _)
  have hPp : 0 < ∏ p, (n p / l).factorial := Finset.prod_pos (fun p _ => Nat.factorial_pos _)
  rw [← Nat.cast_prod, ← Nat.cast_prod, hsum]
  exact E_alg _ _ _ _ _ _ _ hl0 hPp hDl hFp

theorem E_main {a b : ℕ} (n : Fin a × Fin b → ℕ) (hN : 0 < ∑ p, n p)
    (D : Finset ℕ) (hD : ∀ l, l ∈ D ↔ l ∈ Finset.Icc 1 (∑ p, n p) ∧ ∀ p, l ∣ n p) :
    ((cntW n : ℕ) : ℚ) = ∑ l ∈ D,
      (((Tset (fun p => n p / l)).card : ℚ) * (Jf l ((∑ p, n p) / l + 1) : ℚ)) /
        ((l : ℚ) * (∏ p, ((n p / l).factorial : ℚ))) := by
  have hB := lemB n
  rw [← lemA n hN, lemH n, E_sum_split n hN D hD] at hB
  have hFp : (0 : ℚ) < ∏ p, ((n p).factorial : ℚ) :=
    Finset.prod_pos (fun p _ => by exact_mod_cast Nat.factorial_pos _)
  have hterm : ∀ l ∈ D, (((Tset (fun p => n p / l)).card : ℚ) *
        (Jf l ((∑ p, n p) / l + 1) : ℚ)) / ((l : ℚ) * (∏ p, ((n p / l).factorial : ℚ))) =
      ((∑ h ∈ unifSet n l, fixC n h : ℕ) : ℚ) / (∏ p, ((n p).factorial : ℚ)) := by
    intro l hl
    obtain ⟨hI, hdiv⟩ := (hD l).1 hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
    exact (E_term n hN l h1 h2 hdiv).symm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, eq_div_iff hFp.ne']
  exact_mod_cast hB

end PEqualNP.Outside.L_lib_2458

theorem PEqualNP.Outside.L_lib_2458 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (a b : Nat) (n : Fin a × Fin b → Nat), 0 < ∑ p, n p →
      let N := ∑ p, n p
      let S := (p : Fin a × Fin b) × Fin (n p)
      let W := Fin 9 → Equiv.Perm S
      let src : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,0]
      let dst : Fin 9 → Fin 8 := ![1,2,3,0,5,6,7,4,4]
      let good := Finset.univ.filter (fun w : W =>
        (∀ e x, (e.val < 4 → (w e x).1.1 = x.1.1) ∧
          (4 ≤ e.val → e.val < 8 → (w e x).1.2 = x.1.2)) ∧
        (∀ p, (Finset.univ.filter (fun x : S => (x.1.1,(w 8 x).1.2) = p)).card = n p) ∧
        let arc := fun (x y : Fin 8 × S) => ∃ e, x.1 = src e ∧ y.1 = dst e ∧ w e x.2 = y.2
        ∀ x y, Relation.ReflTransGen (fun v z => arc v z ∨ arc z v) x y)
      let orbit := fun (w : W) => Finset.univ.filter (fun v : W =>
        ∃ g : Fin 8 → Equiv.Perm S,
          (∀ z x, if z.val < 4 then (g z x).1.1 = x.1.1 else (g z x).1.2 = x.1.2) ∧
          ∀ e x, v e (g (src e) x) = g (dst e) (w e x))
      let C := fun (m : Fin a × Fin b → Nat) =>
        let Q := (p : Fin a × Fin b) × Fin (m p)
        (Finset.univ.filter (fun z : Equiv.Perm Q × Equiv.Perm Q =>
          (∀ x, (z.1 x).1.1 = x.1.1 ∧ (z.2 x).1.2 = x.1.2) ∧
          ∀ x y, Relation.ReflTransGen (fun v w =>
            z.1 v = w ∨ z.2 v = w ∨ z.1 w = v ∨ z.2 w = v) x y)).card
      let J := fun (l r : Nat) => (Finset.univ.filter (fun f : Fin r → Fin l =>
        Nat.gcd l (Finset.univ.gcd (fun i => (f i).val)) = 1)).card
      (((good.image orbit).card : Nat) : ℚ) =
        ∑ l ∈ (Finset.Icc 1 N).filter (fun l => ∀ p, l ∣ n p),
          let m := fun p => n p / l
          ((C m : ℚ) * (J l ((N/l)+1) : ℚ)) /
            ((l : ℚ) * (∏ p, (Nat.factorial (m p) : ℚ))) := by
  intro a b n hN N S W src dst good orbit C J
  exact PEqualNP.Outside.L_lib_2458.E_main n hN _ (fun l => by
    let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
    exact Finset.mem_filter)
