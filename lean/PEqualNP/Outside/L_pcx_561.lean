import Mathlib

namespace PEqualNP.Outside.L_pcx_561

open Finset

variable {n t : ℕ}

def shift (e : Fin t → Fin 3) : Equiv.Perm (Fin t × Fin 3) where
  toFun p := (p.1, p.2 + e p.1)
  invFun p := (p.1, p.2 - e p.1)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def rot (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaEmbedding (shift e) a

lemma rot_on (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) (h u) :
    rot a e (a (h, u)) = a (h, u + e h) := by
  unfold rot
  rw [Equiv.Perm.viaEmbedding_apply]
  rfl

lemma rot_off (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) (i) (hi : ∀ z, a z ≠ i) :
    rot a e i = i := by
  unfold rot
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
  rintro ⟨z, hz⟩
  exact hi z hz

lemma perm_ext (a : (Fin t × Fin 3) ↪ Fin n) (f g : Equiv.Perm (Fin n))
    (h1 : ∀ h u, f (a (h, u)) = g (a (h, u))) (h2 : ∀ i, (∀ z, a z ≠ i) → f i = g i) : f = g := by
  apply Equiv.ext
  intro i
  by_cases hi : ∃ z, a z = i
  · obtain ⟨⟨h, u⟩, rfl⟩ := hi
    exact h1 h u
  · exact h2 i (fun z hz => hi ⟨z, hz⟩)

lemma rot_mul (a : (Fin t × Fin 3) ↪ Fin n) (e f : Fin t → Fin 3) :
    rot a e * rot a f = rot a (fun h => e h + f h) := by
  apply perm_ext a
  · intro h u
    rw [Equiv.Perm.mul_apply, rot_on, rot_on, rot_on, add_assoc, add_comm (f h)]
  · intro i hi
    rw [Equiv.Perm.mul_apply, rot_off a f i hi, rot_off a e i hi, rot_off a _ i hi]

lemma rot_inj (a : (Fin t × Fin 3) ↪ Fin n) (e f : Fin t → Fin 3) (H : rot a e = rot a f) :
    e = f := by
  funext h
  have h1 : rot a e (a (h, 0)) = rot a f (a (h, 0)) := by rw [H]
  rw [rot_on, rot_on] at h1
  have := a.injective h1
  simpa using this

def dlt (c : Bool) : Fin 3 := if c then 1 else 2

def Good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n)
    (col : Fin t → Bool) : Prop :=
  ∀ h u, Q (a (h, u), π (a (h, u))) = col h ∧
    Q (a (h, u), π (a (h, u + dlt (col h)))) = !col h

noncomputable def cubeOf (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n)
    (col : Fin t → Bool) : Finset (Equiv.Perm (Fin n)) :=
  univ.image (fun x : Fin t → Bool => π * rot a (fun h => if x h then dlt (col h) else 0))

def IsCube (P : Finset (Fin n × Fin n)) (t : ℕ) (F : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n),
    (∀ h u, (a (h,u), σ (a (h,u))) ∈ P ∧ (a (h,u), σ (a (h,u+1))) ∉ P) ∧
    ∀ π : Equiv.Perm (Fin n), π ∈ F ↔ ∃ x : Fin t → Bool,
      (∀ i, (∀ z, a z ≠ i) → π i = σ i) ∧
      ∀ h u, π (a (h,u)) = σ (a (h, if x h then u+1 else u))

lemma mem_form (σ π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n) (x : Fin t → Bool) :
    ((∀ i, (∀ z, a z ≠ i) → π i = σ i) ∧
      ∀ h u, π (a (h,u)) = σ (a (h, if x h then u+1 else u))) ↔
    π = σ * rot a (fun h => if x h then 1 else 0) := by
  have key : ∀ h u, (σ * rot a (fun h => if x h then 1 else 0)) (a (h,u))
      = σ (a (h, if x h then u+1 else u)) := by
    intro h u
    rw [Equiv.Perm.mul_apply, rot_on]
    cases x h <;> simp
  have key2 : ∀ i, (∀ z, a z ≠ i) → (σ * rot a (fun h => if x h then 1 else 0)) i = σ i := by
    intro i hi
    rw [Equiv.Perm.mul_apply, rot_off _ _ _ hi]
  constructor
  · rintro ⟨h1, h2⟩
    apply perm_ext a
    · intro h u
      rw [key, h2]
    · intro i hi
      rw [key2 i hi, h1 i hi]
  · rintro rfl
    exact ⟨key2, key⟩

noncomputable def stdCube (σ : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n) :
    Finset (Equiv.Perm (Fin n)) :=
  univ.image (fun y : Fin t → Bool => σ * rot a (fun h => if y h then 1 else 0))

lemma isCube_iff (P : Finset (Fin n × Fin n)) (F : Finset (Equiv.Perm (Fin n))) :
    IsCube P t F ↔ ∃ (σ : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n),
      (∀ h u, (a (h,u), σ (a (h,u))) ∈ P ∧ (a (h,u), σ (a (h,u+1))) ∉ P) ∧ F = stdCube σ a := by
  unfold IsCube
  refine exists_congr fun σ => exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · intro H
    ext π
    rw [H π]
    simp only [stdCube, mem_image, mem_univ, true_and]
    refine exists_congr fun x => ?_
    rw [mem_form, eq_comm]
  · rintro rfl π
    simp only [stdCube, mem_image, mem_univ, true_and]
    refine exists_congr fun x => ?_
    rw [mem_form, eq_comm]

lemma stdCube_card (σ : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n) :
    (stdCube σ a).card = 2^t := by
  unfold stdCube
  rw [card_image_of_injective]
  · simp
  · intro x y H
    have := rot_inj a _ _ (mul_left_cancel H)
    funext h
    have h1 := congrFun this h
    revert h1
    cases x h <;> cases y h <;> simp

lemma image_flip (f g : (Fin t → Bool) → Equiv.Perm (Fin n)) (col : Fin t → Bool)
    (H : ∀ x, f x = g (fun h => if col h then x h else !x h)) :
    univ.image f = univ.image g := by
  have inv : ∀ x : Fin t → Bool,
      (fun h => if col h then (if col h then x h else !x h)
        else !(if col h then x h else !x h)) = x := by
    intro x
    funext h
    cases col h <;> simp
  ext π
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (H x).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun h => if col h then x h else !x h, ?_⟩
    rw [H]
    exact congrArg g (inv x)

lemma good_cube (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool) (G : Good Q π a col) :
    IsCube (univ.filter (fun z => Q z = true)) t (cubeOf π a col) := by
  rw [isCube_iff]
  refine ⟨π * rot a (fun h => if col h then 0 else 2), a, ?_, ?_⟩
  · intro h u
    simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, rot_on]
    have G1 := G h u
    have G2 := G h (u+2)
    unfold dlt at G1 G2
    cases hc : col h
    · simp only [hc, Bool.false_eq_true, if_false, Bool.not_false] at G1 G2 ⊢
      have e1 : u + 1 + 2 = u := (by decide : ∀ u : Fin 3, u + 1 + 2 = u) u
      rw [e1]
      exact ⟨G1.2, by simp [G1.1]⟩
    · simp only [hc, if_true, Bool.not_true, add_zero] at G1 ⊢
      exact ⟨G1.1, by simp [G1.2]⟩
  · unfold cubeOf stdCube
    apply image_flip _ _ col
    intro x
    rw [mul_assoc, rot_mul]
    congr 2
    funext h
    unfold dlt
    exact (by decide : ∀ c d : Bool,
      (if d = true then if c = true then (1 : Fin 3) else 2 else 0) =
        (if c = true then 0 else 2) + if (if c = true then d else !d) = true then 1 else 0)
      (col h) (x h)

lemma cube_good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (F : Finset (Equiv.Perm (Fin n)))
    (HF : IsCube (univ.filter (fun z => Q z = true)) t F) (hπ : π ∈ F) :
    ∃ (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool), Good Q π a col ∧ F = cubeOf π a col := by
  rw [isCube_iff] at HF
  obtain ⟨σ, a, Hσ, rfl⟩ := HF
  simp only [stdCube, mem_image, mem_univ, true_and] at hπ
  obtain ⟨y, hy⟩ := hπ
  have hQ : ∀ h u, Q (a (h,u), σ (a (h,u))) = true ∧ Q (a (h,u), σ (a (h,u+1))) = false := by
    intro h u
    have := Hσ h u
    simpa using this
  have happ : ∀ h u, π (a (h,u)) = σ (a (h, u + if y h then 1 else 0)) := by
    intro h u
    rw [← hy, Equiv.Perm.mul_apply, rot_on]
  refine ⟨a, fun h => !y h, ?_, ?_⟩
  · intro h u
    unfold dlt
    rw [happ, happ]
    cases hc : y h
    · simp only [hc, Bool.false_eq_true, if_false, add_zero, Bool.not_false, if_true, Bool.not_true]
      exact hQ h u
    · simp only [hc, if_true, Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false]
      have e1 : u + 2 + 1 = u := (by decide : ∀ u : Fin 3, u + 2 + 1 = u) u
      rw [e1]
      exact ⟨(hQ h u).2, (hQ h u).1⟩
  · symm
    unfold cubeOf stdCube
    apply image_flip _ _ (fun h => !y h)
    intro x
    rw [← hy, mul_assoc, rot_mul]
    congr 2
    funext h
    unfold dlt
    exact (by decide : ∀ c d : Bool,
      ((if c = true then (1 : Fin 3) else 0) + if d = true then if (!c) = true then 1 else 2 else 0) =
        if (if (!c) = true then d else !d) = true then 1 else 0)
      (y h) (x h)

lemma mem_cubeOf_self (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n)
    (col : Fin t → Bool) : π ∈ cubeOf π a col := by
  unfold cubeOf
  rw [mem_image]
  refine ⟨fun _ => false, mem_univ _, ?_⟩
  have : rot a (fun _ => 0) = 1 := by
    apply perm_ext a
    · intro h u
      rw [rot_on]
      simp
    · intro i hi
      rw [rot_off _ _ _ hi]
      simp
  simp [this]

lemma reind_inj (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3) :
    Function.Injective (fun p : Fin t × Fin 3 => (τ p.1, p.2 + c p.1)) := by
  intro x y H
  simp only [Prod.mk.injEq] at H
  obtain ⟨H1, H2⟩ := H
  have h1 := τ.injective H1
  rw [h1] at H2
  exact Prod.ext h1 (add_right_cancel H2)

def reind (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3) : (Fin t × Fin 3) ↪ (Fin t × Fin 3) :=
  ⟨fun p => (τ p.1, p.2 + c p.1), reind_inj τ c⟩

lemma reind_apply (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3) (h : Fin t) (u : Fin 3) :
    reind τ c (h, u) = (τ h, u + c h) := rfl

lemma fiber (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a a' : (Fin t × Fin 3) ↪ Fin n) (col col' : Fin t → Bool)
    (G : Good Q π a col) (G' : Good Q π a' col') (H : cubeOf π a col = cubeOf π a' col') :
    ∃ (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3),
      a' = (reind τ c).trans a ∧ col' = col ∘ τ := by
  have main : ∀ h : Fin t, ∃ (k : Fin t) (u0 : Fin 3),
      (∀ u, a' (h, u) = a (k, u0 + u)) ∧ col' h = col k := by
    intro h
    let e : Fin t → Fin 3 := fun h' => if h' = h then dlt (col' h) else 0
    have hmem : π * rot a' e ∈ cubeOf π a col := by
      rw [H]
      unfold cubeOf
      rw [mem_image]
      refine ⟨fun h' => decide (h' = h), mem_univ _, ?_⟩
      congr 2
      funext h'
      simp only [e, decide_eq_true_eq]
      split_ifs with hh
      · rw [hh]
      · rfl
    unfold cubeOf at hmem
    rw [mem_image] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    have hx' := mul_left_cancel hx
    have d0 : ∀ c, dlt c ≠ 0 := by decide
    have move : ∀ u, rot a' e (a' (h,u)) ≠ a' (h,u) := by
      intro u hc
      rw [rot_on] at hc
      have := congrArg Prod.snd (a'.injective hc)
      simp only [e, if_true] at this
      exact d0 _ (by simpa using this)
    have in_a' : ∀ i, rot a' e i ≠ i → ∃ u, a' (h,u) = i := by
      intro i hi
      by_cases hz : ∃ z, a' z = i
      · obtain ⟨⟨h', u⟩, rfl⟩ := hz
        by_cases hh : h' = h
        · exact ⟨u, by rw [hh]⟩
        · exfalso
          apply hi
          rw [rot_on]
          simp [e, hh]
      · exact absurd (rot_off a' e i (fun z hz' => hz ⟨z, hz'⟩)) hi
    have h0 : ∃ z, a z = a' (h, 0) := by
      by_contra hc
      apply move 0
      rw [← hx']
      exact rot_off _ _ _ (fun z hz => hc ⟨z, hz⟩)
    obtain ⟨⟨k, u0⟩, hk⟩ := h0
    have hxk : x k = true := by
      by_contra hc
      apply move 0
      rw [← hx', ← hk, rot_on]
      simp [hc]
    have hcol : col' h = col k := by
      have h1 := (G' h 0).1
      have h2 := (G k u0).1
      rw [← hk] at h1
      rw [h2] at h1
      exact h1.symm
    have ink : ∀ u, ∃ u', a' (h,u') = a (k,u) := by
      intro u
      apply in_a'
      rw [← hx', rot_on]
      intro hc
      have := congrArg Prod.snd (a.injective hc)
      simp only [hxk, if_true] at this
      exact d0 _ (by simpa using this)
    have hxo : ∀ k', k' ≠ k → x k' = false := by
      intro k' hk'
      by_contra hc
      have hm : rot a' e (a (k',0)) ≠ a (k',0) := by
        rw [← hx', rot_on]
        intro hc'
        have := congrArg Prod.snd (a.injective hc')
        have hxt : x k' = true := by simpa using hc
        simp only [hxt, if_true] at this
        exact d0 _ (by simpa using this)
      obtain ⟨u, hu⟩ := in_a' _ hm
      choose f hf using ink
      have finj : Function.Injective f := by
        intro u1 u2 h12
        have : a (k,u1) = a (k,u2) := by rw [← hf u1, ← hf u2, h12]
        exact congrArg Prod.snd (a.injective this)
      obtain ⟨w, hw⟩ := Finite.surjective_of_injective finj u
      have : a (k,w) = a (k',0) := by rw [← hf w, hw, hu]
      exact hk' (congrArg Prod.fst (a.injective this)).symm
    have step : ∀ u w, a' (h,u) = a (k,w) → a' (h, u + dlt (col k)) = a (k, w + dlt (col k)) := by
      intro u w huw
      have h1 : rot a' e (a' (h,u)) = a' (h, u + dlt (col k)) := by
        rw [rot_on]
        simp [e, hcol]
      rw [← h1, ← hx', huw, rot_on]
      simp [hxk]
    refine ⟨k, u0, ?_, hcol⟩
    have s0 : a' (h,0) = a (k,u0) := hk.symm
    have s1 := step _ _ s0
    have s2 := step _ _ s1
    intro u
    have cover : ∀ (d u : Fin 3), d ≠ 0 → u = 0 ∨ u = 0 + d ∨ u = 0 + d + d := by decide
    rcases cover (dlt (col k)) u (d0 _) with h1 | h1 | h1
    · subst h1
      rw [add_zero]
      exact s0
    · have : u0 + u = u0 + dlt (col k) := by rw [h1, zero_add]
      rw [this, h1]
      exact s1
    · have : u0 + u = u0 + dlt (col k) + dlt (col k) := by rw [h1, zero_add, add_assoc]
      rw [this, h1]
      exact s2
  choose τ c hτ hc using main
  have τinj : Function.Injective τ := by
    intro h1 h2 h12
    have : a' (h2, 0) = a' (h1, c h2 - c h1) := by
      rw [hτ, hτ, h12]
      congr 2
      abel
    exact (congrArg Prod.fst (a'.injective this)).symm
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp τinj), c, ?_, ?_⟩
  · ext ⟨h, u⟩
    simp only [Function.Embedding.trans_apply, reind_apply, Equiv.ofBijective_apply]
    rw [hτ, add_comm]
  · funext h
    simp [hc]

lemma reind_good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool) (G : Good Q π a col)
    (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3) :
    Good Q π ((reind τ c).trans a) (col ∘ τ) := by
  intro h u
  simp only [Function.Embedding.trans_apply, reind_apply, Function.comp_apply]
  refine ⟨(G _ _).1, ?_⟩
  rw [add_right_comm]
  exact (G _ _).2

lemma reind_cube (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool)
    (τ : Equiv.Perm (Fin t)) (c : Fin t → Fin 3) :
    cubeOf π ((reind τ c).trans a) (col ∘ τ) = cubeOf π a col := by
  have R : ∀ e : Fin t → Fin 3, rot ((reind τ c).trans a) e = rot a (fun k => e (τ.symm k)) := by
    intro e
    apply perm_ext ((reind τ c).trans a)
    · intro h u
      rw [rot_on]
      simp only [Function.Embedding.trans_apply, reind_apply]
      rw [rot_on, Equiv.symm_apply_apply, add_right_comm]
    · intro i hi
      rw [rot_off _ _ _ hi, rot_off]
      rintro ⟨k, u⟩ hz
      apply hi (τ.symm k, u - c (τ.symm k))
      simp only [Function.Embedding.trans_apply, reind_apply,
        Equiv.apply_symm_apply, sub_add_cancel]
      exact hz
  unfold cubeOf
  ext p
  simp only [mem_image, mem_univ, true_and, R, Function.comp_apply, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => x (τ.symm k), rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨fun h => x (τ h), ?_⟩
    simp only [Equiv.apply_symm_apply]

noncomputable def deg (P : Finset (Fin n × Fin n)) (t : ℕ) (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact (univ.filter (fun F => IsCube P t F ∧ π ∈ F)).card

noncomputable def goodSet (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    Finset ((Fin t × Fin 3) ↪ Fin n) := by
  classical
  exact univ.filter (fun a => ∃ col, Good Q π a col)

lemma deg_upper (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    deg (univ.filter (fun z => Q z = true)) t π * (t.factorial * 3^t) ≤ (goodSet Q π t).card := by
  classical
  set P := univ.filter (fun z => Q z = true) with hP
  set D := univ.filter (fun F => IsCube P t F ∧ π ∈ F) with hD
  have hrep : ∀ F : D, ∃ (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool),
      Good Q π a col ∧ F.1 = cubeOf π a col := by
    rintro ⟨F, hF⟩
    rw [hD, mem_filter] at hF
    exact cube_good Q π F hF.2.1 hF.2.2
  choose a col hG hF using hrep
  let f : D × Equiv.Perm (Fin t) × (Fin t → Fin 3) → goodSet Q π t := fun p =>
    ⟨(reind p.2.1 p.2.2).trans (a p.1), by
      unfold goodSet
      rw [mem_filter]
      exact ⟨mem_univ _, _, reind_good Q π _ _ (hG p.1) _ _⟩⟩
  have finj : Function.Injective f := by
    rintro ⟨F, τ, c⟩ ⟨F', τ', c'⟩ H
    have H' : (reind τ c).trans (a F) = (reind τ' c').trans (a F') := congrArg Subtype.val H
    have hcol : col F ∘ τ = col F' ∘ τ' := by
      funext h
      have h1 := (reind_good Q π _ _ (hG F) τ c h 0).1
      have h2 := (reind_good Q π _ _ (hG F') τ' c' h 0).1
      rw [H'] at h1
      exact h1.symm.trans h2
    have hFF : F = F' := by
      apply Subtype.ext
      rw [hF F, hF F', ← reind_cube π (a F) (col F) τ c, ← reind_cube π (a F') (col F') τ' c',
        H', hcol]
    subst hFF
    have key : ∀ h u, (τ h, u + c h) = (τ' h, u + c' h) := by
      intro h u
      have := DFunLike.congr_fun H' (h, u)
      exact (a F).injective this
    have h1 : τ = τ' := Equiv.ext (fun h => congrArg Prod.fst (key h 0))
    have h2 : c = c' := by
      funext h
      simpa using congrArg Prod.snd (key h 0)
    rw [h1, h2]
  have := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun] at this
  unfold deg
  convert this using 3

lemma deg_lower (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (col : Fin t → Bool)
    (S : Finset ((Fin t × Fin 3) ↪ Fin n)) (HS : ∀ a ∈ S, Good Q π a col) :
    S.card ≤ ((univ.filter (fun h => col h = true)).card.factorial *
        (univ.filter (fun h => col h = false)).card.factorial * 3^t) *
      deg (univ.filter (fun z => Q z = true)) t π := by
  classical
  set P := univ.filter (fun z => Q z = true) with hP
  unfold deg
  refine card_le_mul_card_image_of_maps_to (f := fun a => cubeOf π a col) ?_ _ ?_
  · intro a ha
    rw [mem_filter]
    exact ⟨mem_univ _, good_cube Q π a col (HS a ha), mem_cubeOf_self _ _ _⟩
  · intro F _
    by_cases hne : (S.filter (fun a => cubeOf π a col = F)).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]
      simp
    obtain ⟨a0, ha0⟩ := hne
    rw [mem_filter] at ha0
    let T : Finset (Equiv.Perm (Fin t) × (Fin t → Fin 3)) :=
      (univ.filter (fun τ : Equiv.Perm (Fin t) => col ∘ τ = col)) ×ˢ univ
    have sub : S.filter (fun a => cubeOf π a col = F)
        ⊆ T.image (fun p => (reind p.1 p.2).trans a0) := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨τ, c, h1, h2⟩ := fiber Q π a0 a col col (HS a0 ha0.1) (HS a ha.1)
        (ha0.2.trans ha.2.symm)
      rw [mem_image]
      refine ⟨(τ, c), ?_, h1.symm⟩
      simp only [T, mem_product, mem_filter, mem_univ, true_and, and_true]
      exact h2.symm
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    have hT : (univ.filter (fun τ : Equiv.Perm (Fin t) => col ∘ τ = col)).card =
        (univ.filter (fun h => col h = true)).card.factorial *
        (univ.filter (fun h => col h = false)).card.factorial := by
      have := DomMulAct.stabilizer_card col
      rw [Fintype.card_subtype] at this
      rw [Fintype.prod_bool] at this
      simp only [Fintype.card_subtype] at this
      convert this
    simp only [T, card_product, hT, card_univ, Fintype.card_fun, Fintype.card_fin, le_refl]

def cyc (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (c : Bool) (v : Fin 3 → Fin n) : Prop :=
  ∀ u, Q (v u, π (v (u + dlt c))) = !c

noncomputable def triSet (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (c : Bool)
    (S : Finset (Fin n)) : Finset (Fin 3 → Fin n) := by
  classical
  exact univ.filter (fun v => (∀ u, v u ∈ S) ∧ Function.Injective v ∧ cyc Q π c v)

noncomputable def seqSet (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ)
    (col : Fin t → Bool) (R : Bool → Finset (Fin n)) : Finset (Fin t → Fin 3 → Fin n) := by
  classical
  exact univ.filter (fun g => (∀ h u, g h u ∈ R (col h)) ∧
    Function.Injective (fun z : Fin t × Fin 3 => g z.1 z.2) ∧ ∀ h, cyc Q π (col h) (g h))

def pat : (t p q : ℕ) → Fin t → Bool
  | 0, _, _ => Fin.elim0
  | t+1, p, q =>
    if q ≤ p then Fin.cons true (pat t (p-3) q) else Fin.cons false (pat t p (q-3))

def cnt (c : Bool) (col : Fin t → Bool) : ℕ := (univ.filter (fun h => col h = c)).card

lemma cnt_cons (c d : Bool) (col : Fin t → Bool) :
    cnt c (Fin.cons d col : Fin (t+1) → Bool) = (if d = c then 1 else 0) + cnt c col := by
  unfold cnt
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp

lemma cnt_add (col : Fin t → Bool) : cnt true col + cnt false col = t := by
  induction t with
  | zero => simp [cnt]
  | succ t ih =>
    have e : col = Fin.cons (col 0) (Fin.tail col) := (Fin.cons_self_tail col).symm
    rw [e, cnt_cons, cnt_cons]
    have := ih (Fin.tail col)
    cases col 0 <;> simp <;> omega

lemma pat_cnt (t p q : ℕ) (h : 3 * t + 3 ≤ p + q + 3) (hbig : 3 * t + 6 ≤ p + q + 3 ∨ t = 0) :
    3 * cnt true (pat t p q) ≤ p ∧ 3 * cnt false (pat t p q) ≤ q := by
  induction t generalizing p q with
  | zero => simp [cnt]
  | succ t ih =>
    have hs : 3 * t + 6 ≤ p + q := by omega
    unfold pat
    split_ifs with hc
    · have h3 : 3 ≤ p := by omega
      have := ih (p-3) q (by omega) (by omega)
      rw [cnt_cons, cnt_cons]
      simp
      omega
    · have h3 : 3 ≤ q := by omega
      have := ih p (q-3) (by omega) (by omega)
      rw [cnt_cons, cnt_cons]
      simp
      omega

lemma desc3 (s k : ℕ) (hs : 3 ≤ s) :
    s.descFactorial (3 * (1 + k)) = s.descFactorial 3 * (s-3).descFactorial (3 * k) := by
  have e : 3 * (1 + k) = 3 * k + 3 := by ring
  rw [e, mul_comm (s.descFactorial 3)]
  have := Nat.descFactorial_mul_descFactorial (n := s) (k := 3) (m := 3 * k + 3) (by omega)
  rw [← this]
  simp

noncomputable def lam (L N t : ℕ) : ℝ :=
  ∏ k ∈ range t, (1 - Real.sqrt (9216 * L / ((N - 3 * k : ℕ) : ℝ)))

lemma half_bound (L N : ℕ) (h : 36864 * L ≤ N) : Real.sqrt (9216 * L / (N : ℝ)) ≤ 1/2 := by
  rw [Real.sqrt_le_left (by norm_num)]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    norm_num
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    have : (36864 : ℝ) * L ≤ N := by exact_mod_cast h
    nlinarith

lemma lam_nonneg (L N t : ℕ) (h : ∀ k < t, 36864 * L ≤ N - 3 * k) : 0 ≤ lam L N t := by
  unfold lam
  apply prod_nonneg
  intro k hk
  rw [mem_range] at hk
  have := half_bound L _ (h k hk)
  linarith

lemma lam_succ (L N t : ℕ) :
    lam L N (t+1) = (1 - Real.sqrt (9216 * L / (N : ℝ))) * lam L (N-3) t := by
  unfold lam
  rw [prod_range_succ', mul_comm]
  congr 1
  apply prod_congr rfl
  intro k _
  have : N - 3 * (k+1) = N - 3 - 3 * k := by omega
  rw [this]

def Unif (Q : Fin n × Fin n → Bool) (L : ℕ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (c : Bool) (S : Finset (Fin n)), 18432 * L ≤ S.card →
    (1 - Real.sqrt (4608 * L / (S.card : ℝ))) * (S.card.descFactorial 3 : ℝ) / 8
      ≤ ((triSet Q π c S).card : ℝ)

lemma seq_step (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ)
    (col : Fin t → Bool) (R : Bool → Finset (Fin n)) (d : Bool)
    (hdisj : Disjoint (R true) (R false)) (X : ℝ)
    (H : ∀ v ∈ triSet Q π d (R d),
      X ≤ ((seqSet Q π t col (Function.update R d (R d \ univ.image v))).card : ℝ)) :
    ((triSet Q π d (R d)).card : ℝ) * X
      ≤ ((seqSet Q π (t+1) (Fin.cons d col) R).card : ℝ) := by
  classical
  let B : (Fin 3 → Fin n) → Finset (Fin (t+1) → Fin 3 → Fin n) := fun v =>
    (seqSet Q π t col (Function.update R d (R d \ univ.image v))).image (Fin.cons v)
  have sub : (triSet Q π d (R d)).biUnion B ⊆ seqSet Q π (t+1) (Fin.cons d col) R := by
    intro g hg
    rw [mem_biUnion] at hg
    obtain ⟨v, hv, hg⟩ := hg
    simp only [B, mem_image] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    simp only [triSet, mem_filter, mem_univ, true_and] at hv
    simp only [seqSet, mem_filter, mem_univ, true_and] at hg' ⊢
    obtain ⟨hv1, hv2, hv3⟩ := hv
    obtain ⟨g1, g2, g3⟩ := hg'
    have upd : ∀ c x, x ∈ Function.update R d (R d \ univ.image v) c →
        x ∈ R c ∧ ∀ u, v u ≠ x := by
      intro c x hx
      by_cases hc : c = d
      · subst hc
        rw [Function.update_self, mem_sdiff] at hx
        exact ⟨hx.1, fun u hu => hx.2 (mem_image.mpr ⟨u, mem_univ _, hu⟩)⟩
      · rw [Function.update_of_ne hc] at hx
        refine ⟨hx, fun u hu => ?_⟩
        have h1 := hv1 u
        rw [hu] at h1
        cases c <;> cases d
        · exact hc rfl
        · exact disjoint_left.mp hdisj h1 hx
        · exact disjoint_left.mp hdisj hx h1
        · exact hc rfl
    refine ⟨?_, ?_, ?_⟩
    · intro h u
      refine Fin.cases ?_ (fun h' => ?_) h
      · simpa using hv1 u
      · simpa using (upd _ _ (g1 h' u)).1
    · rintro ⟨h, u⟩ ⟨h', u'⟩ E
      simp only at E
      revert E
      refine Fin.cases ?_ (fun k => ?_) h <;> refine Fin.cases ?_ (fun k' => ?_) h' <;> intro E
      · simp only [Fin.cons_zero] at E
        rw [hv2 E]
      · simp only [Fin.cons_zero, Fin.cons_succ] at E
        exact absurd E ((upd _ _ (g1 k' u')).2 u)
      · simp only [Fin.cons_zero, Fin.cons_succ] at E
        exact absurd E.symm ((upd _ _ (g1 k u)).2 u')
      · simp only [Fin.cons_succ] at E
        have := @g2 (k, u) (k', u') E
        simp only [Prod.mk.injEq] at this ⊢
        exact ⟨congrArg Fin.succ this.1, this.2⟩
    · intro h
      refine Fin.cases ?_ (fun h' => ?_) h
      · simpa using hv3
      · simpa using g3 h'
  have disj : ((triSet Q π d (R d)) : Set (Fin 3 → Fin n)).PairwiseDisjoint B := by
    intro v _ w _ hvw
    rw [Function.onFun, disjoint_left]
    intro g hg hg'
    simp only [B, mem_image] at hg hg'
    obtain ⟨g1, _, rfl⟩ := hg
    obtain ⟨g2, _, h2⟩ := hg'
    exact hvw ((Fin.cons_inj.mp h2).1).symm
  have hc := card_le_card sub
  rw [card_biUnion disj] at hc
  have hB : ∀ v, (B v).card = (seqSet Q π t col (Function.update R d (R d \ univ.image v))).card := by
    intro v
    exact card_image_of_injective _ (Fin.cons_right_injective (α := fun _ => Fin 3 → Fin n) v)
  simp only [hB] at hc
  have h2 : ((triSet Q π d (R d)).card : ℝ) * X ≤
      ∑ v ∈ triSet Q π d (R d),
        ((seqSet Q π t col (Function.update R d (R d \ univ.image v))).card : ℝ) := by
    have := card_nsmul_le_sum (triSet Q π d (R d))
      (fun v => ((seqSet Q π t col (Function.update R d (R d \ univ.image v))).card : ℝ)) X H
    rwa [nsmul_eq_mul] at this
  refine h2.trans ?_
  exact_mod_cast hc

lemma seq_bound (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (L : ℕ) (hL : 1 ≤ L)
    (U : Unif Q L) (t : ℕ) (R : Bool → Finset (Fin n)) (hdisj : Disjoint (R true) (R false))
    (hbig : ∀ k < t, 36864 * L ≤ (R true).card + (R false).card - 3 * k) :
    lam L ((R true).card + (R false).card) t *
      (((R true).card.descFactorial (3 * cnt true (pat t (R true).card (R false).card)) : ℝ) *
       ((R false).card.descFactorial (3 * cnt false (pat t (R true).card (R false).card)) : ℝ))
        / 8^t
      ≤ ((seqSet Q π t (pat t (R true).card (R false).card) R).card : ℝ) := by
  classical
  induction t generalizing R with
  | zero =>
    have : seqSet Q π 0 (pat 0 (R true).card (R false).card) R = univ := by
      unfold seqSet
      rw [filter_true_of_mem]
      intro g _
      exact ⟨fun h => h.elim0, fun z => z.1.elim0, fun h => h.elim0⟩
    rw [this]
    simp [lam, cnt]
  | succ t ih =>
    have main : ∀ d : Bool, (R (!d)).card ≤ (R d).card → ∀ (p' q' : ℕ),
        p' = (if d then (R true).card - 3 else (R true).card) →
        q' = (if d then (R false).card else (R false).card - 3) →
        lam L ((R true).card + (R false).card) (t+1) *
          (((R true).card.descFactorial (3 * cnt true (Fin.cons d (pat t p' q') : Fin (t+1) → Bool)) : ℝ) *
           ((R false).card.descFactorial (3 * cnt false (Fin.cons d (pat t p' q') : Fin (t+1) → Bool)) : ℝ))
            / 8^(t+1)
          ≤ ((seqSet Q π (t+1) (Fin.cons d (pat t p' q')) R).card : ℝ) := by
      intro d hd p' q' hp' hq'
      set N := (R true).card + (R false).card with hN
      have hN0 : 36864 * L ≤ N := by simpa using hbig 0 (by omega)
      have hsN : N ≤ 2 * (R d).card := by
        cases d
        · simp only [Bool.not_false] at hd
          omega
        · simp only [Bool.not_true] at hd
          omega
      have hs : 18432 * L ≤ (R d).card := by omega
      have hs3 : 3 ≤ (R d).card := by omega
      have hRd : (R d).card ≤ N := by cases d <;> omega
      set X : ℝ := lam L (N-3) t *
        (((if d then (R true).card - 3 else (R true).card).descFactorial (3 * cnt true (pat t p' q')) : ℝ) *
         ((if d then (R false).card else (R false).card - 3).descFactorial (3 * cnt false (pat t p' q')) : ℝ))
          / 8^t with hX
      have hlam : 0 ≤ lam L (N-3) t := by
        apply lam_nonneg
        intro k hk
        have := hbig (k+1) (by omega)
        omega
      have hX0 : 0 ≤ X := by
        rw [hX]
        positivity
      have step := seq_step Q π t (pat t p' q') R d hdisj X (by
        intro v hv
        simp only [triSet, mem_filter, mem_univ, true_and] at hv
        obtain ⟨hv1, hv2, _⟩ := hv
        set R' := Function.update R d (R d \ univ.image v) with hR'
        have hcard : (R d \ univ.image v).card = (R d).card - 3 := by
          rw [card_sdiff_of_subset, card_image_of_injective _ hv2]
          · simp
          · intro x hx
            rw [mem_image] at hx
            obtain ⟨u, _, rfl⟩ := hx
            exact hv1 u
        have h1 : (R' true).card = p' := by
          rw [hp', hR']
          cases d
          · simp [Function.update]
          · simpa [Function.update] using hcard
        have h2 : (R' false).card = q' := by
          rw [hq', hR']
          cases d
          · simpa [Function.update] using hcard
          · simp [Function.update]
        have hsum : p' + q' = N - 3 := by
          rw [hp', hq']
          cases d <;> simp <;> omega
        have hdisj' : Disjoint (R' true) (R' false) := by
          have sub : ∀ c, R' c ⊆ R c := by
            intro c
            rw [hR']
            by_cases hc : c = d
            · subst hc
              rw [Function.update_self]
              exact sdiff_subset
            · rw [Function.update_of_ne hc]
          exact disjoint_of_subset_left (sub true) (disjoint_of_subset_right (sub false) hdisj)
        have := ih R' hdisj' (by
          intro k hk
          rw [h1, h2, hsum]
          have := hbig (k+1) (by omega)
          omega)
        rw [h1, h2, hsum] at this
        rw [hX, ← hp', ← hq']
        exact this)
      have hU := U π d (R d) hs
      refine le_trans ?_ ((mul_le_mul_of_nonneg_right hU hX0).trans step)
      have hdel : Real.sqrt (4608 * L / ((R d).card : ℝ)) ≤ Real.sqrt (9216 * L / (N : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hN' : (0:ℝ) < N := by
          have : 0 < N := by omega
          exact_mod_cast this
        have hd' : (0:ℝ) < ((R d).card : ℝ) := by
          have : 0 < (R d).card := by omega
          exact_mod_cast this
        rw [div_le_div_iff₀ hd' hN']
        have h1 : (N:ℝ) ≤ 2 * ((R d).card : ℝ) := by exact_mod_cast hsN
        have h2 : (0:ℝ) ≤ L := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
      have hdesc : ((R true).card.descFactorial (3 * cnt true (Fin.cons d (pat t p' q') : Fin (t+1) → Bool)) : ℝ) *
            ((R false).card.descFactorial (3 * cnt false (Fin.cons d (pat t p' q') : Fin (t+1) → Bool)) : ℝ)
          = ((R d).card.descFactorial 3 : ℝ) *
            (((if d then (R true).card - 3 else (R true).card).descFactorial (3 * cnt true (pat t p' q')) : ℝ) *
             ((if d then (R false).card else (R false).card - 3).descFactorial (3 * cnt false (pat t p' q')) : ℝ)) := by
        rw [cnt_cons, cnt_cons]
        cases d
        · simp only [Bool.false_eq_true, if_false, if_true, zero_add]
          rw [desc3 _ _ hs3]
          push_cast
          ring
        · simp only [if_true, Bool.true_eq_false, if_false, zero_add]
          rw [desc3 _ _ hs3]
          push_cast
          ring
      rw [lam_succ, hdesc, hX, pow_succ]
      have hhalf := half_bound L N hN0
      set a := Real.sqrt (9216 * L / (N : ℝ))
      set b := Real.sqrt (4608 * L / ((R d).card : ℝ))
      set l := lam L (N-3) t
      set D := ((R d).card.descFactorial 3 : ℝ) with hD
      set E1 := ((if d then (R true).card - 3 else (R true).card).descFactorial (3 * cnt true (pat t p' q')) : ℝ) with hE1
      set E2 := ((if d then (R false).card else (R false).card - 3).descFactorial (3 * cnt false (pat t p' q')) : ℝ) with hE2
      have hnn : 0 ≤ D * (l * (E1 * E2) / 8^t) / 8 := by
        have : 0 ≤ D := Nat.cast_nonneg _
        have : 0 ≤ E1 := Nat.cast_nonneg _
        have : 0 ≤ E2 := Nat.cast_nonneg _
        positivity
      have hab : 1 - a ≤ 1 - b := by linarith
      have := mul_le_mul_of_nonneg_right hab hnn
      calc (1 - a) * l * (D * (E1 * E2)) / (8^t * 8)
          = (1 - a) * (D * (l * (E1 * E2) / 8^t) / 8) := by ring
        _ ≤ (1 - b) * (D * (l * (E1 * E2) / 8^t) / 8) := this
        _ = (1 - b) * D / 8 * (l * (E1 * E2) / 8^t) := by ring
    by_cases hc : (R false).card ≤ (R true).card
    · have e : pat (t+1) (R true).card (R false).card
          = Fin.cons true (pat t ((R true).card - 3) (R false).card) := by
        simp [pat, hc]
      rw [e]
      exact main true (by simpa using hc) _ _ (by simp) (by simp)
    · have e : pat (t+1) (R true).card (R false).card
          = Fin.cons false (pat t (R true).card ((R false).card - 3)) := by
        simp [pat, hc]
      rw [e]
      exact main false (by simp only [Bool.not_false]; omega) _ _ (by simp) (by simp)

lemma prod_blocks {X I B : Type*} [Fintype X] [Fintype I] [Fintype B] [DecidableEq X]
    [DecidableEq I] [DecidableEq B] (g : I × B → X) (hg : Function.Injective g)
    (F : (B → Bool) → ℝ) :
    (∑ Q : X → Bool, ∏ w, F (fun b => Q (g (w, b)))) * 2^(Fintype.card I * Fintype.card B)
      = 2^(Fintype.card X) * (∑ c, F c)^(Fintype.card I) := by
  classical
  let Y := {x : X // x ∉ Set.range g}
  let e : (I × B) ⊕ Y ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun x => x ∈ Set.range g))
  have el : ∀ p, e (Sum.inl p) = g p := fun p => rfl
  let E : (X → Bool) ≃ (I → B → Bool) × (Y → Bool) :=
    ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))
  have E1 : ∀ Q w b, (E Q).1 w b = Q (g (w, b)) := fun Q w b => rfl
  have hsum : ∑ Q : X → Bool, ∏ w, F (fun b => Q (g (w, b)))
      = ∑ p : (I → B → Bool) × (Y → Bool), ∏ w, F (p.1 w) := by
    apply Fintype.sum_equiv E
    intro Q
    rfl
  have hprod : ∑ f : I → B → Bool, ∏ w, F (f w) = (∑ c, F c)^(Fintype.card I) := by
    rw [← Fintype.prod_sum (fun _ : I => F), prod_const, card_univ]
  have hcard : Fintype.card X = Fintype.card I * Fintype.card B + Fintype.card Y := by
    rw [← Fintype.card_prod, ← Fintype.card_sum]
    exact (Fintype.card_congr e).symm
  rw [hsum, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, hprod, Fintype.card_fun, Fintype.card_bool, hcard, pow_add]
  push_cast
  ring

lemma exp_neg_le (l : ℝ) (hl : 0 ≤ l) : Real.exp (-l) ≤ 1 - l + l^2/2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hl
  have h2 : Real.exp (-l) * Real.exp l = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < 1 - l + l^2/2 := by nlinarith [sq_nonneg (l - 1)]
  have h4 : 1 ≤ (1 - l + l^2/2) * Real.exp l := by
    have := mul_le_mul_of_nonneg_left h1 h3.le
    nlinarith [sq_nonneg (l^2)]
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-l)).le
  rw [one_mul, mul_assoc, mul_comm (Real.exp l), h2, mul_one] at h5
  exact h5

lemma tail {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (g : I × Fin 3 → X) (hg : Function.Injective g) (v : Bool) (l Δ : ℝ) (hl : 0 ≤ l) :
    (((univ.filter (fun Q : X → Bool =>
        ((univ.filter (fun w => ∀ u, Q (g (w, u)) = v)).card : ℝ)
          ≤ (Fintype.card I : ℝ)/8 - Δ)).card : ℕ) : ℝ)
      ≤ 2^(Fintype.card X) * Real.exp ((Fintype.card I : ℝ) * l^2/16 - l * Δ) := by
  classical
  set M := Fintype.card I with hM
  let Y : (X → Bool) → ℕ := fun Q => (univ.filter (fun w => ∀ u, Q (g (w, u)) = v)).card
  let F : (Fin 3 → Bool) → ℝ := fun c => if ∀ u, c u = v then Real.exp (-l) else 1
  have hF : ∑ c, F c = 7 + Real.exp (-l) := by
    have h1 : (univ.filter (fun c : Fin 3 → Bool => ∀ u, c u = v)).card = 1 := by
      cases v <;> decide
    have h2 : (univ.filter (fun c : Fin 3 → Bool => ¬ ∀ u, c u = v)).card = 7 := by
      cases v <;> decide
    simp only [F]
    rw [sum_ite, sum_const, sum_const, h1, h2]
    simp
    ring
  have hY : ∀ Q : X → Bool, ∏ w, F (fun u => Q (g (w, u))) = Real.exp (-l * (Y Q : ℝ)) := by
    intro Q
    simp only [F]
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.exp_nat_mul, mul_comm]
  have hmain := prod_blocks g hg F
  rw [hF] at hmain
  simp only [hY, Fintype.card_fin] at hmain
  rw [← hM] at hmain
  have hsum : ∑ Q : X → Bool, Real.exp (-l * (Y Q : ℝ))
      = 2^(Fintype.card X) * ((7 + Real.exp (-l))/8)^M := by
    have e8 : (2:ℝ)^(M*3) = 8^M := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [e8] at hmain
    rw [div_pow, ← mul_div_assoc, eq_div_iff (by positivity)]
    exact hmain
  have hbase : (7 + Real.exp (-l))/8 ≤ Real.exp (-l/8 + l^2/16) := by
    have h1 := exp_neg_le l hl
    have h2 := Real.add_one_le_exp (-l/8 + l^2/16)
    linarith
  have hpow : ((7 + Real.exp (-l))/8)^M ≤ Real.exp ((M:ℝ) * (-l/8 + l^2/16)) := by
    rw [Real.exp_nat_mul]
    have : 0 ≤ (7 + Real.exp (-l))/8 := by positivity
    exact pow_le_pow_left₀ this hbase M
  set Bad := univ.filter (fun Q : X → Bool => (Y Q : ℝ) ≤ (M : ℝ)/8 - Δ) with hBad
  have hmark : (Bad.card : ℝ) * Real.exp (-l * ((M:ℝ)/8 - Δ))
      ≤ ∑ Q : X → Bool, Real.exp (-l * (Y Q : ℝ)) := by
    have h1 : ∑ _Q ∈ Bad, Real.exp (-l * ((M:ℝ)/8 - Δ)) ≤ ∑ Q ∈ Bad, Real.exp (-l * (Y Q : ℝ)) := by
      apply sum_le_sum
      intro Q hQ
      rw [hBad, mem_filter] at hQ
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hQ.2 hl
      linarith
    rw [sum_const, nsmul_eq_mul] at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le))
  have h3 : (Bad.card : ℝ) * Real.exp (-l * ((M:ℝ)/8 - Δ))
      ≤ 2^(Fintype.card X) * Real.exp ((M:ℝ) * (-l/8 + l^2/16)) := by
    rw [hsum] at hmark
    exact hmark.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h4 : 2^(Fintype.card X) * Real.exp ((M:ℝ) * (-l/8 + l^2/16))
      = (2^(Fintype.card X) * Real.exp ((M : ℝ) * l^2/16 - l * Δ))
        * Real.exp (-l * ((M:ℝ)/8 - Δ)) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 (Real.exp_pos _)

def reps (s : ℕ) (m : Fin s) : Finset (Fin 3 → Fin s) :=
  univ.filter (fun w => w 0 < w 1 ∧ w 0 < w 2 ∧ w 1 ≠ w 2 ∧
    (((w 0).val + (w 1).val + (w 2).val) % s = m.val))

lemma sum_third (s : ℕ) (a b c d : Fin s) (h : a = b) (hh : (a.val + c.val) % s = (b.val + d.val) % s) :
    c = d := by
  subst h
  have : c.val % s = d.val % s := Nat.ModEq.add_left_cancel' a.val hh
  rw [Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt d.isLt] at this
  exact Fin.ext this

lemma arc_inj {s : ℕ} (m : Fin s) (e f : Fin s ↪ Fin n) :
    Function.Injective (fun z : reps s m × Fin 3 => (e (z.1.1 z.2), f (z.1.1 (z.2+1)))) := by
  rintro ⟨⟨w, hw⟩, u⟩ ⟨⟨w', hw'⟩, u'⟩ H
  simp only [Prod.mk.injEq] at H
  have h1 := e.injective H.1
  have h2 := f.injective H.2
  simp only [reps, mem_filter, mem_univ, true_and] at hw hw'
  obtain ⟨a1, a2, a3, a4⟩ := hw
  obtain ⟨b1, b2, b3, b4⟩ := hw'
  have hsum : ∀ (w : Fin 3 → Fin s) (u : Fin 3),
      (w u).val + (w (u+1)).val + (w (u+2)).val = (w 0).val + (w 1).val + (w 2).val := by
    intro w u
    have c : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide
    rcases c with rfl | rfl | rfl
    · rfl
    · show (w 1).val + (w 2).val + (w 0).val = _
      omega
    · show (w 2).val + (w 0).val + (w 1).val = _
      omega
  have h3 : w (u+2) = w' (u'+2) := by
    apply sum_third s ⟨((w u).val + (w (u+1)).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
      ⟨((w' u').val + (w' (u'+1)).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
    · apply Fin.ext
      simp only [h1, h2]
    · simp only [Nat.mod_add_mod]
      rw [hsum, hsum, a4, b4]
  have all : ∀ k : Fin 3, w (u + k) = w' (u' + k) := by
    intro k
    have c : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases c with rfl | rfl | rfl
    · simpa using h1
    · exact h2
    · exact h3
  have shiftw : ∀ x : Fin 3, w x = w' (u' - u + x) := by
    intro x
    have := all (x - u)
    have e1 : u + (x - u) = x := by abel
    have e2 : u' + (x - u) = u' - u + x := by abel
    rwa [e1, e2] at this
  have d0 : u' - u = 0 := by
    have c : u' - u = 0 ∨ u' - u = 1 ∨ u' - u = 2 := by
      generalize u' - u = k
      revert k
      decide
    rcases c with c | c | c
    · exact c
    · have x0 := shiftw 0
      have x2 := shiftw 2
      rw [c] at x0 x2
      have y0 : w 0 = w' 1 := x0
      have y2 : w 2 = w' 0 := x2
      rw [y0, y2] at a2
      exact absurd (a2.trans b1) (lt_irrefl _)
    · have x0 := shiftw 0
      have x1 := shiftw 1
      rw [c] at x0 x1
      have y0 : w 0 = w' 2 := x0
      have y1 : w 1 = w' 0 := x1
      rw [y0, y1] at a1
      exact absurd (a1.trans b2) (lt_irrefl _)
  have uu : u = u' := (sub_eq_zero.mp d0).symm
  have ww : w = w' := by
    funext x
    rw [shiftw x, d0, zero_add]
  subst uu ww
  rfl

lemma reps_card_le (s : ℕ) (m : Fin s) : (reps s m).card ≤ s^2 := by
  have : (reps s m).card ≤ (univ : Finset (Fin s × Fin s)).card := by
    apply card_le_card_of_injOn (fun w => (w 0, w 1)) (fun _ _ => mem_univ _)
    intro w hw w' hw' H
    simp only [reps, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    simp only [Prod.mk.injEq] at H
    have h2 : w 2 = w' 2 := by
      apply sum_third s ⟨((w 0).val + (w 1).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
        ⟨((w' 0).val + (w' 1).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
      · apply Fin.ext
        simp only [H.1, H.2]
      · simp only [Nat.mod_add_mod]
        rw [hw.2.2.2, hw'.2.2.2]
    funext x
    have c : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
    rcases c with rfl | rfl | rfl
    · exact H.1
    · exact H.2
    · exact h2
  simpa [sq] using this

def rt {s : ℕ} (k : Fin 3) (w : Fin 3 → Fin s) : Fin 3 → Fin s := fun u => w (u + k)

lemma triple_cover (s : ℕ) :
    s.descFactorial 3 ≤ 3 * ∑ m, (reps s m).card := by
  classical
  set A := univ.biUnion (reps s) with hA
  have hAc : A.card ≤ ∑ m, (reps s m).card := card_biUnion_le
  set T := univ.filter (fun w : Fin 3 → Fin s => Function.Injective w) with hT
  have hTc : T.card = s.descFactorial 3 := by
    have h1 := Fintype.card_embedding_eq (α := Fin 3) (β := Fin s)
    simp only [Fintype.card_fin] at h1
    rw [← h1, hT, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
  have sub : T ⊆ (univ : Finset (Fin 3)).biUnion (fun k => A.image (rt k)) := by
    intro w hw
    rw [hT, mem_filter] at hw
    have inj := hw.2
    obtain ⟨k, _, hk⟩ := exists_min_image (univ : Finset (Fin 3)) w univ_nonempty
    have lt : ∀ j : Fin 3, j ≠ 0 → w k < w (k + j) := by
      intro j hj
      refine lt_of_le_of_ne (hk _ (mem_univ _)) (fun h => hj ?_)
      have := inj h
      simpa using this.symm
    rw [mem_biUnion]
    refine ⟨-k, mem_univ _, ?_⟩
    rw [mem_image]
    refine ⟨rt k w, ?_, ?_⟩
    · rw [hA, mem_biUnion]
      have hs : 0 < s := by
        have := (w 0).isLt
        omega
      refine ⟨⟨_, Nat.mod_lt (((rt k w) 0).val + ((rt k w) 1).val + ((rt k w) 2).val) hs⟩,
        mem_univ _, ?_⟩
      simp only [reps, mem_filter, mem_univ, true_and, and_true]
      simp only [rt, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · rw [add_comm]
        exact lt 1 (by decide)
      · rw [add_comm (2 : Fin 3)]
        exact lt 2 (by decide)
      · intro h
        have := add_right_cancel (inj h)
        exact absurd this (by decide)
    · funext u
      simp only [rt]
      congr 1
      abel
  have := (card_le_card sub).trans card_biUnion_le
  have h3 : ∑ k : Fin 3, (A.image (rt k)).card ≤ ∑ _k : Fin 3, A.card :=
    sum_le_sum (fun k _ => card_image_le)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
  omega

def good3 (Q : Fin n × Fin n → Bool) {s : ℕ} (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s) :
    Finset (reps s m) :=
  univ.filter (fun w => ∀ u : Fin 3, Q (e (w.1 u), f (w.1 (u+1))) = v)

noncomputable def thr (L s : ℕ) : ℝ :=
  Real.sqrt (4608 * L / (s : ℝ)) * (((s:ℝ)-1) * ((s:ℝ)-2)) / 24

def BadAt (Q : Fin n × Fin n → Bool) (L : ℕ) {s : ℕ} (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s) :
    Prop :=
  ((good3 Q e f v m).card : ℝ) ≤ ((reps s m).card : ℝ)/8 - thr L s

lemma bad_count (L s : ℕ) (hL : 1 ≤ L) (hs : 8 ≤ s) (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s)
    [DecidablePred (fun Q : Fin n × Fin n → Bool => BadAt Q L e f v m)] :
    (((univ.filter (fun Q : Fin n × Fin n → Bool => BadAt Q L e f v m)).card : ℕ) : ℝ)
      ≤ 2^(Fintype.card (Fin n × Fin n)) * Real.exp (-(8 * L * s)) := by
  classical
  have hs0 : (0:ℝ) < s := by
    have : 0 < s := by omega
    exact_mod_cast this
  have hs8 : (8:ℝ) ≤ s := by exact_mod_cast hs
  set Δ := thr L s with hΔ
  have hΔ0 : 0 ≤ Δ := by
    rw [hΔ]
    unfold thr
    have : 0 ≤ ((s:ℝ)-1) * ((s:ℝ)-2) := by nlinarith
    positivity
  set l : ℝ := 8 * Δ / (s:ℝ)^2 with hl
  have hl0 : 0 ≤ l := by
    rw [hl]
    positivity
  have T := tail (fun z : reps s m × Fin 3 => (e (z.1.1 z.2), f (z.1.1 (z.2+1))))
    (arc_inj m e f) v l Δ hl0
  rw [Fintype.card_coe] at T
  have hbound : ((reps s m).card : ℝ) * l^2/16 - l * Δ ≤ -(8 * L * s) := by
    have hM : ((reps s m).card : ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast reps_card_le s m
    have h1 : ((reps s m).card : ℝ) * l^2/16 ≤ (s:ℝ)^2 * l^2/16 := by
      have := mul_le_mul_of_nonneg_right hM (sq_nonneg l)
      linarith
    have h2 : (s:ℝ)^2 * l^2/16 - l * Δ = -(4 * Δ^2 / (s:ℝ)^2) := by
      rw [hl]
      field_simp
      ring
    have h3 : Real.sqrt (4608 * L / (s : ℝ)) * (s:ℝ)^2 / 48 ≤ Δ := by
      rw [hΔ]
      unfold thr
      have : (s:ℝ)^2 / 2 ≤ ((s:ℝ)-1) * ((s:ℝ)-2) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (4608 * L / (s : ℝ)))
      linarith
    have h4 : (Real.sqrt (4608 * L / (s : ℝ)) * (s:ℝ)^2 / 48)^2 ≤ Δ^2 :=
      pow_le_pow_left₀ (by positivity) h3 2
    have h5 : Real.sqrt (4608 * L / (s : ℝ))^2 = 4608 * L / (s:ℝ) :=
      Real.sq_sqrt (by positivity)
    have h6 : (Real.sqrt (4608 * L / (s : ℝ)) * (s:ℝ)^2 / 48)^2 = 2 * L * (s:ℝ)^3 := by
      rw [div_pow, mul_pow, h5]
      field_simp
      ring
    rw [h6] at h4
    have h7 : 8 * L * s ≤ 4 * Δ^2 / (s:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  refine le_trans ?_ (T.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound) (by positivity)))
  apply le_of_eq
  congr 2
  apply filter_congr
  intro Q _
  unfold BadAt good3
  rw [← hΔ]

noncomputable def badSet (n L : ℕ) : Finset (Fin n × Fin n → Bool) :=
  (Set.toFinite {Q : Fin n × Fin n → Bool | ∃ s ∈ range (n+1), 18432 * L ≤ s ∧
    ∃ (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s), BadAt Q L e f v m}).toFinset

lemma badSet_small (n L : ℕ) (hL : 1 ≤ L) (hn : n + 2 ≤ 2^L) :
    ((badSet n L).card : ℝ) * 2 < 2^(Fintype.card (Fin n × Fin n)) := by
  classical
  set W : ℝ := 2^(Fintype.card (Fin n × Fin n)) with hW
  have hW0 : 0 < W := by positivity
  set J := (range (n+1)).filter (fun s => 18432 * L ≤ s) with hJ
  let B : (s : ℕ) → Finset (Fin n × Fin n → Bool) := fun s =>
    (univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s)).biUnion
      (fun p => univ.filter (fun Q => BadAt Q L p.1 p.2.1 p.2.2.1 p.2.2.2))
  have sub : badSet n L ⊆ J.biUnion B := by
    intro Q hQ
    unfold badSet at hQ
    rw [Set.Finite.mem_toFinset] at hQ
    obtain ⟨s, hs, hs2, e, f, v, m, h⟩ := hQ
    rw [mem_biUnion]
    refine ⟨s, by rw [hJ, mem_filter]; exact ⟨hs, hs2⟩, ?_⟩
    simp only [B, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨(e, f, v, m), h⟩
  have hexp : ∀ k : ℕ, ((2:ℝ)^L)^k ≤ Real.exp (L * k) := by
    intro k
    rw [← pow_mul, show ((L:ℝ) * (k:ℝ)) = ((L*k : ℕ) : ℝ) * 1 by push_cast; ring,
      Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.add_one_le_exp 1
    linarith
  have each : ∀ s ∈ J, ((B s).card : ℝ) * ((n:ℝ)+2) ≤ W * Real.exp (-(5 * L * (18432 * L : ℕ))) := by
    intro s hs
    rw [hJ, mem_filter, mem_range] at hs
    have hs8 : 8 ≤ s := by omega
    have h1 : ((B s).card : ℝ) ≤
        (Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ)
          * (W * Real.exp (-(8 * L * s))) := by
      have h2 : (B s).card ≤ ∑ p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s,
          (univ.filter (fun Q => BadAt Q L p.1 p.2.1 p.2.2.1 p.2.2.2)).card := card_biUnion_le
      have h3 : ((B s).card : ℝ) ≤ ∑ p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s,
          ((univ.filter (fun Q => BadAt Q L p.1 p.2.1 p.2.2.1 p.2.2.2)).card : ℝ) := by
        exact_mod_cast h2
      refine h3.trans ?_
      have h4 := sum_le_card_nsmul
        (univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s))
        (fun p => ((univ.filter (fun Q => BadAt Q L p.1 p.2.1 p.2.2.1 p.2.2.2)).card : ℝ))
        (W * Real.exp (-(8 * L * s)))
        (fun p _ => bad_count L s hL hs8 p.1 p.2.1 p.2.2.1 p.2.2.2)
      rwa [nsmul_eq_mul, card_univ] at h4
    have hc : Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) * (n+2)
        ≤ (2^L)^(3*s) := by
      have hemb : Fintype.card (Fin s ↪ Fin n) ≤ (n+2)^s := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      have hss : s ≤ n+2 := by omega
      calc Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) * (n+2)
          = Fintype.card (Fin s ↪ Fin n) * (Fintype.card (Fin s ↪ Fin n) * (2 * s)) * (n+2) := by
            simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        _ ≤ (n+2)^s * ((n+2)^s * ((n+2) * (n+2))) * (n+2) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul hemb
            apply Nat.mul_le_mul hemb
            exact Nat.mul_le_mul (by omega) hss
        _ = (n+2)^(2*s+3) := by ring
        _ ≤ (n+2)^(3*s) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2^L)^(3*s) := Nat.pow_le_pow_left hn _
    have hc' : (Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ) * ((n:ℝ)+2)
        ≤ Real.exp (L * (3*s : ℕ)) := by
      refine le_trans ?_ (hexp (3*s))
      exact_mod_cast hc
    calc ((B s).card : ℝ) * ((n:ℝ)+2)
        ≤ ((Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ)
          * (W * Real.exp (-(8 * L * s)))) * ((n:ℝ)+2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ) * ((n:ℝ)+2))
          * (W * Real.exp (-(8 * L * s))) := by ring
      _ ≤ Real.exp (L * (3*s : ℕ)) * (W * Real.exp (-(8 * L * s))) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = W * Real.exp (L * (3*s : ℕ) + -(8 * L * s)) := by rw [Real.exp_add]; ring
      _ ≤ W * Real.exp (-(5 * L * (18432 * L : ℕ))) := by
          apply mul_le_mul_of_nonneg_left _ hW0.le
          apply Real.exp_le_exp.mpr
          have h1 : ((18432 * L : ℕ) : ℝ) ≤ s := by exact_mod_cast hs.2
          have h2 : (0:ℝ) ≤ L := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left h1 h2
          push_cast at this ⊢
          nlinarith
  have total : ((badSet n L).card : ℝ) * ((n:ℝ)+2)
      ≤ ((n:ℝ)+1) * (W * Real.exp (-(5 * L * (18432 * L : ℕ)))) := by
    have h1 : (badSet n L).card ≤ ∑ s ∈ J, (B s).card := (card_le_card sub).trans card_biUnion_le
    have h2 : ((badSet n L).card : ℝ) ≤ ∑ s ∈ J, ((B s).card : ℝ) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (n:ℝ)+2 by positivity)
    rw [sum_mul] at h3
    have h4 := sum_le_card_nsmul J (fun s => ((B s).card : ℝ) * ((n:ℝ)+2)) _ each
    rw [nsmul_eq_mul] at h4
    have h5 : (J.card : ℝ) ≤ (n:ℝ)+1 := by
      have : J.card ≤ n+1 := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
  have hsmall : Real.exp (-(5 * L * (18432 * L : ℕ))) < 1/2 := by
    have h1 : Real.exp (-(5 * L * (18432 * L : ℕ))) ≤ Real.exp (-2) := by
      apply Real.exp_le_exp.mpr
      have : (1:ℝ) ≤ L := by exact_mod_cast hL
      push_cast
      nlinarith
    have h2 : Real.exp (-2) < 1/2 := by
      have h3 := Real.add_one_le_exp 2
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith
    exact lt_of_le_of_lt h1 h2
  have h6 : ((badSet n L).card : ℝ) * ((n:ℝ)+2) < ((n:ℝ)+2) * (W/2) := by
    refine total.trans_lt ?_
    have h7 : W * Real.exp (-(5 * L * (18432 * L : ℕ))) < W * (1/2) :=
      mul_lt_mul_of_pos_left hsmall hW0
    have h8 : (0:ℝ) ≤ W * Real.exp (-(5 * L * (18432 * L : ℕ))) := by positivity
    have h9 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_lt_mul_of_pos_left h7 (show (0:ℝ) < (n:ℝ)+2 by positivity)]
  rw [mul_comm ((n:ℝ)+2)] at h6
  have := lt_of_mul_lt_mul_right h6 (by positivity)
  linarith

lemma unif_of_not_bad (L : ℕ) (hL : 1 ≤ L) (Q : Fin n × Fin n → Bool) (hQ : Q ∉ badSet n L) :
    Unif Q L := by
  classical
  intro π c S hS
  set s := S.card with hs
  have hsn : s ≤ n := by
    rw [hs]
    exact (card_le_univ S).trans (by simp)
  have hs8 : 8 ≤ s := by omega
  let e : Fin s ↪ Fin n := (S.orderEmbOfFin hs.symm).toEmbedding
  have eS : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem hs.symm i
  let f : Fin s ↪ Fin n := e.trans π.toEmbedding
  have hf : ∀ i, f i = π (e i) := fun i => rfl
  have nb : ∀ m : Fin s, ((reps s m).card : ℝ)/8 - thr L s ≤ ((good3 Q e f (!c) m).card : ℝ) := by
    intro m
    by_contra hc
    apply hQ
    unfold badSet
    rw [Set.Finite.mem_toFinset]
    refine ⟨s, mem_range.mpr (by omega), hS, e, f, !c, m, ?_⟩
    unfold BadAt
    exact (not_le.mp hc).le
  let σ : Fin 3 → Fin 3 := fun u => if c then u else -u
  let G : Fin 3 × (Σ m : Fin s, reps s m) → (Fin 3 → Fin n) :=
    fun p u => e (p.2.2.1 (σ u + p.1))
  let D : Finset (Fin 3 × (Σ m : Fin s, reps s m)) :=
    univ ×ˢ (univ.sigma (fun m => good3 Q e f (!c) m))
  have σinj : Function.Injective σ := by
    intro a b h
    simp only [σ] at h
    cases c
    · simpa using h
    · simpa using h
  have winj : ∀ (m : Fin s) (w : reps s m), Function.Injective w.1 := by
    intro m w
    have h := w.2
    simp only [reps, mem_filter, mem_univ, true_and] at h
    obtain ⟨h1, h2, h3, _⟩ := h
    intro a b hab
    have key : ∀ a b : Fin 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
        (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
    by_contra hne
    rcases key a b hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.ne hab
    · exact h1.ne hab.symm
    · exact h2.ne hab
    · exact h2.ne hab.symm
    · exact h3 hab
    · exact h3 hab.symm
  have maps : ∀ p ∈ D, G p ∈ triSet Q π c S := by
    rintro ⟨k, m, w⟩ hp
    simp only [D, mem_product, mem_univ, true_and, mem_sigma] at hp
    simp only [good3, mem_filter, mem_univ, true_and] at hp
    unfold triSet
    rw [mem_filter]
    refine ⟨mem_univ _, fun u => eS _, ?_, ?_⟩
    · intro a b h
      have h1 := winj m w (e.injective h)
      exact σinj (add_right_cancel h1)
    · intro u
      simp only [G]
      have key : σ (u + dlt c) = σ u + 1 := by
        simp only [σ, dlt]
        cases c
        · simp only [Bool.false_eq_true, if_false]
          revert u
          decide
        · simp
      rw [key]
      have := hp (σ u + k)
      rw [hf] at this
      rwa [add_right_comm] at this
  have inj : Set.InjOn G D := by
    rintro ⟨k, m, w⟩ _ ⟨k', m', w'⟩ _ H
    have H' : ∀ x : Fin 3, w.1 (x + k) = w'.1 (x + k') := by
      intro x
      have hx : σ (σ x) = x := by
        simp only [σ]
        cases c <;> simp
      have := e.injective (congrFun H (σ x))
      simp only [] at this
      rwa [hx] at this
    have hw := w.2
    have hw' := w'.2
    simp only [reps, mem_filter, mem_univ, true_and] at hw hw'
    obtain ⟨a1, a2, _, a4⟩ := hw
    obtain ⟨b1, b2, _, b4⟩ := hw'
    have shiftw : ∀ x : Fin 3, w.1 x = w'.1 (k' - k + x) := by
      intro x
      have := H' (x - k)
      have e1 : x - k + k = x := by abel
      have e2 : x - k + k' = k' - k + x := by abel
      rwa [e1, e2] at this
    have d0 : k' - k = 0 := by
      have cs : k' - k = 0 ∨ k' - k = 1 ∨ k' - k = 2 := by
        generalize k' - k = j
        revert j
        decide
      rcases cs with cs | cs | cs
      · exact cs
      · have x0 := shiftw 0
        have x2 := shiftw 2
        rw [cs] at x0 x2
        have y0 : w.1 0 = w'.1 1 := x0
        have y2 : w.1 2 = w'.1 0 := x2
        rw [y0, y2] at a2
        exact absurd (a2.trans b1) (lt_irrefl _)
      · have x0 := shiftw 0
        have x1 := shiftw 1
        rw [cs] at x0 x1
        have y0 : w.1 0 = w'.1 2 := x0
        have y1 : w.1 1 = w'.1 0 := x1
        rw [y0, y1] at a1
        exact absurd (a1.trans b2) (lt_irrefl _)
    have kk : k = k' := (sub_eq_zero.mp d0).symm
    have ww : w.1 = w'.1 := by
      funext x
      rw [shiftw x, d0, zero_add]
    have mm : m = m' := by
      apply Fin.ext
      rw [← a4, ← b4, ww]
    subst kk mm
    have : w = w' := Subtype.ext ww
    rw [this]
  have hcard := card_le_card_of_injOn G maps inj
  have hD : D.card = 3 * ∑ m, (good3 Q e f (!c) m).card := by
    simp only [D, card_product, card_sigma, card_univ, Fintype.card_fin]
  rw [hD] at hcard
  have h1 : (3:ℝ) * ∑ m, ((good3 Q e f (!c) m).card : ℝ) ≤ ((triSet Q π c S).card : ℝ) := by
    exact_mod_cast hcard
  have h2 : (∑ m, ((reps s m).card : ℝ))/8 - s * thr L s
      ≤ ∑ m, ((good3 Q e f (!c) m).card : ℝ) := by
    have := sum_le_sum (s := (univ : Finset (Fin s))) (fun m _ => nb m)
    rw [sum_sub_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have h3 : (s.descFactorial 3 : ℝ) ≤ 3 * ∑ m, ((reps s m).card : ℝ) := by
    exact_mod_cast triple_cover s
  have h4 : (s.descFactorial 3 : ℝ) = (s:ℝ) * ((s:ℝ)-1) * ((s:ℝ)-2) := by
    have : s.descFactorial 3 = (s-2) * ((s-1) * s) := by
      simp [Nat.descFactorial_succ]
    rw [this]
    push_cast [Nat.cast_sub (show 2 ≤ s by omega), Nat.cast_sub (show 1 ≤ s by omega)]
    ring
  have h5 : 3 * ((s:ℝ) * thr L s)
      = Real.sqrt (4608 * L / (s : ℝ)) * (s.descFactorial 3 : ℝ) / 8 := by
    rw [h4]
    unfold thr
    ring
  have h6 : (1 - Real.sqrt (4608 * L / (s : ℝ))) * (s.descFactorial 3 : ℝ) / 8
      = (s.descFactorial 3 : ℝ)/8 - 3 * ((s:ℝ) * thr L s) := by
    rw [h5]
    ring
  rw [h6]
  linarith

lemma good_total (t : ℕ) :
    ∑ Q : Fin n × Fin n → Bool, ∑ π : Equiv.Perm (Fin n), ((goodSet Q π t).card : ℝ)
      = (n.factorial : ℝ) * (n.descFactorial (3*t) : ℝ) *
        (2^(Fintype.card (Fin n × Fin n)) / 32^t) := by
  classical
  let F : (Fin 3 × Fin 3 → Bool) → ℝ := fun c =>
    if (∀ u, c (0,u) = true ∧ c (1,u) = false) ∨ (∀ u, c (0,u) = false ∧ c (2,u) = true) then 1 else 0
  have hF : ∑ c, F c = 16 := by
    have : (univ.filter (fun c : Fin 3 × Fin 3 → Bool =>
        (∀ u, c (0,u) = true ∧ c (1,u) = false) ∨ (∀ u, c (0,u) = false ∧ c (2,u) = true))).card
          = 16 := by
      decide +kernel
    simp only [F]
    rw [sum_boole, this]
    norm_num
  have one : ∀ (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n),
      ∑ Q : Fin n × Fin n → Bool, (if ∃ col, Good Q π a col then (1:ℝ) else 0)
        = 2^(Fintype.card (Fin n × Fin n)) / 32^t := by
    intro π a
    let g : Fin t × (Fin 3 × Fin 3) → Fin n × Fin n :=
      fun z => (a (z.1, z.2.2), π (a (z.1, z.2.2 + z.2.1)))
    have ginj : Function.Injective g := by
      rintro ⟨h, j, u⟩ ⟨h', j', u'⟩ H
      simp only [g, Prod.mk.injEq] at H
      have h1 := a.injective H.1
      have h2 := a.injective (π.injective H.2)
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1
      have := add_left_cancel h2.2
      subst this
      rfl
    have main := prod_blocks g ginj F
    rw [hF] at main
    simp only [Fintype.card_fin, Fintype.card_prod (Fin 3)] at main
    have hind : ∀ Q : Fin n × Fin n → Bool,
        (∏ h, F (fun b => Q (g (h, b)))) = if ∃ col, Good Q π a col then (1:ℝ) else 0 := by
      intro Q
      have iffh : (∃ col, Good Q π a col) ↔ ∀ h : Fin t,
          (∀ u, Q (g (h, (0,u))) = true ∧ Q (g (h, (1,u))) = false) ∨
          (∀ u, Q (g (h, (0,u))) = false ∧ Q (g (h, (2,u))) = true) := by
        simp only [g, add_zero]
        constructor
        · rintro ⟨col, G⟩ h
          have := G h
          unfold dlt at this
          cases hc : col h
          · right
            intro u
            simpa [hc] using this u
          · left
            intro u
            simpa [hc] using this u
        · intro H
          have : ∀ h : Fin t, ∃ c : Bool, ∀ u, Q (a (h, u), π (a (h, u))) = c ∧
              Q (a (h, u), π (a (h, u + dlt c))) = !c := by
            intro h
            rcases H h with H1 | H1
            · exact ⟨true, fun u => H1 u⟩
            · exact ⟨false, fun u => H1 u⟩
          choose col hcol using this
          exact ⟨col, hcol⟩
      by_cases hex : ∃ col, Good Q π a col
      · rw [if_pos hex]
        apply prod_eq_one
        intro h _
        simp only [F]
        rw [if_pos (iffh.mp hex h)]
      · rw [if_neg hex]
        rw [iffh, not_forall] at hex
        obtain ⟨h, hh⟩ := hex
        apply prod_eq_zero (mem_univ h)
        simp only [F]
        rw [if_neg hh]
    simp only [hind] at main
    have e1 : (2:ℝ)^(t*(3*3)) = 32^t * 16^t := by
      rw [← mul_pow, mul_comm, pow_mul]
      norm_num
    rw [e1] at main
    rw [eq_div_iff (by positivity)]
    have h16 : (16:ℝ)^t ≠ 0 := by positivity
    apply mul_right_cancel₀ h16
    rw [mul_assoc]
    exact main
  have hg : ∀ (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)),
      ((goodSet Q π t).card : ℝ)
        = ∑ a : (Fin t × Fin 3) ↪ Fin n, (if ∃ col, Good Q π a col then (1:ℝ) else 0) := by
    intro Q π
    unfold goodSet
    rw [sum_boole]
  simp only [hg]
  rw [sum_comm]
  have : ∀ π : Equiv.Perm (Fin n), ∑ Q : Fin n × Fin n → Bool,
      ∑ a : (Fin t × Fin 3) ↪ Fin n, (if ∃ col, Good Q π a col then (1:ℝ) else 0)
      = (n.descFactorial (3*t) : ℝ) * (2^(Fintype.card (Fin n × Fin n)) / 32^t) := by
    intro π
    rw [sum_comm]
    simp only [one]
    rw [sum_const, card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]
    simp only [Fintype.card_prod, Fintype.card_fin, mul_comm t 3]
  simp only [this]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

lemma exists_mask (L t : ℕ) (hL : 1 ≤ L) (hn : n + 2 ≤ 2^L) (ht : 3 * t ≤ n) :
    ∃ Q : Fin n × Fin n → Bool, Unif Q L ∧
      ∑ π : Equiv.Perm (Fin n), ((goodSet Q π t).card : ℝ)
        ≤ 2 * ((n.factorial : ℝ) * (n.descFactorial (3*t) : ℝ) / 32^t) := by
  classical
  by_contra hc
  set μ : ℝ := (n.factorial : ℝ) * (n.descFactorial (3*t) : ℝ) / 32^t with hμ
  have hμ0 : 0 < μ := by
    have h1 : 0 < n.descFactorial (3*t) := by
      rw [Nat.pos_iff_ne_zero]
      intro h
      rw [Nat.descFactorial_eq_zero_iff_lt] at h
      omega
    have h2 : (0:ℝ) < (n.descFactorial (3*t) : ℝ) := by exact_mod_cast h1
    have h3 : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    rw [hμ]
    positivity
  set W : ℝ := 2^(Fintype.card (Fin n × Fin n)) with hW
  have total := good_total (n := n) t
  have e : (n.factorial : ℝ) * (n.descFactorial (3*t) : ℝ) *
        (2^(Fintype.card (Fin n × Fin n)) / 32^t) = μ * W := by
    rw [hμ, hW]
    ring
  rw [e] at total
  have bad := badSet_small n L hL hn
  rw [← hW] at bad
  set G := (univ : Finset (Fin n × Fin n → Bool)) \ badSet n L with hG
  have hGc : (G.card : ℝ) = W - (badSet n L).card := by
    have h1 : G.card + (badSet n L).card = Fintype.card (Fin n × Fin n → Bool) := by
      rw [hG]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    rw [Fintype.card_fun, Fintype.card_bool] at h1
    have h2 : (G.card : ℝ) + (badSet n L).card = W := by
      rw [hW]
      exact_mod_cast h1
    linarith
  have h1 : ∑ _Q ∈ G, 2 * μ ≤ ∑ Q ∈ G, ∑ π : Equiv.Perm (Fin n), ((goodSet Q π t).card : ℝ) := by
    apply sum_le_sum
    intro Q hQ
    rw [hG, mem_sdiff] at hQ
    by_contra h
    exact hc ⟨Q, unif_of_not_bad L hL Q hQ.2, (not_le.mp h).le⟩
  have h2 : ∑ Q ∈ G, ∑ π : Equiv.Perm (Fin n), ((goodSet Q π t).card : ℝ)
      ≤ ∑ Q : Fin n × Fin n → Bool, ∑ π : Equiv.Perm (Fin n), ((goodSet Q π t).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  rw [sum_const, nsmul_eq_mul, hGc] at h1
  have h3 := h1.trans (h2.trans_eq total)
  have : 0 < W - 2 * (badSet n L).card := by linarith
  nlinarith [mul_pos hμ0 this]

lemma choose_step_up (m l : ℕ) : m.choose (l+1) ≤ (m+1) * m.choose l := by
  have h := Nat.choose_succ_right_eq m l
  calc m.choose (l+1) ≤ m.choose (l+1) * (l+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = m.choose l * (m - l) := h
    _ ≤ m.choose l * (m+1) := Nat.mul_le_mul_left _ (by omega)
    _ = (m+1) * m.choose l := mul_comm _ _

lemma choose_step_down (m l : ℕ) (hl : l < m) : m.choose l ≤ (m+1) * m.choose (l+1) := by
  have h := Nat.choose_succ_right_eq m l
  calc m.choose l ≤ m.choose l * (m - l) := Nat.le_mul_of_pos_right _ (by omega)
    _ = m.choose (l+1) * (l+1) := h.symm
    _ ≤ m.choose (l+1) * (m+1) := Nat.mul_le_mul_left _ (by omega)
    _ = (m+1) * m.choose (l+1) := mul_comm _ _

lemma choose_up (m k d : ℕ) : m.choose (k+d) ≤ (m+1)^d * m.choose k := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (choose_step_up m (k+d)).trans ?_
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ ih

lemma choose_down (m l d : ℕ) (h : l + d ≤ m) : m.choose l ≤ (m+1)^d * m.choose (l+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (choose_step_down m (l+d) (by omega))

lemma choose_shift (m k r j : ℕ) (hk : k ≤ m) (hj : j ≤ r) :
    (m+r).choose (k+j) ≤ (2*(m+1))^r * m.choose k := by
  rw [add_comm m r, Nat.add_choose_eq]
  have each : ∀ p ∈ antidiagonal (k+j), r.choose p.1 * m.choose p.2
      ≤ r.choose p.1 * ((m+1)^r * m.choose k) := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : r < p.1
    · rw [Nat.choose_eq_zero_of_lt h1]
      simp
    apply Nat.mul_le_mul_left
    rcases le_total k p.2 with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      refine (choose_up m k d).trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have := choose_down m p.2 d (by omega)
      rw [← hd] at this
      refine this.trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.pow_le_pow_right (by omega) (by omega)
  refine (sum_le_sum each).trans ?_
  rw [← sum_mul]
  have h2 : ∑ p ∈ antidiagonal (k+j), r.choose p.1 ≤ 2^r := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only []
    rw [← Nat.sum_range_choose r]
    have : ∑ i ∈ range (k+j).succ, r.choose i ≤ ∑ i ∈ range ((k+j).succ + (r+1)), r.choose i :=
      sum_le_sum_of_subset (range_mono (by omega))
    refine this.trans (le_of_eq ?_)
    symm
    apply sum_subset (range_mono (by omega))
    intro x _ hx
    rw [mem_range] at hx
    exact Nat.choose_eq_zero_of_lt (by omega)
  refine (Nat.mul_le_mul_right _ h2).trans (le_of_eq ?_)
  rw [mul_pow, mul_assoc]

lemma max_term (A B k : ℕ) (hk : k ≤ A + B) :
    (A+B).choose k * A^k * B^(A+B-k) ≤ (A+B).choose A * A^A * B^B := by
  set t := A + B with ht
  set T : ℕ → ℕ := fun k => t.choose k * A^k * B^(t-k) with hT
  have key : ∀ k < t, T (k+1) * ((k+1) * B) = T k * ((t-k) * A) := by
    intro k hk
    have h := Nat.choose_succ_right_eq t k
    have e : t - k = (t - (k+1)) + 1 := by omega
    simp only [hT]
    calc t.choose (k+1) * A^(k+1) * B^(t-(k+1)) * ((k+1) * B)
        = (t.choose (k+1) * (k+1)) * A^k * A * (B^(t-(k+1)) * B) := by ring
      _ = (t.choose k * (t-k)) * A^k * A * B^(t-k) := by rw [h, ← pow_succ, ← e]
      _ = t.choose k * A^k * B^(t-k) * ((t-k) * A) := by ring
  have goalT : T k ≤ T A := by
    have up : ∀ j < A, T j ≤ T (j+1) := by
      intro j hj
      rcases Nat.eq_zero_or_pos B with hB | hB
      · have e : t - j = (t - j - 1) + 1 := by omega
        have : T j = 0 := by
          simp only [hT]
          rw [e, pow_succ, hB]
          simp
        omega
      have h := key j (by omega)
      have hle : (j+1) * B ≤ (t-j) * A := by
        have h1 : j + 1 ≤ A := hj
        have h2 : B + 1 ≤ t - j := by omega
        calc (j+1) * B ≤ A * (t-j) := Nat.mul_le_mul h1 (by omega)
          _ = (t-j) * A := mul_comm _ _
      have hpos : 0 < (j+1) * B := Nat.mul_pos (by omega) hB
      have : T j * ((j+1) * B) ≤ T (j+1) * ((j+1) * B) := by
        rw [h]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right this hpos
    have down : ∀ j, A ≤ j → j < t → T (j+1) ≤ T j := by
      intro j hj hjt
      have hB : 0 < B := by omega
      have h := key j hjt
      have hle : (t-j) * A ≤ (j+1) * B := by
        have h1 : t - j ≤ B := by omega
        calc (t-j) * A ≤ B * (j+1) := Nat.mul_le_mul h1 (by omega)
          _ = (j+1) * B := mul_comm _ _
      have hpos : 0 < (j+1) * B := Nat.mul_pos (by omega) hB
      have : T (j+1) * ((j+1) * B) ≤ T j * ((j+1) * B) := by
        rw [h]
        exact Nat.mul_le_mul_left _ hle
      exact Nat.le_of_mul_le_mul_right this hpos
    rcases le_total k A with h | h
    · have : ∀ d j, j + d = A → T j ≤ T A := by
        intro d
        induction d with
        | zero =>
          intro j hj
          rw [show j = A by omega]
        | succ d ih =>
          intro j hj
          exact (up j (by omega)).trans (ih (j+1) (by omega))
      exact this (A-k) k (by omega)
    · have : ∀ j, A ≤ j → j ≤ t → T j ≤ T A := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j hj ih =>
          intro hjt
          exact (down j hj (by omega)).trans (ih (by omega))
      exact this k h hk
  simp only [hT] at goalT
  have e : t - A = B := by omega
  rwa [e] at goalT

lemma pow_le_max (A B : ℕ) :
    (A+B)^(A+B) ≤ (A+B+1) * ((A+B).choose A * A^A * B^B) := by
  have h := add_pow A B (A+B)
  rw [h]
  have : ∀ k ∈ range (A+B+1), A^k * B^(A+B-k) * (((A+B).choose k : ℕ) : ℕ)
      ≤ (A+B).choose A * A^A * B^B := by
    intro k hk
    rw [mem_range] at hk
    have := max_term A B k (by omega)
    calc A^k * B^(A+B-k) * (A+B).choose k = (A+B).choose k * A^k * B^(A+B-k) := by ring
      _ ≤ _ := this
  have h2 := sum_le_card_nsmul _ _ _ this
  simpa using h2

lemma pow_le_two (A B : ℕ) : (A+B)^(A+B) ≤ 2^(A+B) * (A^A * B^B) := by
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    simp only [zero_add, pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    simp only [add_zero, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have ht : (0:ℝ) < (A:ℝ) + B := by linarith
  have key : ∀ x : ℝ, 0 < x → x * (Real.log ((A:ℝ)+B) - Real.log 2 - Real.log x)
      ≤ ((A:ℝ)+B)/2 - x := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((A:ℝ)+B)/(2*x) by positivity)
    rw [Real.log_div ht.ne' (by positivity), Real.log_mul two_ne_zero hx.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : x * (((A:ℝ)+B)/(2*x) - 1) = ((A:ℝ)+B)/2 - x := by
      field_simp
    rw [h3] at h2
    linarith
  have k1 := key A hA'
  have k2 := key B hB'
  have main : Real.log (((A:ℝ)+B)^(A+B)) ≤ Real.log (2^(A+B) * ((A:ℝ)^A * (B:ℝ)^B)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).mp main
  exact_mod_cast this

lemma choose_triple (A B : ℕ) :
    (3*(A+B)).choose (3*A) ≤ (A+B+1) * 4^(A+B) * (A+B).choose A := by
  set t := A + B with ht
  have h1 : (3*t).choose (3*A) * ((3*A)^(3*A) * (3*B)^(3*B)) ≤ (3*t)^(3*t) := by
    have h := add_pow (3*A) (3*B) (3*t)
    have e : 3*A + 3*B = 3*t := by omega
    rw [e] at h
    conv_rhs => rw [h]
    have e2 : 3*t - 3*A = 3*B := by omega
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show 3*A < 3*t+1 by omega)))
    rw [e2, Nat.cast_id, mul_comm]
  have h2 : (3*t).choose (3*A) * (A^A * B^B)^3 ≤ (t^t)^3 := by
    have e1 : (3*A)^(3*A) * (3*B)^(3*B) = 3^(3*t) * (A^A * B^B)^3 := by
      have : 3*t = 3*A + 3*B := by omega
      rw [this, mul_pow 3 A, mul_pow 3 B, pow_mul' A, pow_mul' B, pow_add, mul_pow (A^A)]
      ring
    have e2 : (3*t)^(3*t) = 3^(3*t) * (t^t)^3 := by
      rw [mul_pow, pow_mul' t]
    rw [e1, e2, mul_left_comm] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : t^t ≤ 2^t * (A^A * B^B) := pow_le_two A B
  have h4 : t^t ≤ (t+1) * (t.choose A * A^A * B^B) := pow_le_max A B
  have pos : 0 < A^A * B^B := by
    have : ∀ x : ℕ, 0 < x^x := by
      intro x
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp
      · exact pow_pos h _
    exact Nat.mul_pos (this A) (this B)
  have h5 : (t^t)^3 ≤ ((t+1) * 4^t * t.choose A) * (A^A * B^B)^3 := by
    have : (t^t)^3 = (t^t * t^t) * t^t := by ring
    rw [this]
    refine (Nat.mul_le_mul (Nat.mul_le_mul h3 h3) h4).trans (le_of_eq ?_)
    have : (4:ℕ)^t = 2^t * 2^t := by
      rw [← mul_pow]
      norm_num
    rw [this]
    ring
  exact Nat.le_of_mul_le_mul_right (h2.trans h5) (pow_pos pos 3)

lemma key_count (n t p q A B : ℕ) (hp : 3*A ≤ p) (hq : 3*B ≤ q) (hpq : p + q = n)
    (hAB : A + B = t) :
    n.descFactorial (3*t) * (A.factorial * B.factorial)
      ≤ ((t+1) * (2*(n+1))^(n - 3*t)) *
        (p.descFactorial (3*A) * q.descFactorial (3*B) * 4^t * t.factorial) := by
  have ht : 3*t ≤ n := by omega
  set r := n - 3*t with hr
  set p' := p - 3*A with hp'
  set q' := q - 3*B with hq'
  have hpr : p' + q' = r := by omega
  have e1 : r.factorial * n.descFactorial (3*t) = n.factorial := Nat.factorial_mul_descFactorial ht
  have e2 : p'.factorial * p.descFactorial (3*A) = p.factorial := Nat.factorial_mul_descFactorial hp
  have e3 : q'.factorial * q.descFactorial (3*B) = q.factorial := Nat.factorial_mul_descFactorial hq
  have e4 : n.choose p * p.factorial * q.factorial = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ n by omega)
    have : n - p = q := by omega
    rwa [this] at h
  have e5 : t.choose A * A.factorial * B.factorial = t.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show A ≤ t by omega)
    have : t - A = B := by omega
    rwa [this] at h
  have e6 : p'.factorial * q'.factorial ≤ r.factorial := by
    rw [← hpr]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
  have hC : n.choose p ≤ (2*(n+1))^r * ((t+1) * 4^t * t.choose A) := by
    have h1 := choose_shift (3*t) (3*A) r p' (by omega) (by omega)
    have en : 3*t + r = n := by omega
    have ep : 3*A + p' = p := by omega
    rw [en, ep] at h1
    have h2 := choose_triple A B
    rw [hAB] at h2
    refine h1.trans (Nat.mul_le_mul ?_ h2)
    exact Nat.pow_le_pow_left (by omega) _
  apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos _)
  calc r.factorial * (n.descFactorial (3*t) * (A.factorial * B.factorial))
      = n.choose p * p.factorial * q.factorial * (A.factorial * B.factorial) := by
        rw [← mul_assoc, e1, e4]
    _ = n.choose p * ((p'.factorial * q'.factorial) *
          (p.descFactorial (3*A) * q.descFactorial (3*B))) * (A.factorial * B.factorial) := by
        rw [← e2, ← e3]; ring
    _ ≤ ((2*(n+1))^r * ((t+1) * 4^t * t.choose A)) * (r.factorial *
          (p.descFactorial (3*A) * q.descFactorial (3*B))) * (A.factorial * B.factorial) := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul hC (Nat.mul_le_mul_right _ e6)
    _ = r.factorial * (((t+1) * (2*(n+1))^r) *
          (p.descFactorial (3*A) * q.descFactorial (3*B) * 4^t * t.factorial)) := by
        rw [← e5]; ring

lemma sum_inv_sqrt (n t : ℕ) (h : 3*t ≤ n) :
    ∑ k ∈ range t, 1 / Real.sqrt ((n - 3*k : ℕ) : ℝ)
      ≤ 2 * (Real.sqrt n - Real.sqrt ((n - 3*t : ℕ) : ℝ)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have h1 := ih (by omega)
    have h2 : 1 / Real.sqrt ((n - 3*t : ℕ) : ℝ)
        ≤ 2 * (Real.sqrt ((n - 3*t : ℕ) : ℝ) - Real.sqrt ((n - 3*(t+1) : ℕ) : ℝ)) := by
      have e : ((n - 3*t : ℕ) : ℝ) = ((n - 3*(t+1) : ℕ) : ℝ) + 3 := by
        have : n - 3*t = n - 3*(t+1) + 3 := by omega
        rw [this]
        push_cast
        ring
      set y : ℝ := ((n - 3*(t+1) : ℕ) : ℝ)
      have hy : 0 ≤ y := Nat.cast_nonneg _
      rw [e]
      have ha : 0 < Real.sqrt (y+3) := Real.sqrt_pos.mpr (by linarith)
      have hb := Real.sqrt_nonneg y
      have hab : Real.sqrt y ≤ Real.sqrt (y+3) := Real.sqrt_le_sqrt (by linarith)
      have s1 := Real.sq_sqrt hy
      have s2 := Real.sq_sqrt (show 0 ≤ y+3 by linarith)
      rw [div_le_iff₀ ha]
      nlinarith [mul_le_mul_of_nonneg_left hab hb]
    linarith

lemma lam_lower (L n t : ℕ) (ht : 3*t ≤ n) (h : ∀ k < t, 36864 * L ≤ n - 3 * k) :
    1 ≤ lam L n t * (2:ℝ)^(768 * (Real.sqrt L * Real.sqrt n)) := by
  set x : ℕ → ℝ := fun k => Real.sqrt (9216 * L / ((n - 3 * k : ℕ) : ℝ)) with hx
  have h1 : Real.exp (-(2 * ∑ k ∈ range t, x k)) ≤ lam L n t := by
    unfold lam
    rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro k hk
    rw [mem_range] at hk
    have hh := half_bound L _ (h k hk)
    have h0 : 0 ≤ x k := Real.sqrt_nonneg _
    change Real.exp (-(2 * x k)) ≤ 1 - x k
    change x k ≤ 1/2 at hh
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h2 := Real.add_one_le_exp (2 * x k)
    have h3 : 0 ≤ 1 - x k := by linarith
    have := mul_le_mul_of_nonneg_left h2 h3
    nlinarith
  have h2 : ∑ k ∈ range t, x k ≤ 192 * (Real.sqrt L * Real.sqrt n) := by
    have e : ∀ k, x k = (96 * Real.sqrt L) * (1 / Real.sqrt ((n - 3*k : ℕ) : ℝ)) := by
      intro k
      simp only [hx]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show (9216:ℝ) = 96^2 by norm_num, Real.sqrt_sq (by norm_num)]
      ring
    simp only [e]
    rw [← mul_sum]
    have h3 := sum_inv_sqrt n t ht
    have h4 : ∑ k ∈ range t, 1 / Real.sqrt ((n - 3*k : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
      have := Real.sqrt_nonneg ((n - 3*t : ℕ) : ℝ)
      linarith
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 96 * Real.sqrt L by positivity)
    linarith
  set Z := Real.sqrt L * Real.sqrt n with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have h5 : Real.exp (384 * Z) ≤ (2:ℝ)^(768 * Z) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    have : (1/2 : ℝ) ≤ Real.log 2 := by linarith
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ 768 * Z by positivity)
    linarith
  have h6 : Real.exp (-(384 * Z)) ≤ lam L n t := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h1
    linarith
  have h7 : (1:ℝ) = Real.exp (-(384 * Z)) * Real.exp (384 * Z) := by
    rw [← Real.exp_add]
    simp
  rw [h7]
  exact mul_le_mul h6 h5 (Real.exp_pos _).le (le_trans (Real.exp_pos _).le h6)

lemma cube_le (L : ℕ) : L^3 ≤ 16 * 2^L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h : L < 12
    · interval_cases L <;> norm_num
    · obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L-1, by omega⟩
      have h1 := ih M (by omega)
      have h2 : (M+1)^3 ≤ 2 * M^3 := by
        have : 11 ≤ M := by omega
        nlinarith [Nat.mul_le_mul_right (M*M) this, Nat.mul_le_mul_right M this]
      rw [pow_succ 2]
      omega

lemma final_num (n t r : ℕ) (ht : 3*t ≤ n) (L : ℕ) (hL : L = 1 + Nat.log 2 (n+2))
    (hr : r ≤ 37000 * L) (h : ∀ k < t, 36864 * L ≤ n - 3 * k) :
    2 * (((t:ℝ)+1) * (2*((n:ℝ)+1))^r)
      ≤ (2:ℝ)^(700000 * (1 + Nat.sqrt ((n+1) * L))) * lam L n t := by
  set W := 1 + Nat.sqrt ((n+1) * L) with hW
  have hn : n + 2 < 2^L := by
    rw [hL, add_comm 1]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hn' : 2^L ≤ 2*(n+2) := by
    rw [hL, add_comm 1, pow_succ]
    have := Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  have hWs : (n+1) * L < W^2 := by
    rw [hW, sq]
    have h := Nat.lt_succ_sqrt ((n+1) * L)
    rw [Nat.succ_eq_add_one, Nat.add_comm (Nat.sqrt ((n+1) * L))] at h
    exact h
  have hL2 : L^2 ≤ 8 * W := by
    have h1 := cube_le L
    have h2 : L^3 ≤ 64 * (n+1) := by omega
    have h3 : (L^2)^2 ≤ (8*W)^2 := by
      have h4 : (L^2)^2 = L^3 * L := by ring
      rw [h4]
      have h5 := Nat.mul_le_mul_right L h2
      have h6 : 64 * (n+1) * L ≤ (8*W)^2 := by
        have : (8*W)^2 = 64 * W^2 := by ring
        rw [this, mul_assoc]
        exact Nat.mul_le_mul_left _ hWs.le
      exact h5.trans h6
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h3
  have hLW : L ≤ 8 * W := le_trans (Nat.le_self_pow (by norm_num) L) hL2
  have hnat : 1 + L + (L+1) * r ≤ 600000 * W := by
    have h1 : (L+1) * r ≤ (2*L) * (37000 * L) := Nat.mul_le_mul (by omega) hr
    have h2 : (2*L) * (37000 * L) = 74000 * L^2 := by ring
    have h3 := Nat.mul_le_mul_left 74000 hL2
    omega
  have h1 : 2 * (((t:ℝ)+1) * (2*((n:ℝ)+1))^r) ≤ (2:ℝ)^(1 + L + (L+1) * r) := by
    have a : t+1 ≤ 2^L := by omega
    have b : 2*(n+1) ≤ 2^(L+1) := by
      rw [pow_succ]
      omega
    have c : 2 * ((t+1) * (2*(n+1))^r) ≤ 2^(1 + L + (L+1) * r) := by
      rw [pow_add, pow_add, pow_one, pow_mul, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul a (Nat.pow_le_pow_left b _))
    exact_mod_cast c
  have hsq : Real.sqrt L * Real.sqrt n ≤ (W:ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_left (Nat.cast_nonneg _)]
    have c : L * n ≤ W^2 := by
      have : L * n ≤ (n+1) * L := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact_mod_cast c
  have h2 := lam_lower L n t ht h
  have hlam := lam_nonneg L n t h
  have h3 : (2:ℝ)^(768 * (Real.sqrt L * Real.sqrt n)) ≤ (2:ℝ)^(768 * W : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have h4 : 1 ≤ lam L n t * (2:ℝ)^(768 * W : ℕ) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 hlam)
  have h5 : (2:ℝ)^(1 + L + (L+1) * r) ≤ (2:ℝ)^(600000 * W) :=
    pow_le_pow_right₀ (by norm_num) hnat
  calc 2 * (((t:ℝ)+1) * (2*((n:ℝ)+1))^r) ≤ (2:ℝ)^(600000 * W) := h1.trans h5
    _ ≤ (2:ℝ)^(600000 * W) * (lam L n t * (2:ℝ)^(768 * W : ℕ)) :=
        le_mul_of_one_le_right (by positivity) h4
    _ = (2:ℝ)^(600000 * W + 768 * W) * lam L n t := by rw [pow_add]; ring
    _ ≤ (2:ℝ)^(700000 * W) * lam L n t :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hlam

lemma main (n : ℕ) :
    ∃ (P : Finset (Fin n × Fin n)) (t b : ℕ),
      3*t ≤ n ∧ n-3*t ≤ 700000 * (1 + Nat.log 2 (n+2)) ∧ 0 < b ∧
      (∀ π, b ≤ deg P t π) ∧
      (∑ π, deg P t π) ≤ 2^(700000 * (1 + Nat.sqrt ((n+1) * (1 + Nat.log 2 (n+2))))) * b * n.factorial := by
  classical
  set L := 1 + Nat.log 2 (n+2) with hL
  have hL1 : 1 ≤ L := by omega
  have hn2 : n + 2 ≤ 2^L := by
    rw [hL, add_comm 1]
    exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  set t := (n - 36864 * L)/3 with ht
  have h3t : 3*t ≤ n := by omega
  have hr : n - 3*t ≤ 37000 * L := by omega
  have hbig : ∀ k < t, 36864 * L ≤ n - 3 * k := by omega
  obtain ⟨Q, U, hsum⟩ := exists_mask (n := n) L t hL1 hn2 h3t
  set P := univ.filter (fun z => Q z = true) with hP
  obtain ⟨π0, _, hmin⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n)))
    (deg P t) univ_nonempty
  set R : Bool → Finset (Fin n) := fun c => univ.filter (fun i => Q (i, π0 i) = c) with hR
  set p := (R true).card with hp
  set q := (R false).card with hq
  have hpq : p + q = n := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => Q (i, π0 i) = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
    rw [hp, hq]
    exact h
  have hdisj : Disjoint (R true) (R false) := by
    rw [disjoint_left]
    intro i h1 h2
    simp only [hR, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  set col := pat t p q with hcol
  have hcnt : 3 * cnt true col ≤ p ∧ 3 * cnt false col ≤ q := by
    apply pat_cnt
    · omega
    · rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · left
        have := hbig (t-1) (by omega)
        omega
  set A := cnt true col with hA
  set B := cnt false col with hB
  have hAB : A + B = t := cnt_add col
  have hseq := seq_bound Q π0 L hL1 U t R hdisj (by rw [← hp, ← hq, hpq]; exact hbig)
  rw [← hp, ← hq, hpq, ← hcol, ← hA, ← hB] at hseq
  have hlow : (seqSet Q π0 t col R).card ≤ (A.factorial * B.factorial * 3^t) * deg P t π0 := by
    have inj : ∀ g ∈ seqSet Q π0 t col R, Function.Injective (fun z : Fin t × Fin 3 => g z.1 z.2) := by
      intro g hg
      unfold seqSet at hg
      rw [mem_filter] at hg
      exact hg.2.2.1
    let φ : seqSet Q π0 t col R → ((Fin t × Fin 3) ↪ Fin n) := fun g => ⟨_, inj g.1 g.2⟩
    have φinj : Function.Injective φ := by
      intro g g' h
      apply Subtype.ext
      funext i u
      exact DFunLike.congr_fun h (i, u)
    have h1 := deg_lower Q π0 col ((univ : Finset (seqSet Q π0 t col R)).image φ) (by
      intro a ha
      rw [mem_image] at ha
      obtain ⟨⟨g, hg⟩, _, rfl⟩ := ha
      unfold seqSet at hg
      rw [mem_filter] at hg
      obtain ⟨_, g1, _, g3⟩ := hg
      intro i u
      refine ⟨?_, g3 i u⟩
      have := g1 i u
      simp only [hR, mem_filter, mem_univ, true_and] at this
      exact this)
    rw [card_image_of_injective _ φinj, card_univ, Fintype.card_coe] at h1
    exact h1
  set d := deg P t π0 with hd
  set dp := p.descFactorial (3*A) with hdp
  set dq := q.descFactorial (3*B) with hdq
  have hdp0 : 0 < dp := by
    rw [Nat.pos_iff_ne_zero, hdp, Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hdq0 : 0 < dq := by
    rw [Nat.pos_iff_ne_zero, hdq, Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hlam : 0 < lam L n t := by
    unfold lam
    apply prod_pos
    intro k hk
    rw [mem_range] at hk
    have := half_bound L _ (hbig k hk)
    linarith
  have h1 : lam L n t * ((dp:ℝ) * dq) ≤ 8^t * (A.factorial * B.factorial * 3^t : ℝ) * d := by
    have h2 : lam L n t * ((dp:ℝ) * dq) / 8^t ≤ (A.factorial * B.factorial * 3^t : ℝ) * d := by
      refine hseq.trans ?_
      exact_mod_cast hlow
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exfalso
      rw [h] at h1
      have : 0 < lam L n t * ((dp:ℝ) * dq) := by
        have a : (0:ℝ) < dp := by exact_mod_cast hdp0
        have b : (0:ℝ) < dq := by exact_mod_cast hdq0
        positivity
      simp only [Nat.cast_zero, mul_zero] at h1
      linarith
    · exact h
  refine ⟨P, t, d, h3t, by omega, hd0, fun π => hmin π (mem_univ _), ?_⟩
  set S := ∑ π, deg P t π with hS
  have hup : S * (t.factorial * 3^t) ≤ ∑ π : Equiv.Perm (Fin n), (goodSet Q π t).card := by
    rw [hS, sum_mul]
    exact sum_le_sum (fun π _ => deg_upper Q π)
  have hup' : (S:ℝ) * (t.factorial * 3^t)
      ≤ 2 * ((n.factorial : ℝ) * (n.descFactorial (3*t) : ℝ) / 32^t) := by
    refine le_trans ?_ hsum
    exact_mod_cast hup
  have hkey := key_count n t p q A B hcnt.1 hcnt.2 hpq hAB
  rw [← hdp, ← hdq] at hkey
  have hkey' : (n.descFactorial (3*t) : ℝ) * (A.factorial * B.factorial)
      ≤ (((t:ℝ)+1) * (2*((n:ℝ)+1))^(n - 3*t)) * ((dp:ℝ) * dq * 4^t * t.factorial) := by
    exact_mod_cast hkey
  have hfin := final_num n t (n - 3*t) h3t L hL hr hbig
  set W := 700000 * (1 + Nat.sqrt ((n+1) * L)) with hW
  have goalR : (S:ℝ) ≤ 2^W * d * n.factorial := by
    set N : ℝ := (n.factorial : ℝ) with hN
    set D : ℝ := (n.descFactorial (3*t) : ℝ) with hD
    set T : ℝ := (t.factorial : ℝ) with hT
    set AB : ℝ := (A.factorial : ℝ) * (B.factorial : ℝ) with hABr
    set X : ℝ := ((t:ℝ)+1) * (2*((n:ℝ)+1))^(n - 3*t) with hX
    set Y : ℝ := (dp:ℝ) * dq with hY
    set lm := lam L n t with hlm
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hT0 : 0 < T := by
      rw [hT]
      exact_mod_cast t.factorial_pos
    have hAB0 : 0 < AB := by
      have a : (0:ℝ) < A.factorial := by exact_mod_cast A.factorial_pos
      have b : (0:ℝ) < B.factorial := by exact_mod_cast B.factorial_pos
      rw [hABr]
      positivity
    have hY0 : 0 < Y := by
      have a : (0:ℝ) < dp := by exact_mod_cast hdp0
      have b : (0:ℝ) < dq := by exact_mod_cast hdq0
      rw [hY]
      positivity
    have hX0 : 0 ≤ X := by
      rw [hX]
      positivity
    have e96 : (32:ℝ)^t * 3^t = 8^t * 3^t * 4^t := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      norm_num
    have s1 : (S:ℝ) * T * (8^t * 3^t * 4^t) ≤ 2 * N * D := by
      have := mul_le_mul_of_nonneg_right hup' (show (0:ℝ) ≤ 32^t by positivity)
      have e : 2 * (N * D / 32^t) * 32^t = 2 * N * D := by
        field_simp
      rw [e] at this
      rw [← e96]
      linarith
    have s2 : (S:ℝ) * T * (8^t * 3^t * 4^t) * AB ≤ 2 * N * (X * (Y * 4^t * T)) := by
      have a := mul_le_mul_of_nonneg_right s1 hAB0.le
      have b := mul_le_mul_of_nonneg_left hkey' (show 0 ≤ 2 * N by positivity)
      linarith
    have s3 : (S:ℝ) * (8^t * 3^t * AB) ≤ 2 * X * N * Y := by
      have h4 : (0:ℝ) < T * 4^t := by positivity
      apply le_of_mul_le_mul_right _ h4
      linarith
    have s4 : 2 * X * N * Y ≤ 2^W * lm * N * Y := by
      have := mul_le_mul_of_nonneg_right hfin (mul_nonneg hN0 hY0.le)
      linarith
    have s5 : 2^W * lm * N * Y ≤ 2^W * N * (8^t * (AB * 3^t) * d) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2^W * N by positivity)
      linarith
    have s6 : (S:ℝ) * (8^t * 3^t * AB) ≤ (2^W * d * N) * (8^t * 3^t * AB) := by
      have := s3.trans (s4.trans s5)
      linarith
    exact le_of_mul_le_mul_right s6 (by positivity)
  exact_mod_cast goalR

end PEqualNP.Outside.L_pcx_561

theorem PEqualNP.Outside.L_pcx_561 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∃ K : Nat, ∀ n : Nat,
  let V := Fin n
  let E := K * (1 + Nat.sqrt ((n+1) * (1 + Nat.log 2 (n+2))))
  ∃ (P : Finset (V × V)) (t b : Nat),
    3*t ≤ n ∧ n-3*t ≤ K * (1 + Nat.log 2 (n+2)) ∧ 0 < b ∧
    let cube := fun (F : Finset (Equiv.Perm V)) =>
      ∃ (σ : Equiv.Perm V) (a : (Fin t × Fin 3) ↪ V),
        (∀ h u, (a (h,u), σ (a (h,u))) ∈ P ∧
          (a (h,u), σ (a (h,u+1))) ∉ P) ∧
        ∀ π : Equiv.Perm V, π ∈ F ↔ ∃ x : Fin t → Bool,
          (∀ i, (∀ z, a z ≠ i) → π i = σ i) ∧
          ∀ h u, π (a (h,u)) = σ (a (h, if x h then u+1 else u))
    let cat := (Finset.univ : Finset (Finset (Equiv.Perm V))).filter cube
    (∀ π : Equiv.Perm V, b ≤ (cat.filter (fun F => π ∈ F)).card) ∧
      cat.card * 2^t ≤ 2^E * b * n.factorial := by
  refine ⟨700000, fun n => ?_⟩
  intro V E
  obtain ⟨P, t, b, h1, h2, h3, h4, h5⟩ := PEqualNP.Outside.L_pcx_561.main n
  refine ⟨P, t, b, h1, h2, h3, ?_⟩
  intro cube cat
  have hcat : ∀ F, F ∈ cat ↔ PEqualNP.Outside.L_pcx_561.IsCube P t F := by
    intro F
    simp only [cat, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [cube, PEqualNP.Outside.L_pcx_561.IsCube]
    refine exists_congr fun σ => exists_congr fun a => and_congr Iff.rfl
      (forall_congr' fun π => iff_congr Iff.rfl (exists_congr fun x => ?_))
    refine and_congr Iff.rfl (forall_congr' fun h => forall_congr' fun u => ?_)
    cases x h <;> simp
  have hdeg : ∀ π : Equiv.Perm (Fin n),
      (cat.filter (fun F => π ∈ F)).card = PEqualNP.Outside.L_pcx_561.deg P t π := by
    intro π
    unfold PEqualNP.Outside.L_pcx_561.deg
    congr 1
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcat]
  refine ⟨fun π => ?_, ?_⟩
  · refine (h4 π).trans (le_of_eq ?_)
    rw [← hdeg π]
    congr
  · have hsize : ∀ F ∈ cat, F.card = 2^t := by
      intro F hF
      rw [hcat, PEqualNP.Outside.L_pcx_561.isCube_iff] at hF
      obtain ⟨σ, a, _, rfl⟩ := hF
      exact PEqualNP.Outside.L_pcx_561.stdCube_card σ a
    have hcount : cat.card * 2^t = ∑ π : Equiv.Perm (Fin n), PEqualNP.Outside.L_pcx_561.deg P t π := by
      have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := cat) (fun π F => π ∈ F)
      have h6 : ∀ π : Equiv.Perm (Fin n),
          (cat.bipartiteAbove (fun π F => π ∈ F) π).card = PEqualNP.Outside.L_pcx_561.deg P t π := by
        intro π
        rw [← hdeg π]
        congr 1
      have h7 : ∀ F ∈ cat,
          ((Finset.univ : Finset (Equiv.Perm (Fin n))).bipartiteBelow (fun π F => π ∈ F) F).card = 2^t := by
        intro F hF
        rw [← hsize F hF]
        congr 1
        ext π
        simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and]
      rw [Finset.sum_congr rfl (fun π _ => h6 π), Finset.sum_congr rfl h7, Finset.sum_const,
        smul_eq_mul] at hd
      exact hd.symm
    rw [hcount]
    exact h5
