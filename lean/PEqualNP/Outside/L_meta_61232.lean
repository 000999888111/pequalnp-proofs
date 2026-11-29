import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61232_aux

open Finset

variable {n : Nat}

def act (e : Equiv.Perm (Fin 3)) (x : Fin n → Fin 3) : Fin n → Fin 3 := fun i => e (x i)

@[simp] lemma act_apply (e : Equiv.Perm (Fin 3)) (x : Fin n → Fin 3) (i : Fin n) :
    act e x i = e (x i) := rfl

lemma act_mul (e f : Equiv.Perm (Fin 3)) (x : Fin n → Fin 3) :
    act e (act f x) = act (e * f) x := by
  funext i; simp [Equiv.Perm.mul_apply]

lemma act_one (x : Fin n → Fin 3) : act 1 x = x := by
  funext i; simp

def actEquiv (e : Equiv.Perm (Fin 3)) : (Fin n → Fin 3) ≃ (Fin n → Fin 3) where
  toFun := act e
  invFun := act e⁻¹
  left_inv := fun x => by funext i; simp
  right_inv := fun x => by funext i; simp

def k (a b : Fin 3) : ℚ := if a = b then 2 else 1

def l (a b : Fin 3) : ℚ := if a = b then 3/4 else -1/4

def K (z t : Fin n → Fin 3) : ℚ := ∏ i, k (z i) (t i)

def L (z t : Fin n → Fin 3) : ℚ := ∏ i, l (z i) (t i)

lemma k_inv (e : Equiv.Perm (Fin 3)) (a b : Fin 3) : k (e a) (e b) = k a b := by
  simp [k]

lemma K_inv (e : Equiv.Perm (Fin 3)) (z t : Fin n → Fin 3) :
    K (act e z) (act e t) = K z t := by
  unfold K; simp [k_inv]

lemma ksum (x : Fin 3) : ∑ a, k x a = 4 := by
  fin_cases x <;> simp [Fin.sum_univ_three, k] <;> norm_num

lemma lk (x y : Fin 3) : ∑ a, l x a * k a y = if x = y then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_three, l, k] <;> norm_num

lemma Ksum (z : Fin n → Fin 3) : ∑ t, K z t = 4 ^ n := by
  unfold K
  rw [← Fintype.prod_sum (fun i a => k (z i) a)]
  simp [ksum]

lemma LK (u t : Fin n → Fin 3) : ∑ z, L u z * K z t = if u = t then 1 else 0 := by
  unfold L K
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => l (u i) a * k a (t i))]
  simp_rw [lk]
  rw [Fintype.prod_boole]
  simp [funext_iff]

lemma Kinj (D : (Fin n → Fin 3) → ℚ) (h : ∀ z, ∑ t, K z t * D t = 0) : ∀ u, D u = 0 := by
  intro u
  have : D u = ∑ t, (∑ z, L u z * K z t) * D t := by
    simp_rw [LK]; simp
  rw [this]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ z, ∑ t, L u z * K z t * D t = L u z * ∑ t, K z t * D t := by
    intro z; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  simp_rw [this, h]; simp

lemma card6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  rw [Finset.card_univ, Fintype.card_perm]; rfl

section words

variable (words : SimpleGraph (Fin n) → Finset (Fin n → Fin 3))
  (hw : ∀ G z, z ∈ words G ↔ ∀ i j, G.Adj i j → z i ≠ z j)

include hw in
lemma words_act (e : Equiv.Perm (Fin 3)) (G : SimpleGraph (Fin n)) (z : Fin n → Fin 3) :
    act e z ∈ words G ↔ z ∈ words G := by
  simp [hw]

include hw in
lemma InvSum (e : Equiv.Perm (Fin 3)) (G : SimpleGraph (Fin n)) (φ : (Fin n → Fin 3) → ℚ) :
    ∑ z ∈ words G, φ (act e z) = ∑ z ∈ words G, φ z := by
  apply Finset.sum_nbij' (act e) (act e⁻¹)
  · intro a ha; exact (words_act words hw e G a).2 ha
  · intro a ha; exact (words_act words hw e⁻¹ G a).2 ha
  · intro a _; funext i; simp
  · intro a _; funext i; simp
  · intro a _; rfl

def kerset (z : Fin n → Fin 3) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => z p.1 = z p.2)

lemma exists_perm (z w : Fin n → Fin 3) (h : ∀ i j, z i = z j ↔ w i = w j) :
    ∃ σ : Equiv.Perm (Fin 3), w = act σ z := by
  classical
  let f : Fin 3 → Fin 3 := fun a => if hh : ∃ i, z i = a then w hh.choose else a
  have hf : ∀ i, f (z i) = w i := by
    intro i
    have hh : ∃ j, z j = z i := ⟨i, rfl⟩
    simp only [f, dif_pos hh]
    exact (h _ _).1 hh.choose_spec
  have hinj : Set.InjOn f (Set.range z) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [hf, hf] at hij
    exact (h i j).2 hij
  have hmaps : (Set.range z).MapsTo f (Finset.univ : Finset (Fin 3)) := by
    intro x _; simp
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (by simp) hmaps hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)), ?_⟩
  funext i
  have := hg (z i) ⟨i, rfl⟩
  simp only [act_apply, Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  rw [this, hf]

include hw in
lemma h_zero (g : (Fin n → Fin 3) → ℚ) (H : ∀ G, ∑ z ∈ words G, g z = 0) :
    ∀ z, ∑ e : Equiv.Perm (Fin 3), g (act e z) = 0 := by
  set h : (Fin n → Fin 3) → ℚ := fun z => ∑ e : Equiv.Perm (Fin 3), g (act e z) with hh
  have hinv : ∀ σ z, h (act σ z) = h z := by
    intro σ z
    simp only [hh, act_mul]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ (fun _ => rfl)
  have hsum : ∀ G, ∑ z ∈ words G, h z = 0 := by
    intro G
    simp only [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro e _
    rw [InvSum words hw e G g]
    exact H G
  have main : ∀ m, ∀ z, (kerset z).card = m → h z = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro z hz
      let G : SimpleGraph (Fin n) :=
        { Adj := fun i j => z i ≠ z j
          symm := ⟨fun i j hij => Ne.symm hij⟩
          loopless := ⟨fun i hi => hi rfl⟩ }
      have hmem : ∀ w, w ∈ words G ↔ ∀ i j, z i ≠ z j → w i ≠ w j := by
        intro w; rw [hw]
      have hsub : ∀ w ∈ words G, kerset w ⊆ kerset z := by
        intro w hwG p hp
        simp only [kerset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        by_contra hne
        exact (hmem w).1 hwG p.1 p.2 hne hp
      have key : ∀ w ∈ words G, h w = if (kerset w).card = m then h z else 0 := by
        intro w hwG
        have hle := Finset.card_le_card (hsub w hwG)
        split_ifs with hc
        · have heq : kerset w = kerset z :=
            Finset.eq_of_subset_of_card_le (hsub w hwG) (by omega)
          have hiff : ∀ i j, z i = z j ↔ w i = w j := by
            intro i j
            have := congrArg (fun s => (i, j) ∈ s) heq
            simp only [kerset, Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact Iff.of_eq this.symm
          obtain ⟨σ, rfl⟩ := exists_perm z w hiff
          exact hinv σ z
        · exact ih _ (by omega) w rfl
      have h0 := hsum G
      rw [Finset.sum_congr rfl key, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
        nsmul_eq_mul] at h0
      have hzmem : z ∈ (words G).filter (fun w => (kerset w).card = m) := by
        rw [Finset.mem_filter]
        refine ⟨(hmem z).2 (fun i j hij => hij), hz⟩
      have hpos : (((words G).filter (fun w => (kerset w).card = m)).card : ℚ) ≠ 0 := by
        have := Finset.card_pos.2 ⟨z, hzmem⟩
        exact_mod_cast this.ne'
      exact (mul_eq_zero.1 h0).resolve_left hpos
  intro z
  exact main _ z rfl

end words

section orbit

variable (orbit : (Fin n → Fin 3) → Finset (Fin n → Fin 3))
  (ho : ∀ x y, y ∈ orbit x ↔ ∃ e : Equiv.Perm (Fin 3), ∀ i, y i = e (x i))

include ho in
lemma mem_orbit (x y : Fin n → Fin 3) : y ∈ orbit x ↔ ∃ e, y = act e x := by
  rw [ho]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e, funext he⟩
  · rintro ⟨e, rfl⟩; exact ⟨e, fun i => rfl⟩

include ho in
lemma self_mem (x : Fin n → Fin 3) : x ∈ orbit x :=
  (mem_orbit orbit ho x x).2 ⟨1, (act_one x).symm⟩

include ho in
lemma orbit_eq (x y : Fin n → Fin 3) (hy : y ∈ orbit x) : orbit y = orbit x := by
  obtain ⟨e, rfl⟩ := (mem_orbit orbit ho x y).1 hy
  ext w
  rw [mem_orbit orbit ho, mem_orbit orbit ho]
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨f * e, act_mul f e x⟩
  · rintro ⟨f, rfl⟩
    refine ⟨f * e⁻¹, ?_⟩
    rw [act_mul, mul_assoc, inv_mul_cancel, mul_one]

def stab (t : Fin n → Fin 3) : Nat :=
  ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun e => act e t = t)).card

include ho in
lemma fiber (t : Fin n → Fin 3) (f : (Fin n → Fin 3) → ℚ) :
    ∑ e : Equiv.Perm (Fin 3), f (act e t) = (stab t : ℚ) * ∑ w ∈ orbit t, f w := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := orbit t) (g := fun e => act e t)
    (fun e _ => (mem_orbit orbit ho t _).2 ⟨e, rfl⟩), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨σ, rfl⟩ := (mem_orbit orbit ho t w).1 hw
  rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_filter.1 he).2]),
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  unfold stab
  apply Finset.card_nbij' (fun e => σ⁻¹ * e) (fun e => σ * e)
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
    rw [← act_mul, he, act_mul, inv_mul_cancel, act_one]
  · intro e he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he ⊢
    rw [← act_mul, he]
  · intro e _; simp
  · intro e _; simp

include ho in
lemma OS (t : Fin n → Fin 3) (c : (Fin n → Fin 3) → ℚ) :
    (∑ e : Equiv.Perm (Fin 3), c (act e t)) * ((orbit t).card : ℚ) =
      6 * ∑ w ∈ orbit t, c w := by
  have h1 := fiber orbit ho t c
  have h2 := fiber orbit ho t (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  rw [Fintype.card_perm] at h2
  have h6 : ((Nat.factorial (Fintype.card (Fin 3)) : ℕ) : ℚ) = 6 := by
    simp [Nat.factorial]
  rw [h6] at h2
  rw [h1, h2]; ring

end orbit

lemma sumPerm (c : (Fin n → Fin 3) → ℚ) (z : Fin n → Fin 3) :
    ∑ e : Equiv.Perm (Fin 3), ∑ t, c t * K (act e z) t =
      ∑ t, K z t * ∑ e : Equiv.Perm (Fin 3), c (act e t) := by
  have : ∀ e : Equiv.Perm (Fin 3), ∑ t, c t * K (act e z) t = ∑ t, c (act e t) * K z t := by
    intro e
    rw [← (actEquiv e).sum_comp]
    apply Finset.sum_congr rfl
    intro t _
    show c (act e t) * K (act e z) (act e t) = _
    rw [K_inv]
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma core (words : SimpleGraph (Fin n) → Finset (Fin n → Fin 3))
    (hw : ∀ G z, z ∈ words G ↔ ∀ i j, G.Adj i j → z i ≠ z j)
    (c : (Fin n → Fin 3) → ℚ) (s : ℚ) :
    (∀ G, ∑ z ∈ words G, ∑ t, c t * K z t = s * ((words G).card : ℚ)) ↔
      ∀ t, (4 : ℚ) ^ n * ∑ e : Equiv.Perm (Fin 3), c (act e t) = 6 * s := by
  have h4 : (4 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro H
    have hz := h_zero words hw (fun z => ∑ t, c t * K z t - s) (by
      intro G
      rw [Finset.sum_sub_distrib, H G, Finset.sum_const, nsmul_eq_mul]; ring)
    have hz' : ∀ z, ∑ t, K z t * ∑ e : Equiv.Perm (Fin 3), c (act e t) = 6 * s := by
      intro z
      have := hz z
      rw [Finset.sum_sub_distrib, Finset.sum_const, card6, sumPerm] at this
      simp only [nsmul_eq_mul] at this
      push_cast at this
      linarith
    have hD := Kinj (fun t => ∑ e : Equiv.Perm (Fin 3), c (act e t) - 6 * s / 4 ^ n) (by
      intro z
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hz', ← Finset.sum_mul, Ksum]
      field_simp; ring)
    intro t
    have := hD t
    field_simp at this
    linarith
  · intro H G
    have hC : ∀ t, ∑ e : Equiv.Perm (Fin 3), c (act e t) = 6 * s / 4 ^ n := by
      intro t; rw [eq_div_iff h4]; linarith [H t]
    have hS : ∀ z, ∑ e : Equiv.Perm (Fin 3), ∑ t, c t * K (act e z) t = 6 * s := by
      intro z
      rw [sumPerm]
      simp_rw [hC]
      rw [← Finset.sum_mul, Ksum]
      field_simp
    have h6 : ∑ z ∈ words G, ∑ e : Equiv.Perm (Fin 3), ∑ t, c t * K (act e z) t =
        (6 : ℚ) * ∑ z ∈ words G, ∑ t, c t * K z t := by
      rw [Finset.sum_comm (s := words G) (t := (Finset.univ : Finset (Equiv.Perm (Fin 3))))]
      rw [Finset.sum_congr rfl (fun e _ => InvSum words hw e G (fun z => ∑ t, c t * K z t))]
      rw [Finset.sum_const, card6, nsmul_eq_mul]; norm_num
    rw [Finset.sum_congr rfl (fun z _ => hS z), Finset.sum_const, nsmul_eq_mul] at h6
    linarith

def fixc (e : Equiv.Perm (Fin 3)) : Nat :=
  ((Finset.univ : Finset (Fin 3)).filter (fun a => e a = a)).card

lemma fix_card (e : Equiv.Perm (Fin 3)) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun x => act e x = x)).card = (fixc e) ^ n := by
  have : (Finset.univ : Finset (Fin n → Fin 3)).filter (fun x => act e x = x) =
      Fintype.piFinset (fun _ => (Finset.univ : Finset (Fin 3)).filter (fun a => e a = a)) := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [this, Fintype.card_piFinset]
  simp [fixc]

lemma sum_fix (hn : 0 < n) : ∑ e : Equiv.Perm (Fin 3), (fixc e) ^ n = 3 ^ n + 3 := by
  rw [Finset.sum_comp (fun m => m ^ n) fixc]
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).image fixc = {0, 1, 3} := by decide
  have c0 : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun e => fixc e = 0)).card = 2 := by
    decide
  have c1 : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun e => fixc e = 1)).card = 3 := by
    decide
  have c3 : ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun e => fixc e = 3)).card = 1 := by
    decide
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    c0, c1, c3]
  simp [zero_pow hn.ne']
  ring

section orbit2

variable (orbit : (Fin n → Fin 3) → Finset (Fin n → Fin 3))
  (ho : ∀ x y, y ∈ orbit x ↔ ∃ e : Equiv.Perm (Fin 3), ∀ i, y i = e (x i))

include ho in
lemma stab_mul (t : Fin n → Fin 3) : (stab t : ℚ) * ((orbit t).card : ℚ) = 6 := by
  have h2 := fiber orbit ho t (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  rw [Fintype.card_perm] at h2
  have h6 : ((Nat.factorial (Fintype.card (Fin 3)) : ℕ) : ℚ) = 6 := by
    simp [Nat.factorial]
  rw [h6] at h2
  exact h2.symm

include ho in
lemma card_pos' (t : Fin n → Fin 3) : ((orbit t).card : ℚ) ≠ 0 := by
  have := Finset.card_pos.2 ⟨t, self_mem orbit ho t⟩
  exact_mod_cast this.ne'

include ho in
lemma card_orbits (hn : 0 < n) :
    6 * ((Finset.univ : Finset (Fin n → Fin 3)).image orbit).card = 3 ^ n + 3 := by
  have A : (∑ x : Fin n → Fin 3, (stab x : ℚ)) =
      6 * (((Finset.univ : Finset (Fin n → Fin 3)).image orbit).card : ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin n → Fin 3)).image orbit) (g := orbit)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro O hO
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hO
    have hf : (Finset.univ : Finset (Fin n → Fin 3)).filter (fun x => orbit x = orbit t) =
        orbit t := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
      · intro h; rw [← h]; exact self_mem orbit ho x
      · intro h; exact orbit_eq orbit ho t x h
    rw [hf]
    have hO' := card_pos' orbit ho t
    have : ∀ x ∈ orbit t, (stab x : ℚ) = 6 / (orbit t).card := by
      intro x hx
      have := stab_mul orbit ho x
      rw [orbit_eq orbit ho t x hx] at this
      rw [eq_div_iff hO']; exact this
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    field_simp
    simp
  have B : (∑ x : Fin n → Fin 3, (stab x : ℚ)) = 3 ^ n + 3 := by
    have : ∑ x : Fin n → Fin 3, stab x = ∑ e : Equiv.Perm (Fin 3),
        ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun x => act e x = x)).card := by
      unfold stab; simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [← Nat.cast_sum, this]
    simp_rw [fix_card]
    rw [sum_fix hn]; push_cast; ring
  have : ((6 * ((Finset.univ : Finset (Fin n → Fin 3)).image orbit).card : ℕ) : ℚ) =
      ((3 ^ n + 3 : ℕ) : ℚ) := by push_cast; linarith
  exact_mod_cast this

noncomputable def repO (O : Finset (Fin n → Fin 3)) : Fin n → Fin 3 :=
  Classical.epsilon (fun w => w ∈ O)

include ho in
lemma rep_mem (t : Fin n → Fin 3) : repO (orbit t) ∈ orbit t :=
  Classical.epsilon_spec ⟨t, self_mem orbit ho t⟩

include ho in
lemma repSum (f : Finset (Fin n → Fin 3) → ℚ) (t : Fin n → Fin 3) :
    ∑ w ∈ orbit t, (if w = repO (orbit w) then f (orbit w) else 0) = f (orbit t) := by
  rw [Finset.sum_congr rfl (fun w hw => by rw [orbit_eq orbit ho t w hw])]
  rw [Finset.sum_ite_eq']
  simp [rep_mem orbit ho t]

end orbit2

end PEqualNP.Outside.L_meta_61232_aux

open PEqualNP.Outside.L_meta_61232_aux in
theorem PEqualNP.Outside.L_meta_61232 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat), 0 < n →
  let W := Fin n → Fin 3
  let same := fun (x y : W) => ∃ e : Equiv.Perm (Fin 3), ∀ i, y i = e (x i)
  let orbit := fun (x : W) => (Finset.univ : Finset W).filter (same x)
  let words := fun (G : SimpleGraph (Fin n)) =>
    (Finset.univ : Finset W).filter (fun z => ∀ i j, G.Adj i j → z i ≠ z j)
  let query := fun (G : SimpleGraph (Fin n)) (t : W) =>
    (words G).sum (fun z => (2 : Nat) ^ ((Finset.univ : Finset (Fin n)).filter
      (fun i => z i = t i)).card)
  let recovers := fun (c : W → ℚ) (s : ℚ) => ∀ G : SimpleGraph (Fin n),
    (Finset.univ : Finset W).sum (fun t => c t * (query G t : ℚ)) =
      s * ((words G).card : ℚ)
  (∀ (c : W → ℚ) (s : ℚ), recovers c s ↔
    ∀ t : W, (4 : ℚ)^n * (orbit t).sum c = s * ((orbit t).card : ℚ)) ∧
  (∀ q : Nat, (∃ c : W → ℚ, recovers c 1 ∧
    ((Finset.univ : Finset W).filter (fun t => c t ≠ 0)).card ≤ q) ↔
    (3^n + 3) / 6 ≤ q) ∧
  (∀ d : Nat, (∃ v : W → ℤ, recovers (fun t => (v t : ℚ)) (d : ℚ)) ↔ 4^n ∣ d) := by
  intro n hn W same orbit words query recovers
  have ho : ∀ x y, y ∈ orbit x ↔ ∃ e : Equiv.Perm (Fin 3), ∀ i, y i = e (x i) := by
    intro x y; simp only [orbit, same, Finset.mem_filter, Finset.mem_univ, true_and]
  have hw : ∀ (G : SimpleGraph (Fin n)) (z : Fin n → Fin 3),
      z ∈ words G ↔ ∀ i j, G.Adj i j → z i ≠ z j := by
    intro G z; simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
  have hq : ∀ G t, ((query G t : ℕ) : ℚ) = ∑ z ∈ words G, K z t := by
    intro G t
    simp only [query]
    push_cast
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.prod_const, Finset.prod_filter]
    unfold K
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : z i = t i <;> simp [h, k]
  have hrec : ∀ c s, recovers c s ↔
      ∀ G, ∑ z ∈ words G, ∑ t, c t * K z t = s * ((words G).card : ℚ) := by
    intro c s
    have e : ∀ G, ∑ t, c t * ∑ z ∈ words G, K z t = ∑ z ∈ words G, ∑ t, c t * K z t := by
      intro G; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    simp only [recovers, hq]
    refine forall_congr' fun G => ⟨fun h => ?_, fun h => ?_⟩
    · rw [← e G]; convert h
    · convert (e G).trans h
  have P1 : ∀ (c : W → ℚ) (s : ℚ), recovers c s ↔
      ∀ t : W, (4 : ℚ)^n * (orbit t).sum c = s * ((orbit t).card : ℚ) := by
    intro c s
    rw [hrec, core words hw]
    apply forall_congr'
    intro t
    have hOS := OS orbit ho t c
    have hO := card_pos' orbit ho t
    constructor
    · intro hC
      linear_combination (-(4:ℚ)^n/6) * hOS + (((orbit t).card : ℚ)/6) * hC
    · intro hc
      apply mul_right_cancel₀ hO
      linear_combination (4:ℚ)^n * hOS + 6 * hc
  have h6k := card_orbits orbit ho hn
  have hk : (3 ^ n + 3) / 6 = ((Finset.univ : Finset (Fin n → Fin 3)).image orbit).card := by
    rw [← h6k]; exact Nat.mul_div_cancel_left _ (by norm_num)
  refine ⟨P1, ?_, ?_⟩
  · intro q
    rw [hk]
    constructor
    · rintro ⟨c, hc, hcq⟩
      rw [P1] at hc
      have key : ∀ S : Finset W, (∀ w, c w ≠ 0 → w ∈ S) →
          ((Finset.univ : Finset (Fin n → Fin 3)).image orbit).card ≤ S.card := by
        intro S hS
        refine le_trans (Finset.card_le_card (t := S.image orbit) ?_) Finset.card_image_le
        intro O hO
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hO
        have hne : (orbit t).sum c ≠ 0 := by
          intro h0
          have := hc t
          rw [h0, mul_zero, one_mul] at this
          exact card_pos' orbit ho t this.symm
        obtain ⟨w, hwO, hcw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact Finset.mem_image.2 ⟨w, hS w hcw, orbit_eq orbit ho t w hwO⟩
      have := le_trans (key _ (fun w hw => by simp [hw])) hcq
      omega
    · intro hq'
      refine ⟨fun t => if t = repO (orbit t) then 1 * ((orbit t).card : ℚ) / 4 ^ n else 0,
        ?_, ?_⟩
      · rw [P1]
        intro t
        rw [repSum orbit ho (fun O => 1 * (O.card : ℚ) / 4 ^ n) t]
        field_simp
      · refine le_trans ?_ hq'
        refine le_trans (Finset.card_le_card (t := ((Finset.univ : Finset (Fin n → Fin 3)).image
          orbit).image repO) ?_) Finset.card_image_le
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_cases h : t = repO (orbit t)
        · exact Finset.mem_image.2 ⟨orbit t, Finset.mem_image_of_mem _ (Finset.mem_univ _), h.symm⟩
        · exact absurd (if_neg h) ht
  · intro d
    constructor
    · rintro ⟨v, hv⟩
      rw [P1] at hv
      let t0 : Fin n → Fin 3 := fun _ => 0
      have horb : orbit t0 = (Finset.univ : Finset (Fin 3)).image (fun a => fun _ : Fin n => a) := by
        ext y
        rw [mem_orbit orbit ho, Finset.mem_image]
        constructor
        · rintro ⟨e, rfl⟩; exact ⟨e 0, Finset.mem_univ _, rfl⟩
        · rintro ⟨a, -, rfl⟩
          refine ⟨Equiv.swap 0 a, ?_⟩
          funext i; simp [t0]
      have hcard : (orbit t0).card = 3 := by
        rw [horb, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact congrFun hab ⟨0, hn⟩
      have h1 := hv t0
      rw [hcard] at h1
      have h2 : ((4 ^ n : ℤ) * ∑ w ∈ orbit t0, v w : ℤ) = (d : ℤ) * 3 := by
        have : ((4 ^ n * ∑ w ∈ orbit t0, v w : ℤ) : ℚ) = (((d : ℤ) * 3 : ℤ) : ℚ) := by
          push_cast; push_cast at h1; linarith
        exact_mod_cast this
      have h3 : ((4 ^ n : ℕ) : ℤ) ∣ ((d * 3 : ℕ) : ℤ) := by
        push_cast; exact ⟨_, h2.symm⟩
      have h4 : 4 ^ n ∣ d * 3 := Int.natCast_dvd_natCast.1 h3
      exact (Nat.Coprime.pow_left n (by norm_num : Nat.Coprime 4 3)).dvd_of_dvd_mul_right h4
    · rintro ⟨m, rfl⟩
      refine ⟨fun t => if t = repO (orbit t) then (m : ℤ) * ((orbit t).card : ℤ) else 0, ?_⟩
      rw [P1]
      intro t
      have hc : ∀ w, (((if w = repO (orbit w) then (m : ℤ) * ((orbit w).card : ℤ) else 0 : ℤ)) : ℚ)
          = if w = repO (orbit w) then (m : ℚ) * ((orbit w).card : ℚ) else 0 := by
        intro w; split_ifs <;> push_cast <;> rfl
      simp only [hc]
      rw [repSum orbit ho (fun O => (m : ℚ) * (O.card : ℚ)) t]
      push_cast; ring
