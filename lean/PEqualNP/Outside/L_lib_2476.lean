import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2476_aux

theorem z01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
theorem zdbl : ∀ t : ZMod 2, t + t = 0 := by decide

theorem vdbl {r : Nat} (a : Fin r → ZMod 2) : a + a = 0 := by
  funext i; exact zdbl (a i)

def Tr {S : Type} {k : Nat} (z : Fin k → Equiv.Perm S) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v z' => ∃ j, z j v = z' ∨ z j z' = v) x y

def Cm {S : Type} {k : Nat} (z : Fin k → Equiv.Perm S) (b : Equiv.Perm S) : Prop :=
  ∀ j x, b (z j x) = z j (b x)

def Acp {S : Type} {h k : Nat} (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) : Prop :=
  ∃ f : Equiv.Perm S, ∀ b, Cm z b → ∃ a, Cm w a ∧ ∀ x, b (f x) = f (a x)

theorem rigid {S : Type} {k : Nat} (z : Fin k → Equiv.Perm S) (hz : Tr z) (g g' : Equiv.Perm S)
    (hg : Cm z g) (hg' : Cm z g') (x0 : S) (h0 : g x0 = g' x0) : g = g' := by
  ext y
  have hy := hz x0 y
  induction hy with
  | refl => exact h0
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨j, h | h⟩
    · rw [← h, hg, hg', ih]
    · have : z j (g c) = z j (g' c) := by rw [← hg, ← hg', h, ih]
      exact (z j).injective this

section T
variable {S : Type} {r : Nat} (e : S ≃ (Fin r → ZMod 2))

def tau (a : Fin r → ZMod 2) : Equiv.Perm S := (e.trans (Equiv.addRight a)).trans e.symm

theorem e_tau (a : Fin r → ZMod 2) (x : S) : e (tau e a x) = e x + a := by
  simp [tau]

theorem tau_eq (a : Fin r → ZMod 2) (x y : S) (h : e y = e x + a) : tau e a x = y := by
  apply e.injective; rw [e_tau, h]

theorem tau_tau (a b : Fin r → ZMod 2) (x : S) : tau e a (tau e b x) = tau e (b + a) x := by
  apply e.injective; rw [e_tau, e_tau, e_tau, add_assoc]

theorem tau_zero (x : S) : tau e 0 x = x := by
  apply e.injective; rw [e_tau, add_zero]

theorem tau_inj (a a' : Fin r → ZMod 2) (x : S) (h : tau e a x = tau e a' x) : a = a' := by
  have := congrArg e h
  rw [e_tau, e_tau] at this
  exact add_left_cancel this

theorem tau_comm (a b : Fin r → ZMod 2) (x : S) : tau e a (tau e b x) = tau e b (tau e a x) := by
  rw [tau_tau, tau_tau, add_comm]

def wm (j : Fin r) : Equiv.Perm S := tau e (Pi.single j 1)

theorem cm_w (a : Fin r → ZMod 2) : Cm (wm e) (tau e a) := by
  intro j x; exact tau_comm e _ _ x

theorem reach (rel : S → S → Prop)
    (hstep : ∀ (j : Fin r) (x : S), Relation.ReflTransGen rel x (tau e (Pi.single j 1) x)) :
    ∀ m : Nat, m ≤ r → ∀ a : Fin r → ZMod 2, (∀ i : Fin r, m ≤ i.val → a i = 0) →
      ∀ x : S, Relation.ReflTransGen rel x (tau e a x) := by
  intro m
  induction m with
  | zero =>
    intro _ a ha x
    have : a = 0 := by funext i; exact ha i (Nat.zero_le _)
    rw [this, tau_zero]
  | succ m ih =>
    intro hm a ha x
    have hdec : a = Function.update a ⟨m, hm⟩ 0 + Pi.single ⟨m, hm⟩ (a ⟨m, hm⟩) := by
      funext j
      by_cases hj : j = ⟨m, hm⟩
      · subst hj; simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    have h1 := ih (Nat.le_of_succ_le hm) (Function.update a ⟨m, hm⟩ 0) (by
      intro i hi
      by_cases hj : i = ⟨m, hm⟩
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        apply ha
        have : i.val ≠ m := fun h => hj (Fin.ext h)
        omega) x
    rw [hdec, ← tau_tau]
    refine h1.trans ?_
    rcases z01 (a ⟨m, hm⟩) with h0 | h1'
    · rw [h0]
      have : (Pi.single (⟨m, hm⟩ : Fin r) (0 : ZMod 2) : Fin r → ZMod 2) = 0 := by simp
      rw [this, tau_zero]
    · rw [h1']
      exact hstep _ _

theorem reach_all (rel : S → S → Prop)
    (hstep : ∀ (j : Fin r) (x : S), Relation.ReflTransGen rel x (tau e (Pi.single j 1) x)) (x y : S) :
    Relation.ReflTransGen rel x y := by
  have h := reach e rel hstep r (le_refl r) (e y - e x) (fun i hi => absurd i.2 (by omega)) x
  rw [tau_eq e (e y - e x) x y (by abel)] at h
  exact h

theorem tr_w : Tr (wm e) := by
  intro x y
  refine reach_all e _ (fun j x => ?_) x y
  exact Relation.ReflTransGen.single ⟨j, Or.inl rfl⟩

theorem sym_w (g : Equiv.Perm S) (hg : Cm (wm e) g) : ∃ a, g = tau e a := by
  refine ⟨e (g (e.symm 0)), rigid (wm e) (tr_w e) g _ hg (cm_w e _) (e.symm 0) ?_⟩
  symm
  apply tau_eq
  simp

variable (L : Fin r)

def halfFun (c : Fin r → ZMod 2) (x : S) : S :=
  if e x L = 0 then tau e (Function.update c L 0) x else x

theorem half_inv (c : Fin r → ZMod 2) : Function.Involutive (halfFun e L c) := by
  intro x
  unfold halfFun
  by_cases h : e x L = 0
  · have h2 : e (tau e (Function.update c L 0) x) L = 0 := by
      rw [e_tau]; simp [h]
    rw [if_pos h, if_pos h2, tau_tau, vdbl, tau_zero]
  · rw [if_neg h, if_neg h]

def half (c : Fin r → ZMod 2) : Equiv.Perm S := Function.Involutive.toPerm (halfFun e L c) (half_inv e L c)

theorem half_apply (c : Fin r → ZMod 2) (x : S) :
    half e L c x = if e x L = 0 then tau e (Function.update c L 0) x else x := rfl

def vm (j : Fin r) : Equiv.Perm S := if j = L then tau e (Pi.single L 1) else half e L (Pi.single j 1)

theorem vm_L : vm e L L = tau e (Pi.single L 1) := by simp [vm]

theorem vm_ne (j : Fin r) (hj : j ≠ L) (x : S) :
    vm e L j x = if e x L = 0 then tau e (Pi.single j 1) x else x := by
  have hu : Function.update (Pi.single j (1 : ZMod 2) : Fin r → ZMod 2) L 0 = Pi.single j 1 := by
    funext i
    by_cases hi : i = L
    · subst hi; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · rw [Function.update_of_ne hi]
  simp only [vm, if_neg hj, half_apply, hu]

theorem cm_v (a : Fin r → ZMod 2) (ha : a L = 0) : Cm (vm e L) (tau e a) := by
  intro j x
  by_cases hj : j = L
  · subst hj; rw [vm_L]; exact tau_comm e _ _ x
  · rw [vm_ne e L j hj, vm_ne e L j hj]
    have h1 : e (tau e a x) L = e x L := by rw [e_tau]; simp [ha]
    rw [h1]
    by_cases h : e x L = 0
    · rw [if_pos h, if_pos h]; exact tau_comm e _ _ x
    · rw [if_neg h, if_neg h]

theorem tr_v : Tr (vm e L) := by
  intro x y
  refine reach_all e _ (fun j x => ?_) x y
  by_cases hj : j = L
  · subst hj
    exact Relation.ReflTransGen.single ⟨j, Or.inl (by rw [vm_L])⟩
  · by_cases h : e x L = 0
    · exact Relation.ReflTransGen.single ⟨j, Or.inl (by rw [vm_ne e L j hj, if_pos h])⟩
    · have h1 : e x L = 1 := (z01 _).resolve_left h
      have s1 : e (tau e (Pi.single L 1) x) L = 0 := by
        rw [e_tau]; simp [h1]; exact zdbl 1
      have st1 : Relation.ReflTransGen (fun v z' => ∃ j, vm e L j v = z' ∨ vm e L j z' = v) x
          (tau e (Pi.single L 1) x) := Relation.ReflTransGen.single ⟨L, Or.inl (by rw [vm_L])⟩
      have st2 : Relation.ReflTransGen (fun v z' => ∃ j, vm e L j v = z' ∨ vm e L j z' = v)
          (tau e (Pi.single L 1) x) (tau e (Pi.single j 1) (tau e (Pi.single L 1) x)) :=
        Relation.ReflTransGen.single ⟨j, Or.inl (by rw [vm_ne e L j hj, if_pos s1])⟩
      have st3 : Relation.ReflTransGen (fun v z' => ∃ j, vm e L j v = z' ∨ vm e L j z' = v)
          (tau e (Pi.single j 1) (tau e (Pi.single L 1) x))
          (tau e (Pi.single L 1) (tau e (Pi.single j 1) (tau e (Pi.single L 1) x))) :=
        Relation.ReflTransGen.single ⟨L, Or.inl (by rw [vm_L])⟩
      have fin : tau e (Pi.single L 1) (tau e (Pi.single j 1) (tau e (Pi.single L 1) x))
          = tau e (Pi.single j 1) x := by
        rw [tau_comm e (Pi.single L 1) (Pi.single j 1), tau_tau e (Pi.single L 1) (Pi.single L 1), vdbl, tau_zero]
      rw [fin] at st3
      exact (st1.trans st2).trans st3

theorem sym_v (j0 : Fin r) (hj0 : j0 ≠ L) (g : Equiv.Perm S) (hg : Cm (vm e L) g) :
    ∃ a, a L = 0 ∧ g = tau e a := by
  have hx0 : e (e.symm 0) L = 0 := by simp
  have key : e (g (e.symm 0)) L = 0 := by
    by_contra hne
    have h1 := hg j0 (e.symm 0)
    rw [vm_ne e L j0 hj0, vm_ne e L j0 hj0, if_pos hx0, if_neg hne] at h1
    have h2 := g.injective h1
    have h3 := congrArg e h2
    rw [e_tau] at h3
    simp at h3
  refine ⟨e (g (e.symm 0)), key, rigid (vm e L) (tr_v e L) g _ hg (cm_v e L _ key) (e.symm 0) ?_⟩
  symm
  apply tau_eq
  simp

end T

section U
variable {S : Type} {r : Nat} (e : S ≃ (Fin r → ZMod 2)) (L : Fin r)

theorem acc_vw {k : Nat} (j0 : Fin r) (hj0 : j0 ≠ L) (z : Fin k → Equiv.Perm S)
    (h : Acp (vm e L) z) : Acp (wm e) z := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, fun b hb => ?_⟩
  obtain ⟨a, ha, hab⟩ := hf b hb
  obtain ⟨c, _, rfl⟩ := sym_v e L j0 hj0 a ha
  exact ⟨tau e c, cm_w e c, hab⟩

def mv (φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (d : Fin r → ZMod 2) (c : Fin r → ZMod 2) :
    Fin r → ZMod 2 := c + (φ c + c L) • d

theorem mv_L (φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (d : Fin r → ZMod 2) (hd : d L = 1)
    (c : Fin r → ZMod 2) : mv L φ d c L = φ c := by
  simp only [mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd, mul_one]
  linear_combination zdbl (c L)

theorem mv_add (φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (d : Fin r → ZMod 2)
    (c c' : Fin r → ZMod 2) : mv L φ d (c + c') = mv L φ d c + mv L φ d c' := by
  funext i
  simp only [mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add]
  ring

theorem mv_inv (φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (d : Fin r → ZMod 2) (hφ : φ d = 1)
    (hd : d L = 1) : Function.Involutive (mv L φ d) := by
  intro c
  funext i
  simp only [mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul, hφ, hd, mul_one]
  linear_combination 2 * zdbl ((φ c + c L) * d i)

theorem ex_d (φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hφ : φ ≠ 0) : ∃ d, φ d = 1 ∧ d L = 1 := by
  have hu : ∃ u, φ u ≠ 0 := by
    by_contra h
    apply hφ
    ext u
    by_contra h2
    exact h ⟨_, h2⟩
  obtain ⟨u, hu⟩ := hu
  have hu1 : φ u = 1 := (z01 _).resolve_left hu
  rcases z01 (u L) with h0 | h1
  · rcases z01 (φ (Pi.single L 1)) with g0 | g1
    · refine ⟨u + Pi.single L 1, ?_, ?_⟩
      · rw [map_add, hu1, g0, add_zero]
      · simp [h0]
    · exact ⟨Pi.single L 1, g1, by simp⟩
  · exact ⟨u, hu1, h1⟩

theorem acc_wv {k : Nat} (hk : k < r) (z : Fin k → Equiv.Perm S) (hz : Tr z)
    (h : Acp (wm e) z) : Acp (vm e L) z := by
  obtain ⟨f, hf⟩ := h
  have hf' : ∀ b, Cm z b → ∃ c, ∀ x, b (f x) = f (tau e c x) := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := hf b hb
    obtain ⟨c, rfl⟩ := sym_w e a ha
    exact ⟨c, hab⟩
  let H : Submodule (ZMod 2) (Fin r → ZMod 2) :=
    { carrier := {c | ∃ b, Cm z b ∧ ∀ x, b (f x) = f (tau e c x)}, add_mem' := by
        rintro c1 c2 ⟨b1, h1, e1⟩ ⟨b2, h2, e2⟩
        refine ⟨b2 * b1, ?_, ?_⟩
        · intro j x
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, h2]
        · intro x
          rw [Equiv.Perm.mul_apply, e1, e2, tau_tau]
      zero_mem' := ⟨1, fun j x => rfl, fun x => by rw [tau_zero]; rfl⟩
      smul_mem' := by
        rintro s c ⟨b, h1, e1⟩
        rcases z01 s with h0 | h1'
        · rw [h0, zero_smul]
          exact ⟨1, fun j x => rfl, fun x => by rw [tau_zero]; rfl⟩
        · rw [h1', one_smul]
          exact ⟨b, h1, e1⟩ }
  have hH : H ≠ ⊤ := by
    intro hTop
    have hall : ∀ c : Fin r → ZMod 2, ∃ b, Cm z b ∧ ∀ x, b (f x) = f (tau e c x) := by
      intro c
      have : c ∈ H := by rw [hTop]; exact Submodule.mem_top
      exact this
    choose bb hbb1 hbb2 using hall
    have hx : ∀ x : S, tau e (e x) (e.symm 0) = x := by
      intro x; apply tau_eq; simp
    have hcs : ∀ j, tau e (e (f.symm (z j (f (e.symm 0))))) (e.symm 0) = f.symm (z j (f (e.symm 0))) :=
      fun j => hx _
    have hz1 : ∀ j x, z j (f x) = f (tau e (e (f.symm (z j (f (e.symm 0))))) x) := by
      intro j x
      calc z j (f x) = z j (f (tau e (e x) (e.symm 0))) := by rw [hx]
        _ = z j (bb (e x) (f (e.symm 0))) := by rw [hbb2]
        _ = bb (e x) (z j (f (e.symm 0))) := (hbb1 (e x) j _).symm
        _ = bb (e x) (f (tau e (e (f.symm (z j (f (e.symm 0))))) (e.symm 0))) := by
            rw [hcs, Equiv.apply_symm_apply]
        _ = f (tau e (e x) (tau e (e (f.symm (z j (f (e.symm 0))))) (e.symm 0))) := by rw [hbb2]
        _ = f (tau e (e (f.symm (z j (f (e.symm 0))))) (tau e (e x) (e.symm 0))) := by rw [tau_comm]
        _ = f (tau e (e (f.symm (z j (f (e.symm 0))))) x) := by rw [hx]
    have hspan : ∀ y : S, ∃ c ∈ Submodule.span (ZMod 2)
        (Set.range (fun j => e (f.symm (z j (f (e.symm 0)))))), y = f (tau e c (e.symm 0)) := by
      intro y
      have hy := hz (f (e.symm 0)) y
      induction hy with
      | refl => exact ⟨0, Submodule.zero_mem _, by rw [tau_zero]⟩
      | @tail p q _ hstep ih =>
        obtain ⟨c, hc, rfl⟩ := ih
        rcases hstep with ⟨j, h | h⟩
        · refine ⟨c + e (f.symm (z j (f (e.symm 0)))),
            Submodule.add_mem _ hc (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
          rw [← h, hz1, tau_tau]
        · refine ⟨c + e (f.symm (z j (f (e.symm 0)))),
            Submodule.add_mem _ hc (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
          apply (z j).injective
          rw [h, hz1, tau_tau, add_assoc, vdbl, add_zero]
    have htop : Submodule.span (ZMod 2)
        (Set.range (fun j => e (f.symm (z j (f (e.symm 0)))))) = ⊤ := by
      rw [eq_top_iff]
      intro c0 _
      obtain ⟨c, hc, hcc⟩ := hspan (f (tau e c0 (e.symm 0)))
      have := tau_inj e c0 c (e.symm 0) (f.injective hcc)
      rw [this]; exact hc
    have h1 := finrank_range_le_card (R := ZMod 2) (fun j : Fin k => e (f.symm (z j (f (e.symm 0)))))
    rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h1
    simp at h1
    omega
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top H (lt_top_iff_ne_top.2 hH)
  obtain ⟨d, hd1, hd2⟩ := ex_d L φ hφ
  have hσ : ∀ x, e (((e.trans (Function.Involutive.toPerm (mv L φ d) (mv_inv L φ d hd1 hd2))).trans e.symm) x)
      = mv L φ d (e x) := by
    intro x; simp
  refine ⟨((e.trans (Function.Involutive.toPerm (mv L φ d) (mv_inv L φ d hd1 hd2))).trans e.symm).trans f,
    fun b hb => ?_⟩
  obtain ⟨c, hc⟩ := hf' b hb
  have hcH : c ∈ H := ⟨b, hb, hc⟩
  have hφc : φ c = 0 := LinearMap.mem_ker.1 (hle hcH)
  refine ⟨tau e (mv L φ d c), cm_v e L _ (by rw [mv_L L φ d hd2, hφc]), fun x => ?_⟩
  show b (f (((e.trans (Function.Involutive.toPerm (mv L φ d) (mv_inv L φ d hd1 hd2))).trans e.symm) x))
    = f (((e.trans (Function.Involutive.toPerm (mv L φ d) (mv_inv L φ d hd1 hd2))).trans e.symm)
      (tau e (mv L φ d c) x))
  rw [hc]
  refine congrArg f ?_
  apply e.injective
  rw [e_tau, hσ, hσ, e_tau, mv_add, mv_inv L φ d hd1 hd2 c]

theorem nacc (j0 : Fin r) (hj0 : j0 ≠ L) : ¬ Acp (vm e L) (wm e) := by
  rintro ⟨f, hf⟩
  have hall : ∀ c : Fin r → ZMod 2, ∃ c' : Fin r → ZMod 2, c' L = 0 ∧ ∀ x, tau e c (f x) = f (tau e c' x) := by
    intro c
    obtain ⟨a, ha, hab⟩ := hf (tau e c) (cm_w e c)
    obtain ⟨c', hc', rfl⟩ := sym_v e L j0 hj0 a ha
    exact ⟨c', hc', hab⟩
  choose ψ h1 h2 using hall
  have hinj : Function.Injective ψ := by
    intro c1 c2 h
    have e1 := h2 c1 (e.symm 0)
    have e2 := h2 c2 (e.symm 0)
    rw [h] at e1
    exact tau_inj e c1 c2 _ (e1.trans e2.symm)
  obtain ⟨c, hc⟩ := Finite.injective_iff_surjective.1 hinj (Pi.single L 1)
  have := h1 c
  rw [hc] at this
  simp at this

theorem acc_ww : Acp (wm e) (wm e) := ⟨1, fun b hb => ⟨b, hb, fun x => rfl⟩⟩

end U

theorem main (r : Nat) (hr : 2 ≤ r) : ∃ w v : Fin r → Equiv.Perm (Fin (2 ^ r)), Tr w ∧ Tr v ∧
    (∀ k : Nat, k < r → ∀ z : Fin k → Equiv.Perm (Fin (2 ^ r)), Tr z → (Acp w z ↔ Acp v z)) ∧
    ∃ z : Fin r → Equiv.Perm (Fin (2 ^ r)), Tr z ∧ Acp w z ∧ ¬ Acp v z := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ r) ≃ (Fin r → ZMod 2)) :=
    ⟨Fintype.equivOfCardEq (by simp [ZMod.card])⟩
  have hj0 : (⟨0, by omega⟩ : Fin r) ≠ ⟨r - 1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  exact ⟨wm e, vm e ⟨r - 1, by omega⟩, tr_w e, tr_v e _,
    fun k hk z hz => ⟨acc_wv e _ hk z hz, acc_vw e _ _ hj0 z⟩,
    wm e, tr_w e, acc_ww e, nacc e _ _ hj0⟩

end PEqualNP.Outside.L_lib_2476_aux

open PEqualNP.Outside.L_lib_2476_aux in
theorem PEqualNP.Outside.L_lib_2476 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ r : Nat, 2 ≤ r →
  let S := Fin (2 ^ r)
  let G := (Finset.univ : Finset (Equiv.Perm S))
  let trans := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y
  let sym := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    G.filter (fun g => ∀ j x, g (w j x) = w j (g x))
  let accepts := fun {h k : Nat} (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) =>
    ∃ f ∈ G, ∀ b ∈ sym z, ∃ a ∈ sym w, ∀ x, b (f x) = f (a x)
  ∃ w v : Fin r → Equiv.Perm S, trans w ∧ trans v ∧
    (∀ k : Nat, k < r → ∀ z : Fin k → Equiv.Perm S, trans z →
      (accepts w z ↔ accepts v z)) ∧
    ∃ z : Fin r → Equiv.Perm S, trans z ∧ accepts w z ∧ ¬ accepts v z) := by
  intro r hr S G trans sym accepts
  have key : ∀ {h k : Nat} (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S),
      accepts w z ↔ Acp w z := by
    intro h k w z
    simp only [accepts, sym, G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  obtain ⟨w, v, h1, h2, h3, z, h4, h5, h6⟩ := main r hr
  refine ⟨w, v, h1, h2, fun k hk z hz => ?_, z, h4, (key w z).2 h5, fun h => h6 ((key v z).1 h)⟩
  rw [key, key]
  exact h3 k hk z hz
