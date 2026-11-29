import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_2475.FreeAction

variable {Γ S I : Type*} [Group Γ]

def Free (ρ : Γ →* Equiv.Perm S) : Prop := ∀ g x, ρ g x = x → g = 1

def Preserves (color : S → I) (ρ : Γ →* Equiv.Perm S) : Prop :=
  ∀ g x, color (ρ g x) = color x

def rel (ρ : Γ →* Equiv.Perm S) : Setoid S where
  r x y := ∃ g, ρ g x = y
  iseqv :=
    ⟨fun x => ⟨1, by simp⟩,
      by
        rintro x y ⟨g,rfl⟩
        refine ⟨g⁻¹,?_⟩
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl,
      by
        rintro x y z ⟨g,rfl⟩ ⟨h,rfl⟩
        exact ⟨h*g, by simp [Equiv.Perm.mul_apply]⟩⟩

abbrev Orbit (ρ : Γ →* Equiv.Perm S) := Quotient (rel ρ)

noncomputable def evaluate (ρ : Γ →* Equiv.Perm S) (p : Orbit ρ × Γ) : S :=
  ρ p.2 (Quotient.out p.1)

theorem orbitOf (ρ : Γ →* Equiv.Perm S) (o : Orbit ρ) (g : Γ) :
    Quotient.mk (rel ρ) (ρ g (Quotient.out o)) = o := by
  have a : Quotient.mk (rel ρ) (Quotient.out o) =
      Quotient.mk (rel ρ) (ρ g (Quotient.out o)) := Quotient.sound ⟨g,rfl⟩
  exact a.symm.trans (Quotient.out_eq o)

theorem bijective_eval (ρ : Γ →* Equiv.Perm S) (free : Free ρ) :
    Function.Bijective (evaluate ρ) := by
  constructor
  · rintro ⟨o,g⟩ ⟨p,h⟩ eq
    change ρ g (Quotient.out o) = ρ h (Quotient.out p) at eq
    have op : o = p := by
      calc
        o = Quotient.mk (rel ρ) (ρ g (Quotient.out o)) := (orbitOf ρ o g).symm
        _ = Quotient.mk (rel ρ) (ρ h (Quotient.out p)) := congrArg _ eq
        _ = p := orbitOf ρ p h
    subst p
    have act : ρ (h⁻¹ * g) (Quotient.out o) = Quotient.out o := by
      rw [map_mul, Equiv.Perm.mul_apply, eq, ← Equiv.Perm.mul_apply, ← map_mul,
        inv_mul_cancel, map_one]
      rfl
    have folds := free _ _ act
    have gh : g = h := by
      calc
        g = h * (h⁻¹ * g) := by simp [← mul_assoc]
        _ = h := by rw [folds,mul_one]
    exact Prod.ext rfl gh
  · intro x
    let o : Orbit ρ := Quotient.mk (rel ρ) x
    have eq : Quotient.mk (rel ρ) (Quotient.out o) = Quotient.mk (rel ρ) x :=
      Quotient.out_eq o
    obtain ⟨g,hg⟩ := Quotient.exact eq
    exact ⟨(o,g), hg⟩

noncomputable def frame (ρ : Γ →* Equiv.Perm S) (free : Free ρ) : (Orbit ρ × Γ) ≃ S :=
  Equiv.ofBijective (evaluate ρ) (bijective_eval ρ free)

theorem acts_frame (ρ : Γ →* Equiv.Perm S) (free : Free ρ) (g a : Γ) (o : Orbit ρ) :
    ρ g (frame ρ free (o,a)) = frame ρ free (o,g*a) := by
  change ρ g (ρ a (Quotient.out o)) = ρ (g*a) (Quotient.out o)
  rw [map_mul, Equiv.Perm.mul_apply]

theorem equivalent (ρ σ : Γ →* Equiv.Perm S) (r : Free ρ) (s : Free σ)
    [Fintype Γ] [Fintype S] :
    ∃ f : Equiv.Perm S, ∀ g x, σ g (f x) = f (ρ g x) := by
  classical
  let : Fintype (Orbit ρ) :=
    Fintype.ofSurjective (Quotient.mk (rel ρ)) Quotient.mk_surjective
  let : Fintype (Orbit σ) :=
    Fintype.ofSurjective (Quotient.mk (rel σ)) Quotient.mk_surjective
  have size :
      Fintype.card (Orbit ρ) * Fintype.card Γ = Fintype.card (Orbit σ) * Fintype.card Γ := by
    rw [← Fintype.card_prod, ← Fintype.card_prod, Fintype.card_congr (frame ρ r),
      Fintype.card_congr (frame σ s)]
  have eq : Fintype.card (Orbit ρ) = Fintype.card (Orbit σ) :=
    Nat.eq_of_mul_eq_mul_right Fintype.card_pos size
  let e : Orbit ρ ≃ Orbit σ := Fintype.equivOfCardEq eq
  let f : Equiv.Perm S :=
    (frame ρ r).symm.trans ((e.prodCongr (Equiv.refl Γ)).trans (frame σ s))
  have evaluate' (o : Orbit ρ) (g : Γ) : f (frame ρ r (o,g)) = frame σ s (e o,g) := by
    simp [f]
  refine ⟨f, fun g x => ?_⟩
  obtain ⟨⟨o,a⟩,rfl⟩ := (frame ρ r).surjective x
  rw [evaluate',acts_frame,acts_frame,evaluate']

def fiberAction (color : S → I) (ρ : Γ →* Equiv.Perm S) (pres : Preserves color ρ) (i : I) :
    Γ →* Equiv.Perm {x : S // color x = i} where
  toFun g :=
    { toFun := fun x => ⟨ρ g x, (pres g x).trans x.property⟩
      invFun := fun x => ⟨ρ g⁻¹ x, (pres g⁻¹ x).trans x.property⟩
      left_inv x := Subtype.ext (by
        change ρ g⁻¹ (ρ g x.val) = x.val
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl)
      right_inv x := Subtype.ext (by
        change ρ g (ρ g⁻¹ x.val) = x.val
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl) }
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul,Equiv.Perm.mul_apply]

theorem fiberFree (color : S → I) (ρ : Γ →* Equiv.Perm S) (pres : Preserves color ρ)
    (free : Free ρ) (i : I) : Free (fiberAction color ρ pres i) := by
  intro g x e
  exact free g x (congrArg (fun a : {y : S // color y = i} => a.val) e)

theorem typedEquivalent (color : S → I) (ρ σ : Γ →* Equiv.Perm S)
    (pr : Preserves color ρ) (ps : Preserves color σ) (fr : Free ρ) (fs : Free σ)
    [Fintype Γ] [Fintype S] :
    ∃ f : Equiv.Perm S, (∀ x, color (f x) = color x) ∧ ∀ g x, σ g (f x) = f (ρ g x) := by
  classical
  have localEquiv (i : I) : ∃ f : Equiv.Perm {x : S // color x = i}, ∀ g x,
      fiberAction color σ ps i g (f x) = f (fiberAction color ρ pr i g x) :=
    equivalent _ _ (fiberFree _ _ _ fr _) (fiberFree _ _ _ fs _)
  choose φ hφ using localEquiv
  let cover := Equiv.sigmaFiberEquiv color
  let f : Equiv.Perm S := cover.symm.trans ((Equiv.sigmaCongrRight φ).trans cover)
  have onFiber (i : I) (x : S) (hi : color x = i) : f x = (φ i ⟨x,hi⟩).val := by
    subst i
    rfl
  refine ⟨f,fun x => ?_,fun g x => ?_⟩
  · rw [onFiber (color x) x rfl]
    exact (φ (color x) ⟨x,rfl⟩).property
  · rw [onFiber (color x) x rfl, onFiber (color x) (ρ g x) (pr g x)]
    exact congrArg (fun a : {y : S // color y = color x} => a.val) (hφ (color x) g ⟨x,rfl⟩)

end PEqualNP.Outside.L_lib_2475.FreeAction

namespace PEqualNP.Outside.L_lib_2475.Bounded

private theorem twice_card_le {G : Type*} [Group G] [Finite G] {K L : Subgroup G}
    (h : K < L) : 2 * Nat.card K ≤ Nat.card L := by
  obtain ⟨u, hu⟩ := Subgroup.card_dvd_of_le h.le
  have hs := Subgroup.card_lt_of_lt h
  have htwo : 2 ≤ u := by
    by_contra! hsmall
    have hcases : u = 0 ∨ u = 1 := by omega
    rcases hcases with rfl | rfl <;> simp_all
  rw [hu, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ htwo

private theorem generators_over {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    ∃ (r : ℕ) (a : Fin r → G), Subgroup.closure (Set.range a ∪ (K : Set G)) = ⊤ ∧
      2 ^ r * Nat.card K ≤ Nat.card G := by
  classical
  by_cases htop : K = ⊤
  · subst K
    refine ⟨0, Fin.elim0, by simp, ?_⟩
    simp
  · obtain ⟨g, _, hg⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr htop)
    let L := Subgroup.closure (insert g (K : Set G))
    have hKL : K ≤ L := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    have hgL : g ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
    have hlt : K < L := lt_of_le_of_ne hKL fun heq => hg (heq ▸ hgL)
    obtain ⟨r,a,ha,hr⟩ := generators_over L
    let T := Subgroup.closure (Set.range (Fin.cons g a) ∪ (K : Set G))
    have hTK : K ≤ T := fun x hx => Subgroup.subset_closure (Or.inr hx)
    have hTg : g ∈ T := Subgroup.subset_closure (Or.inl ⟨0, Fin.cons_zero _ _⟩)
    have hTL : L ≤ T := by
      rw [Subgroup.closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact hTg
      · exact hTK hx
    refine ⟨r + 1, Fin.cons g a, ?_, ?_⟩
    · change T = ⊤
      apply top_unique
      rw [← ha]
      rw [Subgroup.closure_le]
      rintro x (⟨j,rfl⟩ | hx)
      · exact Subgroup.subset_closure (Or.inl ⟨j.succ, Fin.cons_succ _ _ _⟩)
      · exact hTL hx
    · calc
        2 ^ (r + 1) * Nat.card K = 2 ^ r * (2 * Nat.card K) := by rw [pow_succ, Nat.mul_assoc]
        _ ≤ 2 ^ r * Nat.card L := Nat.mul_le_mul_left _ (twice_card_le hlt)
        _ ≤ Nat.card G := hr
termination_by Nat.card G - Nat.card K
decreasing_by
  change Nat.card G - Nat.card L < Nat.card G - Nat.card K
  have hltCard := Subgroup.card_lt_of_lt hlt
  have hleCard := Subgroup.card_le_card_group L
  omega

theorem short_generators (G : Type*) [Group G] [Finite G] :
    ∃ (r : ℕ) (a : Fin r → G), Subgroup.closure (Set.range a) = ⊤ ∧
      2 ^ r ≤ Nat.card G := by
  obtain ⟨r,a,ha,hr⟩ := generators_over (⊥ : Subgroup G)
  refine ⟨r,a,?_,?_⟩
  · apply top_unique
    rw [← ha]
    rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact Subgroup.subset_closure hx
    · have hx' : x = 1 := Subgroup.mem_bot.mp hx
      rw [hx']
      exact Subgroup.one_mem _
  · simpa using hr

end PEqualNP.Outside.L_lib_2475.Bounded

namespace PEqualNP.Outside.L_lib_2475.Bounded

variable {J X Y : Type*}

def Step (w : J → Equiv.Perm X) (x y : X) : Prop :=
  ∃ j, w j x = y ∨ w j y = x

def Reach (w : J → Equiv.Perm X) (x y : X) : Prop :=
  Relation.ReflTransGen (Step w) x y

def Trans (w : J → Equiv.Perm X) : Prop :=
  ∀ x y, Reach w x y

def Commutes (w : J → Equiv.Perm X) (f : Equiv.Perm X) : Prop :=
  ∀ j x, f (w j x) = w j (f x)

theorem reach_symm {w : J → Equiv.Perm X} {x y : X} (h : Reach w x y) :
    Reach w y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    obtain ⟨j,hj⟩ := hstep
    exact ih.head ⟨j,hj.symm⟩

theorem trans_of_root {w : J → Equiv.Perm X} (x : X) (h : ∀ y, Reach w x y) : Trans w :=
  fun u v => (reach_symm (h u)).trans (h v)

theorem commutes_ext {w : J → Equiv.Perm X} (hw : Trans w) {f g : Equiv.Perm X}
    (hf : Commutes w f) (hg : Commutes w g) (x : X) (hx : f x = g x) : f = g := by
  apply Equiv.ext
  intro y
  have path := hw x y
  induction path with
  | refl => exact hx
  | tail _ hstep ih =>
    obtain ⟨j,hj | hj⟩ := hstep
    · rw [← hj, hf, hg, ih]
    · apply (w j).injective
      rw [← hf, ← hg, hj, ih]

theorem reach_closure {w : J → Equiv.Perm X}
    {g : Equiv.Perm X} (hg : g ∈ Subgroup.closure (Set.range w)) (x : X) :
    Reach w x (g x) := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g h =>
    obtain ⟨j,rfl⟩ := h
    exact .single ⟨j,Or.inl rfl⟩
  | one => exact .refl
  | mul g h _ _ ihg ihh => exact (ihh x).trans (ihg (h x))
  | inv g _ ih =>
    have he := reach_symm (ih (g.symm x))
    simpa using he

theorem commutes_closure {w : J → Equiv.Perm X} {f g : Equiv.Perm X}
    (hf : Commutes w f) (hg : g ∈ Subgroup.closure (Set.range w)) :
    ∀ x, f (g x) = g (f x) := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨j,rfl⟩ := h
    exact hf j
  | one => intro x; rfl
  | mul p q _ _ ihp ihq =>
    intro x
    simp only [Equiv.Perm.mul_apply, ihp, ihq]
  | inv p _ ih =>
    intro x
    apply p.injective
    change p (f (p.symm x)) = p (p.symm (f x))
    rw [← ih]
    simp only [Equiv.apply_symm_apply]

def moveMap (e : X ≃ Y) (p : Equiv.Perm X) : Equiv.Perm Y :=
  e.symm.trans (p.trans e)

@[simp] theorem moveMap_at (e : X ≃ Y) (p : Equiv.Perm X) (x : X) :
    moveMap e p (e x) = e (p x) := by
  simp [moveMap]

@[simp] theorem moveMap_cancel (e : X ≃ Y) (p : Equiv.Perm Y) :
    moveMap e (moveMap e.symm p) = p := by
  ext y
  simp [moveMap]

theorem trans_map (e : X ≃ Y) {w : J → Equiv.Perm X} (hw : Trans w) :
    Trans (fun j => moveMap e (w j)) := by
  intro u v
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  refine (hw a b).lift e ?_
  intro x y h
  obtain ⟨j,hj | hj⟩ := h
  · exact ⟨j, Or.inl (by rw [moveMap_at, hj])⟩
  · exact ⟨j, Or.inr (by rw [moveMap_at, hj])⟩

theorem commutes_map_iff (e : X ≃ Y) (w : J → Equiv.Perm X) (f : Equiv.Perm X) :
    Commutes (fun j => moveMap e (w j)) (moveMap e f) ↔ Commutes w f := by
  constructor
  · intro h j x
    apply e.injective
    simpa only [moveMap_at] using h j (e x)
  · intro h j y
    obtain ⟨x,rfl⟩ := e.surjective y
    simpa only [moveMap_at] using congrArg e (h j x)

def pad {r k : ℕ} (w : Fin r → Equiv.Perm X) (j : Fin k) : Equiv.Perm X :=
  if h : j.val < r then w ⟨j.val,h⟩ else 1

theorem trans_pad {r k : ℕ} {w : Fin r → Equiv.Perm X} (h : r ≤ k)
    (hw : Trans w) : Trans (pad (k := k) w) := by
  intro x y
  refine Relation.ReflTransGen.mono ?_ x y (hw x y)
  intro a b hab
  obtain ⟨j,hj⟩ := hab
  refine ⟨⟨j.val,lt_of_lt_of_le j.isLt h⟩,?_⟩
  simpa only [pad, dite_eq_left j.isLt] using hj

theorem commutes_pad_iff {r k : ℕ} {w : Fin r → Equiv.Perm X} (h : r ≤ k)
    (f : Equiv.Perm X) : Commutes (pad (k := k) w) f ↔ Commutes w f := by
  constructor
  · intro hf j x
    simpa only [pad, dite_eq_left j.isLt] using hf ⟨j.val,lt_of_lt_of_le j.isLt h⟩ x
  · intro hf j x
    by_cases hj : j.val < r
    · simpa only [pad, dite_eq_left hj] using hf ⟨j.val,hj⟩ x
    · simp [pad, hj]

theorem rotate_next {k : ℕ} {i : Fin k} (hi : i.val + 1 < k) :
    finRotate k i = ⟨i.val + 1,hi⟩ := by
  let _ := i.neZero
  apply Fin.ext
  rw [finRotate_apply]
  change (i + 1).val = i.val + 1
  exact Fin.val_add_one_of_lt' hi

theorem reach_rotate {k : ℕ} (hk : 0 < k) {w : J → Equiv.Perm (Fin k)}
    (j : J) (hj : w j = finRotate k) (i : Fin k) :
    Reach w ⟨0,hk⟩ i := by
  obtain ⟨a,ha⟩ := i
  induction a with
  | zero => exact .refl
  | succ a ih =>
    have hlt : a < k := by omega
    exact (ih hlt).tail ⟨j,Or.inl (hj ▸ rotate_next (i := ⟨a,hlt⟩) ha)⟩

end PEqualNP.Outside.L_lib_2475.Bounded

namespace PEqualNP.Outside.L_lib_2475.Bounded

variable {G : Type*} [Group G] {k : ℕ}

def leftPerm (a : G) : Equiv.Perm (Fin k × G) :=
  (Equiv.refl (Fin k)).prodCongr (Equiv.mulLeft a)

@[simp] theorem leftPerm_apply (a : G) (x : Fin k × G) :
    leftPerm a x = (x.1,a*x.2) := rfl

def orbitMove (k : ℕ) : Equiv.Perm (Fin k × G) :=
  (finRotate k).prodCongr (Equiv.refl G)

omit [Group G] in
@[simp] theorem orbitMove_apply (x : Fin k × G) :
    orbitMove k x = (finRotate k x.1,x.2) := rfl

private def rightPerm (root : Fin k) (a : G) : Equiv.Perm (Fin k × G) where
  toFun x := if x.1 = root then (x.1,x.2*a⁻¹) else x
  invFun x := if x.1 = root then (x.1,x.2*a) else x
  left_inv := by
    rintro ⟨i,b⟩
    by_cases hi : i = root <;> simp [hi, mul_assoc]
  right_inv := by
    rintro ⟨i,b⟩
    by_cases hi : i = root <;> simp [hi, mul_assoc]

private theorem rightPerm_apply (root : Fin k) (a : G) (x : Fin k × G) :
    rightPerm root a x = if x.1 = root then (x.1,x.2*a⁻¹) else x := rfl

def rightHom (root : Fin k) : G →* Equiv.Perm (Fin k × G) where
  toFun := rightPerm root
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,b⟩
    change rightPerm root 1 (i,b) = (i,b)
    by_cases hi : i = root <;> simp [rightPerm_apply, hi]
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨i,c⟩
    change rightPerm root (a*b) (i,c) = rightPerm root a (rightPerm root b (i,c))
    by_cases hi : i = root <;> simp [rightPerm_apply, hi, mul_assoc]

theorem rightHom_apply (root : Fin k) (a : G) (x : Fin k × G) :
    rightHom root a x = if x.1 = root then (x.1,x.2*a⁻¹) else x := rfl

theorem left_right (root : Fin k) (a b : G) (x : Fin k × G) :
    leftPerm a (rightHom root b x) = rightHom root b (leftPerm a x) := by
  rcases x with ⟨i,c⟩
  by_cases hi : i = root <;> simp [rightHom_apply, hi, mul_assoc]

theorem left_orbit (a : G) (x : Fin k × G) :
    leftPerm a (orbitMove k x) = orbitMove k (leftPerm a x) := rfl

omit [Group G] in
private theorem reach_orbits {J : Type*} {w : J → Equiv.Perm (Fin k × G)} (hk : 0 < k)
    (j : J) (hj : w j = orbitMove k) (a : G) (i : Fin k) :
    Reach w (⟨0,hk⟩,a) (i,a) := by
  let rot := fun _ : Unit => finRotate k
  have path := reach_rotate hk (w := rot) () rfl i
  refine path.lift (fun t => (t,a)) ?_
  intro x y he
  obtain ⟨_, h | h⟩ := he
  · exact ⟨j, Or.inl (by simpa [hj, rot] using congrArg (fun t => (t,a)) h)⟩
  · exact ⟨j, Or.inr (by simpa [hj, rot] using congrArg (fun t => (t,a)) h)⟩

private theorem right_in_closure {J : Type*} {w : J → Equiv.Perm (Fin k × G)}
    {r : ℕ} {a : Fin r → G} (gen : Subgroup.closure (Set.range a) = ⊤) (root : Fin k)
    (loc : ∀ i, ∃ j, w j = rightHom root (a i)) (g : G) :
    rightHom root g ∈ Subgroup.closure (Set.range w) := by
  have h : (⊤ : Subgroup G) ≤ (Subgroup.closure (Set.range w)).comap (rightHom root) := by
    rw [← gen, Subgroup.closure_le]
    rintro b ⟨i,rfl⟩
    exact Subgroup.subset_closure (loc i)
  exact h (Subgroup.mem_top g)

private theorem model_of_moves {J : Type*} {r : ℕ} {w : J → Equiv.Perm (Fin k × G)}
    (hk : 0 < k) (nontrivial : ∃ g : G, g ≠ 1)
    (a : Fin r → G) (gen : Subgroup.closure (Set.range a) = ⊤)
    (loc : ∀ i, ∃ j, w j = rightHom ⟨0,hk⟩ (a i))
    (allLeft : ∀ g : G, Commutes w (leftPerm g))
    (rot : ∀ g : G, ∀ i : Fin k, Reach w (⟨0,hk⟩,g) (i,g)) :
    Trans w ∧ ∀ f : Equiv.Perm (Fin k × G), Commutes w f ↔ ∃ g : G, f = leftPerm g := by
  let root : Fin k := ⟨0,hk⟩
  have reached (g : G) : Reach w (root,1) (root,g) := by
    have hh := reach_closure (right_in_closure gen root loc g⁻¹) (root,1)
    have hg : rightHom root g⁻¹ (root,1) = (root,g) := by rw [rightHom_apply]; simp
    rwa [hg] at hh
  have ht : Trans w := trans_of_root (root,1) (fun ⟨i,g⟩ => (reached g).trans (rot g i))
  refine ⟨ht, fun f => ⟨?_,?_⟩⟩
  · intro hf
    obtain ⟨g,hg⟩ := nontrivial
    have moved : rightHom root g (root,1) ≠ (root,1) := by
      intro he
      have hinv : g⁻¹ = (1 : G) := by simpa [rightHom_apply] using congrArg Prod.snd he
      exact hg (inv_eq_one.mp hinv)
    have image (froot : (f (root,1)).1 ≠ root) : f (rightHom root g (root,1)) = f (root,1) := by
      simpa [rightHom_apply, froot] using
        commutes_closure hf (right_in_closure gen root loc g) (root,1)
    have fixedOrbit : (f (root,1)).1 = root := by
      by_contra he
      exact moved (f.injective (image he))
    let coeff := (f (root,1)).2
    refine ⟨coeff, commutes_ext ht hf (allLeft coeff) (root,1) ?_⟩
    exact Prod.ext fixedOrbit (by simp [coeff])
  · rintro ⟨g,rfl⟩
    exact allLeft g

theorem product_model {r : ℕ} (hk : 0 < k) (nontrivial : ∃ g : G, g ≠ 1)
    (a : Fin r → G) (gen : Subgroup.closure (Set.range a) = ⊤) :
    ∃ (m : ℕ) (w : Fin m → Equiv.Perm (Fin k × G)),
      m ≤ r + (if 2 ≤ k then 1 else 0) ∧ Trans w ∧
        ∀ f : Equiv.Perm (Fin k × G), Commutes w f ↔ ∃ g : G, f = leftPerm g := by
  let root : Fin k := ⟨0,hk⟩
  let w0 := fun i => rightHom root (a i)
  by_cases many : 2 ≤ k
  · let w : Fin (r + 1) → Equiv.Perm (Fin k × G) := Fin.cons (orbitMove k) w0
    refine ⟨r+1,w,by simp [many],?_⟩
    apply model_of_moves hk nontrivial a gen
    · intro i
      exact ⟨i.succ, by simp [w,w0,root]⟩
    · intro g j x
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [w]
      · simpa [w,w0] using left_right root g (a i) x
    · intro g i
      exact reach_orbits hk 0 (by simp [w]) g i
  · refine ⟨r,w0,by simp [many],?_⟩
    apply model_of_moves hk nontrivial a gen
    · intro i
      exact ⟨i,rfl⟩
    · intro g i x
      exact left_right root g (a i) x
    · intro g i
      have hi : ⟨0,hk⟩ = i := Fin.ext (by have := i.isLt; omega)
      rw [hi]
      exact .refl

end PEqualNP.Outside.L_lib_2475.Bounded

namespace PEqualNP.Outside.L_lib_2475.Bounded

theorem trivial_model {N : ℕ} (hN : 3 ≤ N) :
    ∃ w : Fin 2 → Equiv.Perm (Fin N), Trans w ∧
      ∀ f : Equiv.Perm (Fin N), Commutes w f ↔ f = 1 := by
  let p0 : Fin N := ⟨0,by omega⟩
  let p1 : Fin N := ⟨1,by omega⟩
  let p2 : Fin N := ⟨2,by omega⟩
  let w : Fin 2 → Equiv.Perm (Fin N) := fun j =>
    if j.val = 0 then finRotate N else Equiv.swap p0 p1
  have hw0 : w 0 = finRotate N := rfl
  have hw1 : w 1 = Equiv.swap p0 p1 := rfl
  have step01 : finRotate N p0 = p1 := rotate_next (i := p0) (by dsimp [p0]; omega)
  have step12 : finRotate N p1 = p2 := rotate_next (i := p1) (by dsimp [p1]; omega)
  have pne01 : p0 ≠ p1 := by
    intro h
    have eq := congrArg Fin.val h
    simp [p0,p1] at eq
  have pne02 : p0 ≠ p2 := by
    intro h
    have eq := congrArg Fin.val h
    simp [p0,p2] at eq
  have ht : Trans w := trans_of_root p0 (fun x => reach_rotate (by omega) 0 hw0 x)
  refine ⟨w,ht,fun f => ⟨?_,?_⟩⟩
  · intro hf
    have hrot (x : Fin N) : f (finRotate N x) = finRotate N (f x) := by
      simpa only [hw0] using hf 0 x
    have hswap (x : Fin N) : f (Equiv.swap p0 p1 x) = Equiv.swap p0 p1 (f x) := by
      simpa only [hw1] using hf 1 x
    have rootImage : f p0 = p0 ∨ f p0 = p1 := by
      by_contra! hs
      have h := hswap p0
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hs.1 hs.2] at h
      exact pne01 (f.injective h).symm
    have fixed : f p0 = p0 := by
      rcases rootImage with h | h
      · exact h
      · have hs := hswap p0
        rw [Equiv.swap_apply_left,h,Equiv.swap_apply_right] at hs
        have hr := hrot p0
        rw [step01,h,step12] at hr
        exact (pne02 (hs.symm.trans hr)).elim
    exact commutes_ext ht hf (fun _ _ => rfl) p0 fixed
  · rintro rfl j x
    rfl

end PEqualNP.Outside.L_lib_2475.Bounded

namespace PEqualNP.Outside.L_lib_2475.Bounded

open PEqualNP.Outside.L_lib_2475

private theorem moveMap_injective {X Y : Type*} (e : X ≃ Y) :
    Function.Injective (moveMap e) := by
  intro p q h
  have hp := moveMap_cancel e.symm p
  have hq := moveMap_cancel e.symm q
  change moveMap e.symm (moveMap e p) = p at hp
  change moveMap e.symm (moveMap e q) = q at hq
  rw [← hp, ← hq, h]

private theorem moveMap_one {X Y : Type*} (e : X ≃ Y) : moveMap e 1 = 1 := by
  apply Equiv.ext
  intro x
  simp [moveMap]

private theorem pad_map_context {X S : Type*} (H : Subgroup (Equiv.Perm S))
    (e : X ≃ S) {m cap : ℕ} (w : Fin m → Equiv.Perm X) (bound : m ≤ cap)
    (hw : Trans w) (central : ∀ f, Commutes w f ↔ moveMap e f ∈ H) :
    ∃ z : Fin cap → Equiv.Perm S, Trans z ∧ ∀ f, Commutes z f ↔ f ∈ H := by
  refine ⟨pad (fun j => moveMap e (w j)), trans_pad bound (trans_map e hw), ?_⟩
  intro f
  rw [commutes_pad_iff bound]
  have h := (commutes_map_iff e w (moveMap e.symm f)).trans (central (moveMap e.symm f))
  simpa only [moveMap_cancel] using h

theorem bounded_context {S : Type*} [Fintype S] (hS : 3 ≤ Fintype.card S)
    (H : Subgroup (Equiv.Perm S)) (free : ∀ g : H, ∀ x, g.val x = x → g = 1) :
    ∃ z : Fin (max 2 (Nat.log2 (Fintype.card S))) → Equiv.Perm S,
      Trans z ∧ ∀ f, Commutes z f ↔ f ∈ H := by
  classical
  let cap := max 2 (Nat.log2 (Fintype.card S))
  by_cases nontrivial : ∃ g : H, g ≠ 1
  · let _ : Fintype H := Fintype.ofFinite _
    let ρ : H →* Equiv.Perm S := H.subtype
    have hfree : FreeAction.Free ρ := free
    let O := FreeAction.Orbit ρ
    let _ : Fintype O := Fintype.ofSurjective (Quotient.mk (FreeAction.rel ρ)) Quotient.mk_surjective
    let k := Fintype.card O
    let orbitFin : O ≃ Fin k := Fintype.equivFin O
    let frame : (Fin k × H) ≃ S :=
      (orbitFin.symm.prodCongr (Equiv.refl H)).trans (FreeAction.frame ρ hfree)
    have act (g a : H) (i : Fin k) : g.val (frame (i,a)) = frame (i,g*a) :=
      FreeAction.acts_frame ρ hfree g a (orbitFin.symm i)
    have count : k * Nat.card H = Fintype.card S := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_fin k, ← Fintype.card_prod]
      exact Fintype.card_congr frame
    have hk : 0 < k := by
      by_contra! hn
      have hz : k = 0 := by omega
      simp [hz] at count
      omega
    obtain ⟨r,a,gen,rpow⟩ := short_generators H
    obtain ⟨m,w,mlen,ht,hcent⟩ := product_model hk nontrivial a gen
    have mPower : 2 ^ m ≤ Fintype.card S := by
      rw [← count]
      by_cases many : 2 ≤ k
      · have hm : m ≤ r + 1 := by simpa [many] using mlen
        calc
          2 ^ m ≤ 2 ^ (r+1) := Nat.pow_le_pow_right (by decide) hm
          _ = 2 * 2 ^ r := by rw [pow_succ']
          _ ≤ k * Nat.card H := Nat.mul_le_mul many rpow
      · have hm : m ≤ r := by simpa [many] using mlen
        calc
          2 ^ m ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hm
          _ ≤ Nat.card H := rpow
          _ ≤ k * Nat.card H := by
            simpa using Nat.mul_le_mul_right (Nat.card H) hk
    have mcap : m ≤ cap := ((Nat.le_log2 (by omega)).mpr mPower).trans (le_max_right _ _)
    have leftMap (g : H) : moveMap frame (leftPerm g) = g.val := by
      apply Equiv.ext
      intro x
      obtain ⟨⟨i,a⟩,rfl⟩ := frame.surjective x
      rw [moveMap_at,leftPerm_apply]
      exact (act g a i).symm
    apply pad_map_context H frame w mcap ht
    intro f
    rw [hcent]
    constructor
    · rintro ⟨g,rfl⟩
      rw [leftMap]
      exact g.property
    · intro hg
      let g : H := ⟨moveMap frame f,hg⟩
      refine ⟨g, moveMap_injective frame ?_⟩
      rw [leftMap]
  · have subOne (g : H) : g = 1 := by
      by_contra hn
      exact nontrivial ⟨g,hn⟩
    have memOne (f : Equiv.Perm S) : f ∈ H ↔ f = 1 := by
      constructor
      · intro hf
        exact congrArg Subtype.val (subOne ⟨f,hf⟩)
      · rintro rfl
        exact H.one_mem
    let frame := (Fintype.equivFin S).symm
    obtain ⟨w,ht,hcent⟩ := trivial_model hS
    have mcap : 2 ≤ cap := le_max_left _ _
    apply pad_map_context H frame w mcap ht
    intro f
    rw [hcent,memOne]
    exact ⟨fun h => by rw [h,moveMap_one],
      fun h => moveMap_injective frame (h.trans (moveMap_one frame).symm)⟩

end PEqualNP.Outside.L_lib_2475.Bounded



namespace PEqualNP.Outside.L_lib_2475

variable {S I : Type*}
variable {h k : ℕ}

def connected (w : Fin h → Equiv.Perm S) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y

def typed (color : S → I) (f : Equiv.Perm S) : Prop := ∀ x, color (f x) = color x

def group (color : S → I) (w : Fin h → Equiv.Perm S) : Subgroup (Equiv.Perm S) where
  carrier := {g | typed color g ∧ ∀ j, Commute g (w j)}
  one_mem' := ⟨fun _ => rfl,fun _ => Commute.one_left _⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun x => ?_,fun j => (ha.2 j).mul_left (hb.2 j)⟩
    change color (a (b x)) = color x
    rw [ha.1 (b x),hb.1 x]
  inv_mem' := by
    intro a ha
    refine ⟨fun x => ?_,fun j => Commute.inv_left_iff.2 (ha.2 j)⟩
    have e := ha.1 (a⁻¹ x)
    simpa using e.symm

theorem memGroup {color : S → I} {w : Fin h → Equiv.Perm S} {g : Equiv.Perm S} :
    g ∈ group color w ↔ typed color g ∧ ∀ j x, g (w j x) = w j (g x) := by
  constructor
  · intro a
    refine ⟨a.1,fun j x => ?_⟩
    exact congrArg (fun f : Equiv.Perm S => f x) (a.2 j).eq
  · rintro ⟨pres,com⟩
    refine ⟨pres,fun j => ?_⟩
    change g*w j = w j*g
    exact Equiv.ext (com j)

theorem freeGroup {color : S → I} {w : Fin h → Equiv.Perm S} (tw : connected w) :
    FreeAction.Free (group color w).subtype := by
  intro g x fix
  have comm := (memGroup.mp g.property).2
  have each (y : S) : g.val y = y := by
    have path := tw x y
    induction path with
    | refl => exact fix
    | tail _ step ih =>
      obtain ⟨j,move | move⟩ := step
      · rw [← move,comm,ih]
      · apply (w j).injective
        rw [← comm,move,ih]
  exact Subtype.ext (Equiv.ext each)

def accepts (color : S → I) (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) : Prop :=
  ∃ f : Equiv.Perm S, typed color f ∧
    ∀ b : group color z, ∃ a : group color w, ∀ x, b.val (f x) = f (a.val x)

def conjugate (f : Equiv.Perm S) : Equiv.Perm S →* Equiv.Perm S where
  toFun b := f⁻¹*b*f
  map_one' := by simp
  map_mul' _ _ := by group

theorem conjAction {f a b : Equiv.Perm S} :
    conjugate f b = a ↔ ∀ x, b (f x) = f (a x) := by
  constructor
  · intro e x
    apply f.symm.injective
    have ef := congrArg (fun p : Equiv.Perm S => p x) e
    change f.symm (b (f x)) = a x at ef
    simpa only [Equiv.symm_apply_apply] using ef
  · intro h
    apply Equiv.ext
    intro x
    change f.symm (b (f x)) = a x
    rw [h,Equiv.symm_apply_apply]

theorem conjInjective (f : Equiv.Perm S) : Function.Injective (conjugate f) := by
  intro b c e
  change f⁻¹*b*f = f⁻¹*c*f at e
  exact mul_left_cancel (mul_right_cancel e)

theorem acceptImpliesEmbedding {color : S → I} {w : Fin h → Equiv.Perm S}
    {z : Fin k → Equiv.Perm S} (acc : accepts color w z) :
    ∃ m : group color z →* group color w, Function.Injective m := by
  obtain ⟨f,_,acts⟩ := acc
  have close (b : group color z) : conjugate f b.val ∈ group color w := by
    obtain ⟨a,ha⟩ := acts b
    rw [conjAction.mpr ha]
    exact a.property
  let m : group color z →* group color w :=
    { toFun := fun b => ⟨conjugate f b.val,close b⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _) }
  refine ⟨m,fun b c e => Subtype.ext (conjInjective f ?_)⟩
  exact congrArg (fun a : group color w => a.val) e

theorem embeddingAccepts {color : S → I} {w : Fin h → Equiv.Perm S}
    {z : Fin k → Equiv.Perm S} [Fintype S]
    (tw : connected w) (tz : connected z)
    (m : group color z →* group color w) (inj : Function.Injective m) :
    accepts color w z := by
  classical
  let ρ : group color z →* Equiv.Perm S := (group color w).subtype.comp m
  let σ : group color z →* Equiv.Perm S := (group color z).subtype
  have rhoPres : FreeAction.Preserves color ρ := fun b => ((memGroup.mp (m b).property).1)
  have sigPres : FreeAction.Preserves color σ := fun b => ((memGroup.mp b.property).1)
  have rhoFree : FreeAction.Free ρ := by
    intro b x holds
    apply inj
    rw [map_one]
    exact freeGroup tw (m b) x holds
  obtain ⟨f,hf,act⟩ := FreeAction.typedEquivalent color ρ σ rhoPres sigPres rhoFree (freeGroup tz)
  exact ⟨f,hf,fun b => ⟨m b,act b⟩⟩

theorem accepts_iff {color : S → I} {w : Fin h → Equiv.Perm S}
    {z : Fin k → Equiv.Perm S} [Fintype S] (tw : connected w) (tz : connected z) :
    accepts color w z ↔ ∃ m : group color z →* group color w, Function.Injective m :=
  ⟨acceptImpliesEmbedding,fun ⟨m,hi⟩ => embeddingAccepts tw tz m hi⟩

end PEqualNP.Outside.L_lib_2475


namespace PEqualNP.Outside.L_lib_2475

variable {S I : Type*} [Fintype S]
variable {h k : ℕ}

theorem mulEquivOfEmbeddings {A B : Type*} [Group A] [Group B] [Fintype A] [Fintype B]
    (first : A →* B) (hi : Function.Injective first) (second : B →* A)
    (hj : Function.Injective second) : Nonempty (A ≃* B) := by
  have eq : Fintype.card A = Fintype.card B :=
    le_antisymm (Fintype.card_le_of_injective first hi) (Fintype.card_le_of_injective second hj)
  have bij := (Fintype.bijective_iff_injective_and_card first).2 ⟨hi,eq⟩
  exact ⟨{toEquiv := Equiv.ofBijective first bij, map_mul' := map_mul first}⟩

theorem compare (color : S → I) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S)
    (tw : connected w) (tv : connected v) (cap : ℕ)
    (shortW : ∃ z : Fin cap → Equiv.Perm S, connected z ∧ group color z = group color w)
    (shortV : ∃ z : Fin cap → Equiv.Perm S, connected z ∧ group color z = group color v) :
    ((∀ r (z : Fin r → Equiv.Perm S), connected z →
          (accepts color w z ↔ accepts color v z)) ↔
      ∀ z : Fin cap → Equiv.Perm S, connected z → (accepts color w z ↔ accepts color v z)) ∧
    ((∀ z : Fin cap → Equiv.Perm S, connected z → (accepts color w z ↔ accepts color v z)) ↔
      Nonempty (group color w ≃* group color v)) := by
  classical
  have forward (bounded : ∀ z : Fin cap → Equiv.Perm S, connected z →
      (accepts color w z ↔ accepts color v z)) : Nonempty (group color w ≃* group color v) := by
    obtain ⟨z, tz, wz⟩ := shortW
    obtain ⟨q, tq, vq⟩ := shortV
    have sw : accepts color w z := (accepts_iff tw tz).2 (by
      rw [wz]
      exact ⟨MonoidHom.id _,fun _ _ e => e⟩)
    have sv : accepts color v q := (accepts_iff tv tq).2 (by
      rw [vq]
      exact ⟨MonoidHom.id _,fun _ _ e => e⟩)
    have first := acceptImpliesEmbedding ((bounded z tz).1 sw)
    have second := acceptImpliesEmbedding ((bounded q tq).2 sv)
    rw [wz] at first
    rw [vq] at second
    obtain ⟨f,hf⟩ := first
    obtain ⟨g,hg⟩ := second
    exact mulEquivOfEmbeddings f hf g hg
  have backward (iso : Nonempty (group color w ≃* group color v)) :
      ∀ r (z : Fin r → Equiv.Perm S), connected z →
        (accepts color w z ↔ accepts color v z) := by
    obtain ⟨e⟩ := iso
    intro r z tz
    rw [accepts_iff tw tz,accepts_iff tv tz]
    exact ⟨fun ⟨a,ha⟩ => ⟨e.toMonoidHom.comp a,e.injective.comp ha⟩,
      fun ⟨a,ha⟩ => ⟨e.symm.toMonoidHom.comp a,e.symm.injective.comp ha⟩⟩
  exact ⟨⟨fun a z tz => a cap z tz,fun a => backward (forward a)⟩,
    ⟨forward,fun a z tz => backward a cap z tz⟩⟩

noncomputable def portSet (color : S → I) : Finset (Equiv.Perm S) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact Finset.univ.filter fun g => ∀ x, color (g x) = color x

noncomputable def symSet (color : S → I) (w : Fin h → Equiv.Perm S) : Finset (Equiv.Perm S) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (portSet color).filter fun g => ∀ j x, g (w j x) = w j (g x)

theorem port_mem (color : S → I) (f : Equiv.Perm S) :
    f ∈ portSet color ↔ typed color f := by
  classical
  simp [portSet,typed]

theorem sym_mem (color : S → I) (w : Fin h → Equiv.Perm S) (g : Equiv.Perm S) :
    g ∈ symSet color w ↔ g ∈ group color w := by
  classical
  simp [symSet,port_mem,memGroup]

def rawAccepts (color : S → I) (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) : Prop :=
  ∃ f ∈ portSet color, ∀ b ∈ symSet color z,
    ∃ a ∈ symSet color w, ∀ x, b (f x) = f (a x)

theorem rawAccepts_iff (color : S → I) (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) :
    rawAccepts color w z ↔ accepts color w z := by
  simp only [rawAccepts,port_mem,sym_mem,accepts]
  constructor
  · rintro ⟨f,hf,ha⟩
    refine ⟨f,hf,fun b => ?_⟩
    obtain ⟨a,ha',eq⟩ := ha b.val b.property
    exact ⟨⟨a,ha'⟩,eq⟩
  · rintro ⟨f,hf,ha⟩
    refine ⟨f,hf,fun b hb => ?_⟩
    obtain ⟨a, h⟩ := ha ⟨b,hb⟩
    exact ⟨a.val,a.property,h⟩

abbrev Raw (color : S → I) (w : Fin h → Equiv.Perm S) :=
  {g : Equiv.Perm S // g ∈ symSet color w}

def rawEquiv (color : S → I) (w : Fin h → Equiv.Perm S) : group color w ≃ Raw color w :=
  ⟨fun g => ⟨g.val,(sym_mem color w g.val).2 g.property⟩,
    fun g => ⟨g.val,(sym_mem color w g.val).1 g.property⟩,
    fun _ => rfl,fun _ => rfl⟩

def rawIso (color : S → I) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S) : Prop :=
  ∃ u : Raw color w → Raw color v, Function.Bijective u ∧
    ∀ x y e : Raw color w, e.val = x.val*y.val → (u e).val = (u x).val*(u y).val

theorem rawIso_iff (color : S → I) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S) :
    rawIso color w v ↔ Nonempty (group color w ≃* group color v) := by
  constructor
  · rintro ⟨u,bu,product⟩
    let e : group color w ≃ group color v :=
      (rawEquiv color w).trans ((Equiv.ofBijective u bu).trans (rawEquiv color v).symm)
    refine ⟨{toEquiv := e,map_mul' := fun x y => Subtype.ext ?_}⟩
    exact product ((rawEquiv color w) x) ((rawEquiv color w) y) ((rawEquiv color w) (x*y)) rfl
  · rintro ⟨e⟩
    let u : Raw color w ≃ Raw color v :=
      (rawEquiv color w).symm.trans (e.toEquiv.trans (rawEquiv color v))
    refine ⟨u,u.bijective,fun x y z hz => ?_⟩
    have eq : (rawEquiv color w).symm z =
        (rawEquiv color w).symm x * (rawEquiv color w).symm y := Subtype.ext hz
    exact congrArg (fun a : group color v => a.val) ((congrArg e eq).trans (map_mul e _ _))

theorem compareRaw (color : S → I) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S)
    (tw : connected w) (tv : connected v) (cap : ℕ)
    (shortW : ∃ z : Fin cap → Equiv.Perm S, connected z ∧ group color z = group color w)
    (shortV : ∃ z : Fin cap → Equiv.Perm S, connected z ∧ group color z = group color v) :
    ((∀ r (z : Fin r → Equiv.Perm S), connected z →
          (rawAccepts color w z ↔ rawAccepts color v z)) ↔
      ∀ z : Fin cap → Equiv.Perm S, connected z →
        (rawAccepts color w z ↔ rawAccepts color v z)) ∧
    ((∀ z : Fin cap → Equiv.Perm S, connected z →
        (rawAccepts color w z ↔ rawAccepts color v z)) ↔ rawIso color w v) := by
  simpa only [rawAccepts_iff,rawIso_iff] using compare color w v tw tv cap shortW shortV

end PEqualNP.Outside.L_lib_2475

open PEqualNP.Outside.L_lib_2475 in
theorem PEqualNP.Outside.L_lib_2475 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (n : Fin d → Nat), 3 ≤ ∑ i, n i →
  let S := (i : Fin d) × Fin (n i)
  let G := Finset.univ.filter (fun g : Equiv.Perm S => ∀ x, (g x).1 = x.1)
  let trans := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y
  let sym := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    G.filter (fun g => ∀ j x, g (w j x) = w j (g x))
  let accepts := fun {h k : Nat} (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S) =>
    ∃ f ∈ G, ∀ b ∈ sym z, ∃ a ∈ sym w, ∀ x, b (f x) = f (a x)
  ∀ (h k : Nat) (w : Fin h → Equiv.Perm S) (v : Fin k → Equiv.Perm S),
    trans w → trans v →
    let cap := max 2 (Nat.log2 (∑ i, n i))
    let allTests := ∀ (r : Nat) (z : Fin r → Equiv.Perm S), trans z →
      (accepts w z ↔ accepts v z)
    let boundedTests := ∀ z : Fin cap → Equiv.Perm S, trans z →
      (accepts w z ↔ accepts v z)
    let Left := {g : Equiv.Perm S // g ∈ sym w}
    let Right := {g : Equiv.Perm S // g ∈ sym v}
    let iso := ∃ u : Left → Right, Function.Bijective u ∧
      ∀ x y e : Left, e.val = x.val * y.val → (u e).val = (u x).val * (u y).val
    (allTests ↔ boundedTests) ∧ (boundedTests ↔ iso)) := by
  classical
  dsimp only
  intro d n size h k w v tw tv
  let S := (i : Fin d) × Fin (n i)
  let color : S → Fin d := Sigma.fst
  have cardS : Fintype.card S = ∑ i, n i := by
    simp [S, Fintype.card_sigma]
  have small {r : ℕ} (p : Fin r → Equiv.Perm S) (trans : connected p) :
      ∃ z : Fin (max 2 (Nat.log2 (∑ i, n i))) → Equiv.Perm S,
        connected z ∧ group color z = group color p := by
    have big : 3 ≤ Fintype.card S := cardS.symm ▸ size
    have context := Bounded.bounded_context big (group color p) (freeGroup trans)
    rw [cardS] at context
    obtain ⟨z,tz,cent⟩ := context
    refine ⟨z,tz,Subgroup.ext fun g => ?_⟩
    rw [memGroup]
    exact ⟨fun a => (cent g).mp a.2, fun a => ⟨(memGroup.mp a).1,(cent g).mpr a⟩⟩
  have result := compareRaw color w v tw tv _ (small w tw) (small v tv)
  unfold color rawAccepts rawIso Raw symSet portSet connected at result
  convert result using 1
