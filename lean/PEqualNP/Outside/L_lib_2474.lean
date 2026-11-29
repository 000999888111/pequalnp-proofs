import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2474

lemma triv {Γ X : Type} [Group Γ] [Finite Γ] [Fintype X] (ρ : Γ →* Equiv.Perm X)
    (free : ∀ g x, ρ g x = x → g = 1) :
    ∃ t, Fintype.card X = Nat.card Γ * t ∧
      ∃ φ : Γ × Fin t ≃ X, ∀ g g' q, φ (g * g', q) = ρ g (φ (g', q)) := by
  classical
  let st : Setoid X := ⟨fun x y => ∃ g, ρ g x = y,
    ⟨fun x => ⟨1, by simp⟩,
     fun {x y} ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ← Equiv.Perm.mul_apply, ← map_mul]; simp⟩,
     fun {x y z} ⟨g, h⟩ ⟨k, l⟩ => ⟨k * g, by rw [map_mul, Equiv.Perm.mul_apply, h, l]⟩⟩⟩
  let t := Nat.card (Quotient st)
  let e : Fin t ≃ Quotient st := (Finite.equivFin _).symm
  let f : Γ × Fin t → X := fun p => ρ p.1 (e p.2).out
  have inj : Function.Injective f := by
    rintro ⟨g, q⟩ ⟨g', q'⟩ h
    change ρ g (e q).out = ρ g' (e q').out at h
    have h1 : ρ (g'⁻¹ * g) (e q).out = (e q').out := by
      rw [map_mul, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← map_mul]; simp
    have h2 : e q = e q' := by
      rw [← Quotient.out_eq (e q), ← Quotient.out_eq (e q')]
      exact Quotient.sound ⟨_, h1⟩
    have h3 : q = q' := e.injective h2
    subst h3
    have h4 := free _ _ h1
    rw [inv_mul_eq_one] at h4
    rw [h4]
  have surj : Function.Surjective f := by
    intro x
    have : st.r (Quotient.mk st x).out x := Quotient.exact (Quotient.out_eq _)
    obtain ⟨g, hg⟩ := this
    exact ⟨(g, e.symm (Quotient.mk st x)), by simp only [f, Equiv.apply_symm_apply]; exact hg⟩
  let φ := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨t, ?_, φ, ?_⟩
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_congr φ, Nat.card_prod, Nat.card_fin]
  · intro g g' q
    change ρ (g * g') (e q).out = ρ g (ρ g' (e q).out)
    rw [map_mul, Equiv.Perm.mul_apply]

lemma std (Γ : Type) [Group Γ] [Finite Γ] (t : ℕ) :
    Nat.card {e : Equiv.Perm (Γ × Fin t) //
      ∀ g g' q, e (g * g', q) = (g * (e (g', q)).1, (e (g', q)).2)}
      = Nat.card Γ ^ t * t.factorial := by
  classical
  let mk : Equiv.Perm (Fin t) × (Fin t → Γ) → Equiv.Perm (Γ × Fin t) := fun p =>
    { toFun := fun x => (x.1 * p.2 x.2, p.1 x.2)
      invFun := fun y => (y.1 * (p.2 (p.1.symm y.2))⁻¹, p.1.symm y.2)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  let Φ : Equiv.Perm (Fin t) × (Fin t → Γ) → {e : Equiv.Perm (Γ × Fin t) //
      ∀ g g' q, e (g * g', q) = (g * (e (g', q)).1, (e (g', q)).2)} :=
    fun p => ⟨mk p, fun g g' q => by simp [mk, mul_assoc]⟩
  have inj : Function.Injective Φ := by
    intro p p' h
    have h' : ∀ q, mk p (1, q) = mk p' (1, q) := fun q => by
      have := congrArg Subtype.val h
      exact congrArg (fun e : Equiv.Perm (Γ × Fin t) => e (1, q)) this
    simp only [mk, Equiv.coe_fn_mk, one_mul, Prod.mk.injEq] at h'
    exact Prod.ext (Equiv.ext fun q => (h' q).2) (funext fun q => (h' q).1)
  have surj : Function.Surjective Φ := by
    rintro ⟨e, he⟩
    have key : ∀ g q, e (g, q) = (g * (e (1, q)).1, (e (1, q)).2) := fun g q => by
      simpa using he g 1 q
    have si : Function.Surjective (fun q => (e (1, q)).2) := by
      intro r
      obtain ⟨⟨g, q⟩, h⟩ := e.surjective (1, r)
      rw [key] at h
      exact ⟨q, (Prod.mk.inj h).2⟩
    let σ : Equiv.Perm (Fin t) := Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr si, si⟩
    refine ⟨(σ, fun q => (e (1, q)).1), Subtype.ext (Equiv.ext fun x => ?_)⟩
    exact (key x.1 x.2).symm
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨inj, surj⟩), Nat.card_prod, Nat.card_perm,
    Nat.card_fun, Nat.card_fin, mul_comm]

lemma count {Γ X : Type} [Group Γ] [Finite Γ] [Fintype X] (ρ σ : Γ →* Equiv.Perm X)
    (fρ : ∀ g x, ρ g x = x → g = 1) (fσ : ∀ g x, σ g x = x → g = 1) :
    Nat.card {e : Equiv.Perm X // ∀ g x, σ g (e x) = e (ρ g x)}
      = Nat.card Γ ^ (Fintype.card X / Nat.card Γ) * (Fintype.card X / Nat.card Γ).factorial := by
  obtain ⟨t, ht, φ, hφ⟩ := triv ρ fρ
  obtain ⟨t', ht', ψ, hψ⟩ := triv σ fσ
  have pos : 0 < Nat.card Γ := Nat.card_pos
  have : t' = t := Nat.eq_of_mul_eq_mul_left pos (ht'.symm.trans ht)
  subst this
  rw [ht, Nat.mul_div_cancel_left _ pos, ← std Γ t']
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.equivCongr φ.symm ψ.symm) fun e => ?_)
  have ap : ∀ y, (Equiv.equivCongr φ.symm ψ.symm) e y = ψ.symm (e (φ y)) := fun y => rfl
  have ψs : ∀ g x, ψ.symm (σ g x) = (g * (ψ.symm x).1, (ψ.symm x).2) := by
    intro g x
    apply ψ.injective
    rw [Equiv.apply_symm_apply, hψ, Prod.mk.eta, Equiv.apply_symm_apply]
  constructor
  · intro h g g' q
    rw [ap, ap, hφ, ← h, ψs]
  · intro h g x
    obtain ⟨⟨g', q⟩, rfl⟩ := φ.surjective x
    have := h g g' q
    rw [ap, ap, hφ, ← ψs] at this
    exact (ψ.symm.injective this).symm

end PEqualNP.Outside.L_lib_2474

theorem PEqualNP.Outside.L_lib_2474 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (n : Fin d → Nat), 0 < ∑ i, n i →
  let S := (i : Fin d) × Fin (n i)
  let G := Finset.univ.filter (fun g : Equiv.Perm S => ∀ x, (g x).1 = x.1)
  let trans := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    ∀ x y, Relation.ReflTransGen (fun v z => ∃ j, w j v = z ∨ w j z = v) x y
  let sym := fun {h : Nat} (w : Fin h → Equiv.Perm S) =>
    G.filter (fun g => ∀ j x, g (w j x) = w j (g x))
  ∀ (h k : Nat) (w : Fin h → Equiv.Perm S) (z : Fin k → Equiv.Perm S),
    trans w → trans z →
    let A := sym w
    let B := sym z
    let Left := {g : Equiv.Perm S // g ∈ A}
    let Right := {g : Equiv.Perm S // g ∈ B}
    let emb := Nat.card {u : Right → Left //
      Function.Injective u ∧ ∀ x y e : Right, e.val = x.val * y.val →
        (u e).val = (u x).val * (u y).val}
    let good := G.filter (fun f => ∀ b ∈ B, ∃ leftPerm ∈ A, ∀ x, b (f x) = f (leftPerm x))
    let orbit := fun (f : Equiv.Perm S) => G.filter (fun v =>
      ∃ leftPerm ∈ A, ∃ b ∈ B, ∀ x, v (leftPerm x) = b (f x))
    (good.image orbit).card * A.card =
      emb * ∏ i, B.card ^ (n i / B.card) * Nat.factorial (n i / B.card)) := by
  classical
  intro d n _ S G trans sym h k w z hw hz A B Left Right emb good orbit
  have memS : ∀ {m : ℕ} (v : Fin m → Equiv.Perm S) (g : Equiv.Perm S),
      g ∈ sym v ↔ (∀ x, (g x).1 = x.1) ∧ ∀ j x, g (v j x) = v j (g x) := by
    intro m v g
    simp only [sym, G, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.rfl
  have memG : ∀ g : Equiv.Perm S, g ∈ G ↔ ∀ x, (g x).1 = x.1 := by
    intro g; simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
  have sub : ∀ {m : ℕ} (v : Fin m → Equiv.Perm S), ∃ H : Subgroup (Equiv.Perm S),
      ∀ g, g ∈ H ↔ g ∈ sym v := by
    intro m v
    refine ⟨Subgroup.ofDiv (↑(sym v)) ⟨1, ?_⟩ ?_, fun g => Iff.rfl⟩
    · exact Finset.mem_coe.2 ((memS v 1).2 ⟨fun _ => rfl, fun _ _ => rfl⟩)
    · intro a ha b hb
      rw [Finset.mem_coe, memS] at ha hb ⊢
      have i1 : ∀ x, (b⁻¹ x).1 = x.1 := fun x => by
        have := hb.1 (b⁻¹ x); simpa using this.symm
      have i2 : ∀ j x, b⁻¹ (v j x) = v j (b⁻¹ x) := fun j x => by
        apply b.injective; rw [hb.2]; simp
      refine ⟨fun x => ?_, fun j x => ?_⟩
      · rw [Equiv.Perm.mul_apply, ha.1, i1]
      · simp only [Equiv.Perm.mul_apply]; rw [i2, ha.2]
  have free : ∀ {m : ℕ} (v : Fin m → Equiv.Perm S), trans v → ∀ g ∈ sym v, ∀ x, g x = x → g = 1 := by
    intro m v tv g hg x hx
    rw [memS] at hg
    ext1 y
    change g y = y
    induction tv x y with
    | refl => exact hx
    | tail _ st ih =>
      obtain ⟨j, e | e⟩ := st
      · rw [← e, hg.2, ih]
      · apply (v j).injective; rw [← hg.2, e, ih]
  obtain ⟨HA, hA⟩ := sub w
  obtain ⟨HB, hB⟩ := sub z
  have hA' : ∀ g, g ∈ A ↔ g ∈ HA := fun g => (hA g).symm
  have hB' : ∀ g, g ∈ B ↔ g ∈ HB := fun g => (hB g).symm
  have AG : ∀ a ∈ HA, ∀ x, (a x).1 = x.1 := fun a ha => ((memS w a).1 ((hA a).1 ha)).1
  have BG : ∀ a ∈ HB, ∀ x, (a x).1 = x.1 := fun a ha => ((memS z a).1 ((hB a).1 ha)).1
  have goodiff : ∀ f, f ∈ good ↔ (∀ x, (f x).1 = x.1) ∧ ∀ b ∈ HB, f⁻¹ * b * f ∈ HA := by
    intro f
    simp only [good, Finset.mem_filter, memG]
    refine and_congr_right fun _ => ⟨fun H b hb => ?_, fun H b hb => ?_⟩
    · obtain ⟨a, ha, e⟩ := H b ((hB' b).2 hb)
      have : f⁻¹ * b * f = a := by
        ext1 x; simp [Equiv.Perm.mul_apply, e]
      rw [this]; exact (hA' a).1 ha
    · exact ⟨_, (hA' _).2 (H b ((hB' b).1 hb)), fun x => by simp [Equiv.Perm.mul_apply]⟩
  have orb : ∀ f ∈ good, ∀ v, v ∈ orbit f ↔ f⁻¹ * v ∈ HA := by
    intro f hf v
    rw [goodiff] at hf
    simp only [orbit, Finset.mem_filter, memG]
    constructor
    · rintro ⟨_, a, ha, b, hb, e⟩
      have : v = b * f * a⁻¹ := by
        ext1 x
        have := e (a⁻¹ x)
        simpa using this
      have e2 : f⁻¹ * v = (f⁻¹ * b * f) * a⁻¹ := by rw [this]; group
      rw [e2]
      exact HA.mul_mem (hf.2 b ((hB' b).1 hb)) (HA.inv_mem ((hA' a).1 ha))
    · intro hv
      refine ⟨fun x => ?_, (f⁻¹ * v)⁻¹, (hA' _).2 (HA.inv_mem hv), 1, (hB' _).2 HB.one_mem, fun x => ?_⟩
      · have := hf.1 ((f⁻¹ * v) x)
        have e : f ((f⁻¹ * v) x) = v x := by simp
        rw [e] at this
        rw [this, AG _ hv]
      · have : v * (f⁻¹ * v)⁻¹ = f := by group
        exact congrArg (fun p : Equiv.Perm S => p x) this
  have goodmul : ∀ f ∈ good, ∀ a ∈ HA, f * a ∈ good := by
    intro f hf a ha
    rw [goodiff] at hf ⊢
    refine ⟨fun x => by rw [Equiv.Perm.mul_apply, hf.1, AG a ha], fun b hb => ?_⟩
    have : (f * a)⁻¹ * b * (f * a) = a⁻¹ * (f⁻¹ * b * f) * a := by group
    rw [this]
    exact HA.mul_mem (HA.mul_mem (HA.inv_mem ha) (hf.2 b hb)) ha
  have Acard : A.card = Nat.card HA := by
    rw [← Nat.card_eq_finsetCard]; exact Nat.card_congr (Equiv.subtypeEquivRight hA')
  have Bcard : B.card = Nat.card HB := by
    rw [← Nat.card_eq_finsetCard]; exact Nat.card_congr (Equiv.subtypeEquivRight hB')
  have step1 : (good.image orbit).card * A.card = good.card := by
    rw [Finset.card_eq_sum_card_image orbit good, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun O hO => ?_
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hO
    have : good.filter (fun f' => orbit f' = orbit f) = A.image (fun a => f * a) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hv, e⟩
        have : v ∈ orbit v := (orb v hv v).2 (by simp)
        rw [e, orb f hf] at this
        exact ⟨_, (hA' _).2 this, by group⟩
      · rintro ⟨a, ha, rfl⟩
        have ha' := (hA' a).1 ha
        have g' := goodmul f hf a ha'
        refine ⟨g', ?_⟩
        ext u
        rw [orb _ g', orb f hf]
        have : f⁻¹ * u = a * ((f * a)⁻¹ * u) := by group
        rw [this]
        exact (HA.mul_mem_cancel_left ha').symm
    rw [this, Finset.card_image_of_injective _ (mul_right_injective f)]
  suffices H : good.card = emb * ∏ i, B.card ^ (n i / B.card) * Nat.factorial (n i / B.card) by
    rw [← H]; convert step1
  let E := {u : Right → Left //
      Function.Injective u ∧ ∀ x y e : Right, e.val = x.val * y.val →
        (u e).val = (u x).val * (u y).val}
  have : Finite E := inferInstanceAs (Finite {u : Right → Left // _})
  have : Fintype E := Fintype.ofFinite E
  have conj : ∀ f : {f // f ∈ good}, ∀ b : Right, f.1⁻¹ * b.1 * f.1 ∈ A := fun f b =>
    (hA' _).2 (((goodiff f.1).1 f.2).2 b.1 ((hB' _).1 b.2))
  let π : {f // f ∈ good} → E := fun f =>
    ⟨fun b => ⟨f.1⁻¹ * b.1 * f.1, conj f b⟩, by
      refine ⟨fun b c e => ?_, fun x y e he => ?_⟩
      · have := congrArg Subtype.val e
        exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
      · change f.1⁻¹ * e.1 * f.1 = (f.1⁻¹ * x.1 * f.1) * (f.1⁻¹ * y.1 * f.1)
        rw [he]; group⟩
  have fib : ∀ u : E, Nat.card {f // π f = u}
      = ∏ i, B.card ^ (n i / B.card) * Nat.factorial (n i / B.card) := by
    intro u
    have one : (1 : Equiv.Perm S) ∈ B := (hB' _).2 HB.one_mem
    have mB : ∀ b : HB, (b : Equiv.Perm S) ∈ B := fun b => (hB' _).2 b.2
    let U : HB → Equiv.Perm S := fun b => (u.1 ⟨b.1, mB b⟩).1
    have Umem : ∀ b, U b ∈ HA := fun b => (hA' _).1 (u.1 ⟨b.1, mB b⟩).2
    have Umul : ∀ a b, U (a * b) = U a * U b := fun a b => u.2.2 _ _ _ rfl
    have U1 : U 1 = 1 := by
      have := Umul 1 1
      rw [one_mul] at this
      exact left_eq_mul.1 this
    have Uinj : ∀ b, U b = 1 → b = 1 := by
      intro b hb
      have : u.1 ⟨b.1, mB b⟩ = u.1 ⟨(1 : HB).1, mB 1⟩ := Subtype.ext (hb.trans U1.symm)
      have h2 := congrArg Subtype.val (u.2.1 this)
      exact Subtype.ext h2
    have res : ∀ (g : Equiv.Perm S), (∀ x, (g x).1 = x.1) → ∀ i, ∃ p : Equiv.Perm (Fin (n i)),
        ∀ a, g ⟨i, a⟩ = ⟨i, p a⟩ := by
      intro g hg i
      have : ∀ a, ∃ c, g ⟨i, a⟩ = ⟨i, c⟩ := by
        intro a
        have := hg ⟨i, a⟩
        revert this
        generalize g ⟨i, a⟩ = y
        obtain ⟨j, c⟩ := y
        rintro (rfl : j = i)
        exact ⟨c, rfl⟩
      choose p hp using this
      have inj : Function.Injective p := by
        intro a b e
        have : g ⟨i, a⟩ = g ⟨i, b⟩ := by rw [hp, hp, e]
        exact eq_of_heq (Sigma.mk.inj (g.injective this)).2
      exact ⟨Equiv.ofBijective p ⟨inj, Finite.injective_iff_surjective.1 inj⟩, hp⟩
    choose ρf hρ using fun b : HB => res (U b) (AG _ (Umem b))
    choose σf hσ using fun b : HB => res b.1 (BG _ b.2)
    have inj2 : ∀ (i) (a c : Fin (n i)), (⟨i, a⟩ : S) = ⟨i, c⟩ → a = c := fun i a c e => eq_of_heq (Sigma.mk.inj e).2
    let ρ : ∀ i, HB →* Equiv.Perm (Fin (n i)) := fun i => MonoidHom.mk' (fun b => ρf b i) (by
      intro a b; ext1 x; apply inj2 i
      rw [Equiv.Perm.mul_apply, ← hρ, ← hρ, ← hρ, Umul, Equiv.Perm.mul_apply])
    let σ : ∀ i, HB →* Equiv.Perm (Fin (n i)) := fun i => MonoidHom.mk' (fun b => σf b i) (by
      intro a b; ext1 x; apply inj2 i
      rw [Equiv.Perm.mul_apply, ← hσ, ← hσ, ← hσ, Subgroup.coe_mul, Equiv.Perm.mul_apply])
    have fρ : ∀ i b x, ρ i b x = x → b = 1 := by
      intro i b x e
      apply Uinj
      refine free w hw _ ((hA _).1 (Umem b)) ⟨i, x⟩ ?_
      rw [hρ]; exact congrArg (Sigma.mk i) e
    have fσ : ∀ i b x, σ i b x = x → b = 1 := by
      intro i b x e
      apply Subtype.ext
      refine free z hz _ ((hB _).1 b.2) ⟨i, x⟩ ?_
      rw [hσ]; exact congrArg (Sigma.mk i) e
    let T := ∀ i, {e : Equiv.Perm (Fin (n i)) // ∀ g x, σ i g (e x) = e (ρ i g x)}
    let glue : (∀ i, Equiv.Perm (Fin (n i))) → Equiv.Perm S := fun p => Equiv.sigmaCongrRight p
    have glue_ap : ∀ p i a, glue p ⟨i, a⟩ = ⟨i, p i a⟩ := fun p i a => rfl
    have fiber_iff : ∀ f : {f // f ∈ good}, π f = u ↔ ∀ (b : HB) x, b.1 (f.1 x) = f.1 (U b x) := by
      intro f
      constructor
      · intro e b x
        have : f.1⁻¹ * b.1 * f.1 = U b :=
          congrArg (fun v : E => (v.1 ⟨b.1, mB b⟩).1) e
        rw [← this]; simp
      · intro H
        refine Subtype.ext (funext fun b => Subtype.ext ?_)
        change f.1⁻¹ * b.1 * f.1 = (u.1 b).1
        ext1 x
        have := H ⟨b.1, (hB' _).1 b.2⟩ x
        change b.1 (f.1 x) = f.1 ((u.1 b).1 x) at this
        simp [this]
    have key : ∀ p : ∀ i, Equiv.Perm (Fin (n i)),
        (∀ (b : HB) x, b.1 (glue p x) = glue p (U b x)) ↔ ∀ i g x, σ i g (p i x) = p i (ρ i g x) := by
      intro p
      constructor
      · intro H i g x
        apply inj2 i
        have := H g ⟨i, x⟩
        rw [glue_ap, hσ, hρ, glue_ap] at this
        exact this
      · rintro H b ⟨i, x⟩
        rw [glue_ap, hσ, hρ, glue_ap]
        exact congrArg (Sigma.mk i) (H i b x)
    have gg : ∀ t : T, glue (fun i => (t i).1) ∈ good := by
      intro t
      have H := (key (fun i => (t i).1)).2 (fun i => (t i).2)
      rw [goodiff]
      refine ⟨fun x => rfl, fun b hb => ?_⟩
      have : (glue fun i => (t i).1)⁻¹ * b * (glue fun i => (t i).1) = U ⟨b, hb⟩ := by
        ext1 x
        have := H ⟨b, hb⟩ x
        simp [this]
      rw [this]; exact Umem _
    let Φ : T → {f // π f = u} := fun t =>
      ⟨⟨_, gg t⟩, (fiber_iff _).2 ((key (fun i => (t i).1)).2 (fun i => (t i).2))⟩
    have Φinj : Function.Injective Φ := by
      intro s t e
      have e' : glue (fun i => (s i).1) = glue (fun i => (t i).1) :=
        congrArg (fun v : {f // π f = u} => v.1.1) e
      funext i
      refine Subtype.ext (Equiv.ext fun a => inj2 i _ _ ?_)
      exact congrArg (fun g : Equiv.Perm S => g ⟨i, a⟩) e'
    have Φsurj : Function.Surjective Φ := by
      rintro ⟨f, hf⟩
      choose p hp using res f.1 ((goodiff f.1).1 f.2).1
      have e : glue p = f.1 := by
        ext1 ⟨i, a⟩
        rw [glue_ap, hp]
      have H := (fiber_iff f).1 hf
      rw [← e] at H
      have H' := (key p).1 H
      exact ⟨fun i => ⟨p i, H' i⟩, Subtype.ext (Subtype.ext e)⟩
    rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨Φinj, Φsurj⟩), Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PEqualNP.Outside.L_lib_2474.count (ρ i) (σ i) (fρ i) (fσ i), Fintype.card_fin, Bcard]
  have total : good.card = Nat.card E * ∏ i, B.card ^ (n i / B.card) * Nat.factorial (n i / B.card) := by
    rw [← Nat.card_eq_finsetCard, ← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma,
      Finset.sum_congr rfl (fun u _ => fib u), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Nat.card_eq_fintype_card]
  exact total
