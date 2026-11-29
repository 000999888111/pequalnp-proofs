import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60332

theorem separates_subspaces {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) K) :
    ∃ a : K, a ≠ 0 ∧ ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0 := by
  classical
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have space : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  have ambient : Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  letI : Finite V := Nat.finite_of_card_ne_zero (space ▸ by positivity)
  let ratio (p : V × V) := (p.1 : K) / (p.2 : K)
  have ns : ¬ Function.Surjective ratio := by
    intro h
    have small := Nat.card_le_card_of_surjective _ h
    rw [Nat.card_prod, space, ambient, ← pow_add] at small
    have large : 2 ^ (Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) V) <
        2 ^ Module.finrank (ZMod 2) K :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  obtain ⟨a,ha⟩ := not_forall.mp ns
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨(0,0),by simp [ratio]⟩
  refine ⟨a,ha0,?_⟩
  intro x y hxy
  by_cases hy : y = 0
  · subst y
    exact ⟨Subtype.ext (by simpa using hxy), rfl⟩
  · exfalso
    have hy' : (y : K) ≠ 0 := fun e => hy (Subtype.ext e)
    exact ha ⟨(x,y), (div_eq_iff hy').2 hxy⟩

theorem injective_sum {K : Type} [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (a : K)
    (sep : ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0) :
    Function.Injective (fun p : V × V => (p.1 : K) + a * (p.2 : K)) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  change (x : K) + a * (y : K) = (z : K) + a * (w : K) at h
  obtain ⟨hx,hy⟩ := sep (x-z) (w-y) (by
    change (x : K) - (z : K) = a * ((w : K) - (y : K))
    rw [mul_sub]
    linear_combination h)
  exact Prod.ext (sub_eq_zero.mp hx) (sub_eq_zero.mp hy).symm

theorem extend_on_both {K : Type} [Field K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (a : K)
    (sep : ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0)
    (u v : V →ₗ[ZMod 2] ZMod 2) :
    ∃ f : K →ₗ[ZMod 2] ZMod 2, ∀ x y : V, f ((x : K) + a * (y : K)) = u x + v y := by
  let embed : (V × V) →ₗ[ZMod 2] K :=
    { toFun := fun p => (p.1 : K) + a * (p.2 : K)
      map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; simp [mul_add]; abel
      map_smul' := by
        rintro c ⟨x,y⟩
        change c • (x : K) + a * (c • (y : K)) = c • ((x : K) + a * (y : K))
        rw [smul_add, mul_smul_comm] }
  obtain ⟨back,hback⟩ := embed.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (injective_sum V a sep))
  refine ⟨(u.coprod v).comp back, ?_⟩
  intro x y
  have e : back (embed (x,y)) = (x,y) := LinearMap.congr_fun hback (x,y)
  change u ((back (embed (x,y))).1) + v ((back (embed (x,y))).2) = _
  rw [e]

theorem extension_count {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module (ZMod 2) U] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) U] [FiniteDimensional (ZMod 2) W]
    (e : U →ₗ[ZMod 2] W) (inj : Function.Injective e) (h : U →ₗ[ZMod 2] ZMod 2) :
    Nat.card {f : W →ₗ[ZMod 2] ZMod 2 // f.comp e = h} =
      2 ^ (Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) U) := by
  classical
  let R := LinearMap.lcomp (ZMod 2) (ZMod 2) e
  obtain ⟨back,hb⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have onto : Function.Surjective R := by
    intro g
    refine ⟨g.comp back, ?_⟩
    change (g.comp back).comp e = g
    rw [LinearMap.comp_assoc, hb, LinearMap.comp_id]
  obtain ⟨f0,hf⟩ := onto h
  let equiv : {f : W →ₗ[ZMod 2] ZMod 2 // R f = h} ≃ LinearMap.ker R :=
    { toFun := fun f => ⟨f.val-f0, by change R (f.val-f0) = 0; rw [map_sub, f.property,hf,sub_self]⟩
      invFun := fun z => ⟨z.val+f0, by rw [map_add, show R z.val = 0 from z.property,hf,zero_add]⟩
      left_inv := fun f => Subtype.ext (sub_add_cancel ..)
      right_inv := fun z => Subtype.ext (add_sub_cancel_right ..) }
  have dims := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top,
    Module.finrank_linearMap_self, Module.finrank_linearMap_self] at dims
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  change Nat.card {f : W →ₗ[ZMod 2] ZMod 2 // R f = h} = _
  rw [Nat.card_congr equiv, Module.natCard_eq_pow_finrank (K := ZMod 2), base]
  congr 1
  omega

theorem avoid_values {A I : Type*} [Finite I] (P : A → Prop) (bad : I → A)
    (room : Nat.card I < Nat.card {x // P x}) : ∃ x, P x ∧ ∀ i, x ≠ bad i := by
  classical
  by_contra! h
  choose key eq using fun x : {x // P x} => h x.val x.property
  have inj : Function.Injective key := by
    intro x y hh
    apply Subtype.ext
    exact (eq x).trans ((congrArg bad hh).trans (eq y).symm)
  exact (Nat.not_lt_of_ge (Nat.card_le_card_of_injective key inj)) room

def mix {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) (s : ZMod 2 × ZMod 2) : K :=
  algebraMap (ZMod 2) K s.1 + algebraMap (ZMod 2) K s.2 * a

theorem mix_nonzero {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) (ha : a ≠ 0)
    (h1 : a ≠ 1) (s : ZMod 2 × ZMod 2) (hs : s ≠ 0) : mix a s ≠ 0 := by
  have sum : (1 : K) + 1 = 0 := by
    have h := congrArg (algebraMap (ZMod 2) K) (show (1 : ZMod 2) + 1 = 0 by decide)
    simpa only [map_add,map_one,map_zero] using h
  have nz : 1 + a ≠ 0 := fun h => h1 (add_left_cancel (h.trans sum.symm))
  rcases s with ⟨p,q⟩
  fin_cases p <;> fin_cases q
  · exact (hs rfl).elim
  · change algebraMap (ZMod 2) K 0 + algebraMap (ZMod 2) K 1 * a ≠ 0
    simpa using ha
  · change algebraMap (ZMod 2) K 1 + algebraMap (ZMod 2) K 0 * a ≠ 0
    simp
  · change algebraMap (ZMod 2) K 1 + algebraMap (ZMod 2) K 1 * a ≠ 0
    simpa using nz

def pullRow {K : Type} [Field K] [Algebra (ZMod 2) K] (f : K →ₗ[ZMod 2] ZMod 2) (c : K) :
    K →ₗ[ZMod 2] ZMod 2 where
  toFun x := f (c*x)
  map_add' x y := by rw [mul_add,map_add]
  map_smul' b x := by simp

theorem independent_extensions {K U : Type} [Field K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (e : U →ₗ[ZMod 2] K) (inj : Function.Injective e)
    (room : Module.finrank (ZMod 2) U + 4 ≤ Module.finrank (ZMod 2) K)
    (a : K) (ha : a ≠ 0) (h1 : a ≠ 1) (u v : U →ₗ[ZMod 2] ZMod 2) :
    ∃ f g : K →ₗ[ZMod 2] ZMod 2, f.comp e = u ∧ g.comp e = v ∧
      ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
        s = 0 ∧ t = 0 := by
  classical
  have count (w : U →ₗ[ZMod 2] ZMod 2) :
      16 ≤ Nat.card {f : K →ₗ[ZMod 2] ZMod 2 // f.comp e = w} := by
    rw [extension_count e inj]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ _ by omega)
  obtain ⟨f,hf,avoid0⟩ := avoid_values (fun f : K →ₗ[ZMod 2] ZMod 2 => f.comp e = u)
    (fun _ : Unit => (0 : K →ₗ[ZMod 2] ZMod 2))
    (lt_of_lt_of_le (by simp) (count u))
  have fne := avoid0 ()
  let Pair := ZMod 2 × ZMod 2
  let Bad := Pair × {t : Pair // t ≠ 0}
  let bad (i : Bad) := -pullRow f (mix a i.1 / mix a i.2.val)
  have small : Nat.card Bad < 16 := by
    change Nat.card ((ZMod 2 × ZMod 2) × {t : ZMod 2 × ZMod 2 // t ≠ 0}) < 16
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  obtain ⟨g,hg,avoid⟩ := avoid_values (fun g : K →ₗ[ZMod 2] ZMod 2 => g.comp e = v) bad
    (lt_of_lt_of_le small (count v))
  refine ⟨f,g,hf,hg,?_⟩
  intro s t rel
  by_cases ht : t = 0
  · refine ⟨?_,ht⟩
    by_contra hs
    apply fne
    have hns := mix_nonzero a ha h1 s hs
    ext y
    have h := rel ((mix a s)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hns] at h
    simpa [ht,mix] using h
  · exfalso
    apply avoid (s,⟨t,ht⟩)
    have hnt := mix_nonzero a ha h1 t ht
    ext y
    change g y = -f ((mix a s / mix a t) * y)
    have h := rel ((mix a t)⁻¹ * y)
    rw [mul_inv_cancel_left₀ hnt, ← mul_assoc, ← div_eq_mul_inv] at h
    exact eq_neg_of_add_eq_zero_right h

theorem separate_nontrivial {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ ∀ x y : V, (x : K) = a * (y : K) → x = 0 ∧ y = 0 := by
  classical
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have vcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V)
  have kcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [base] at vcard kcard
  let d := Module.finrank (ZMod 2) V
  let k := Module.finrank (ZMod 2) K
  letI : Finite V := Nat.finite_of_card_ne_zero (vcard ▸ by positivity)
  let forbidden : Option (V × V) → K := fun p => p.elim 1 (fun q => (q.1 : K) / (q.2 : K))
  have ns : ¬ Function.Surjective forbidden := by
    intro h
    have le := Nat.card_le_card_of_surjective forbidden h
    rw [Finite.card_option,Nat.card_prod,vcard,kcard,← pow_add] at le
    change 2^k ≤ 2^(d+d)+1 at le
    have big : 2^(d+d+2) ≤ 2^k :=
      Nat.pow_le_pow_right (by decide) (show d+d+2 ≤ k by dsimp [d,k]; omega)
    rw [pow_add] at big
    have pos : 0 < 2^(d+d) := by positivity
    omega
  obtain ⟨a,bad⟩ := not_forall.mp ns
  have a0 : a ≠ 0 := by rintro rfl; exact bad ⟨some (0,0),by simp [forbidden]⟩
  have a1 : a ≠ 1 := by rintro rfl; exact bad ⟨none,rfl⟩
  refine ⟨a,a0,a1,?_⟩
  intro x y h
  by_cases hy : y = 0
  · subst y
    exact ⟨Subtype.ext (by simpa using h),rfl⟩
  · exfalso
    exact bad ⟨some (x,y),(div_eq_iff (fun e => hy (Subtype.ext e))).2 h⟩

theorem lift_four {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (u v w z : V →ₗ[ZMod 2] ZMod 2) :
    ∃ (a : K) (f g : K →ₗ[ZMod 2] ZMod 2),
      (∀ x y : V, f ((x : K) + a * (y : K)) = u x + v y ∧
                   g ((x : K) + a * (y : K)) = w x + z y) ∧
      ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
          s = 0 ∧ t = 0 := by
  obtain ⟨a,a0,a1,sep⟩ := separate_nontrivial V room
  let e : (V × V) →ₗ[ZMod 2] K :=
    { toFun p := (p.1 : K) + a * (p.2 : K)
      map_add' := by rintro ⟨x,y⟩ ⟨z,w⟩; simp [mul_add]; abel
      map_smul' := by rintro c ⟨x,y⟩; change c • (x : K) + a * (c • (y : K)) = c • ((x : K) + a * (y : K)); rw [smul_add,mul_smul_comm] }
  have dim : Module.finrank (ZMod 2) (V × V) + 4 ≤ Module.finrank (ZMod 2) K := by
    rw [Module.finrank_prod]; omega
  obtain ⟨f,g,ef,eg,ind⟩ := independent_extensions e (injective_sum V a sep) dim a a0 a1
    (u.coprod v) (w.coprod z)
  exact ⟨a,f,g,fun x y => ⟨LinearMap.congr_fun ef (x,y), LinearMap.congr_fun eg (x,y)⟩,ind⟩

def rowCoordinates {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K)
    (f g : K →ₗ[ZMod 2] ZMod 2) : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  LinearMap.pi ![f, pullRow f a, g, pullRow g a]

theorem mix_apply {K : Type} [Field K] [Algebra (ZMod 2) K] (a x : K)
    (s : ZMod 2 × ZMod 2) (f : K →ₗ[ZMod 2] ZMod 2) :
    f (mix a s * x) = s.1 * f x + s.2 * f (a*x) := by
  unfold mix
  rw [add_mul, mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul, map_smul]
  rfl

theorem coordinates_onto {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K)
    (f g : K →ₗ[ZMod 2] ZMod 2)
    (ind : ∀ s t : ZMod 2 × ZMod 2, (∀ x : K, f (mix a s * x) + g (mix a t * x) = 0) →
      s = 0 ∧ t = 0) : Function.Surjective (rowCoordinates a f g) := by
  classical
  let M := rowCoordinates a f g
  by_contra ns
  have proper : LinearMap.range M < ⊤ := lt_top_iff_ne_top.mpr
    (fun eq => ns (LinearMap.range_eq_top.mp eq))
  obtain ⟨h,hn,kill⟩ := (LinearMap.range M).exists_le_ker_of_lt_top proper
  let c (i : Fin 4) := h (Pi.basisFun (ZMod 2) (Fin 4) i)
  have expand (y : Fin 4 → ZMod 2) : h y = ∑ i, y i * c i := by
    conv_lhs => rw [← (Pi.basisFun (ZMod 2) (Fin 4)).sum_repr y]
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,c]
  obtain ⟨hs,ht⟩ := ind (c 0,c 1) (c 2,c 3) (fun x => by
    have v : h (M x) = 0 := kill ⟨x,rfl⟩
    rw [expand,Fin.sum_univ_four] at v
    change f x * c 0 + f (a * x) * c 1 + g x * c 2 + g (a*x) * c 3 = 0 at v
    rw [mix_apply,mix_apply]
    simpa only [mul_comm,add_assoc] using v)
  have c0 : ∀ i, c i = 0 := by
    intro i
    fin_cases i
    · exact congrArg Prod.fst hs
    · exact congrArg Prod.snd hs
    · exact congrArg Prod.fst ht
    · exact congrArg Prod.snd ht
  apply hn
  apply LinearMap.ext
  intro x
  change h x = 0
  rw [expand]
  simp [c0]

def pencilValue (x : Fin 4 → ZMod 2) : ZMod 2 :=
  x 0 + x 3 + x 0 * x 3 + x 1 * x 2

theorem fiber_product_card {U W : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W] (L : U →ₗ[ZMod 2] W) (onto : Function.Surjective L)
    (P : W → Prop) :
    Nat.card {u // P (L u)} = Nat.card {w // P w} * Nat.card (LinearMap.ker L) := by
  classical
  choose sect eq using onto
  let e : {u // P (L u)} ≃ {w // P w} × (LinearMap.ker L) :=
    { toFun := fun u => (⟨L u,u.property⟩,⟨u.val - sect (L u),by
          change L (u.val - sect (L u)) = 0
          rw [map_sub,eq,sub_self]⟩)
      invFun := fun p => ⟨p.2.val + sect p.1.val,by
          rw [map_add,show L p.2.val = 0 from p.2.property,eq,zero_add]
          exact p.1.property⟩
      left_inv := fun u => Subtype.ext (sub_add_cancel ..)
      right_inv := by
        rintro ⟨⟨w,hw⟩,⟨u,hu⟩⟩
        have h : L (u+sect w) = w := by
          rw [map_add,show L u = 0 from hu,eq,zero_add]
        apply Prod.ext
        · exact Subtype.ext h
        · apply Subtype.ext
          change u + sect w - sect (L (u+sect w)) = u
          rw [h,add_sub_cancel_right] }
  rw [Nat.card_congr e,Nat.card_prod]

theorem pencil_count {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (L : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)) (onto : Function.Surjective L) :
    8 * Nat.card {x : K // pencilValue (L x) = 1} = 5 * 2 ^ Module.finrank (ZMod 2) K := by
  have good : Nat.card {w : Fin 4 → ZMod 2 // pencilValue w = 1} = 10 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have full : Nat.card (Fin 4 → ZMod 2) = 16 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have all := fiber_product_card L onto (fun _ => True)
  have trivialCard (A : Type) : Nat.card {x : A // True} = Nat.card A :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => True.intro)
  rw [trivialCard K,trivialCard (Fin 4 → ZMod 2),full] at all
  have base : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  have kcard := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [base] at kcard
  rw [fiber_product_card L onto (fun w => pencilValue w = 1),good, ← kcard]
  omega

theorem tangent_witness : ∀ x : Fin 4 → ZMod 2, pencilValue x = 0 →
    ∃ b c : Fin 4 → ZMod 2,
      pencilValue b = 1 ∧ pencilValue c = 1 ∧ pencilValue (b+c) = 1 ∧
      pencilValue (x+b) = 1 ∧ pencilValue (x+c) = 1 ∧ pencilValue (x+b+c) = 1 := by
  decide +kernel

theorem pencil_cube (x b c : Fin 4 → ZMod 2) :
    pencilValue x = pencilValue (x+b) + pencilValue (x+c) + pencilValue (b+c) -
      pencilValue (x+b+c) - pencilValue b - pencilValue c := by
  simp only [pencilValue, Pi.add_apply]
  ring

theorem pencil_rigidity {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    (L R : U →ₗ[ZMod 2] (Fin 4 → ZMod 2)) (onto : Function.Surjective L)
    (cover : ∀ x, pencilValue (L x) = 1 → pencilValue (R x) = 1) :
    ∀ x, pencilValue (L x) = pencilValue (R x) := by
  have bits : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  intro x
  rcases bits (pencilValue (L x)) with hx | hx
  · obtain ⟨b,c,hb,hc,hbc,hxb,hxc,hxbc⟩ := tangent_witness (L x) hx
    obtain ⟨y,rfl⟩ := onto b
    obtain ⟨z,rfl⟩ := onto c
    have pair (v w : U) (h : pencilValue (L v + L w) = 1) :
        pencilValue (R v + R w) = 1 := by
      rw [← map_add]
      exact cover _ (by simpa only [map_add] using h)
    have triple : pencilValue (R x + R y + R z) = 1 := by
      simpa only [map_add] using cover (x+y+z) (by simpa only [map_add] using hxbc)
    rw [hx, pencil_cube (R x) (R y) (R z), pair x y hxb, pair x z hxc, pair y z hbc,
        triple,cover y hb,cover z hc]
    decide
  · exact hx.trans (cover x hx).symm

private def sq (a b c d : ZMod 2) : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
  Matrix.of fun i j => if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d)

private theorem sq_sum : ∀ a b c d : ZMod 2,
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = (Finset.univ : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (sq a b c d) (fun i : ↥J => i.val) (fun j : ↥J => j.val)))
      = pencilValue ![a,b,c,d] := by
  decide +kernel

private theorem test_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    pencilValue ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)] = 1 := by
  have hH : H = sq (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1)) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases p <;> fin_cases q <;> rfl
  have hs := sq_sum (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1))
  rw [← hH] at hs
  have h01 : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide
  have hU : ∀ U : Finset (Fin 1), U.Nonempty → U = Finset.univ := by decide
  constructor
  · rintro ⟨U, hne, h⟩
    rw [hU U hne, hs] at h
    exact (h01 _).mp h
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    rw [hs]
    exact (h01 _).mpr h

def detector {K : Type} [Field K] [Algebra (ZMod 2) K] (b c : K) (f g : K →ₗ[ZMod 2] ZMod 2) :
    K →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  LinearMap.pi ![pullRow f b,pullRow f c,pullRow g b,pullRow g c]

def feasible {K : Type} [Field K] [Algebra (ZMod 2) K] (S : Finset K) : Prop :=
  ∃ (b c : K) (f g : K →ₗ[ZMod 2] ZMod 2), ∀ z ∈ S, pencilValue (detector b c f g z⁻¹) = 1

def maximalDetector {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] (S : Finset K) : Prop :=
  (0 : K) ∉ S ∧ feasible S ∧ ∀ z : K, z ≠ 0 → z ∉ S → ¬ feasible (insert z S)

theorem detector_at {K : Type} [Field K] [Algebra (ZMod 2) K] (b c x : K) (f g : K →ₗ[ZMod 2] ZMod 2) :
    pencilValue (detector b c f g x) = pencilValue ![f (x*b), f (x*c),g (x*b),g (x*c)] := by
  change f (b*x) + g (c*x) + f (b*x) * g (c*x) + f (c*x) * g (b*x) =
    f (x*b) + g (x*c) + f (x*b) * g (x*c) + f (x*c) * g (x*b)
  simp only [mul_comm]

theorem row_detector {K : Type} [Field K] [Algebra (ZMod 2) K] (c : K) (f g : K →ₗ[ZMod 2] ZMod 2) :
    detector 1 c f g = rowCoordinates c f g := by
  apply LinearMap.ext
  intro x
  funext i
  fin_cases i <;> simp [detector, rowCoordinates, pullRow]

theorem maximal_local {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    (V : Submodule (ZMod 2) K) (h : V → ZMod 2) (S : Finset K)
    (hm : maximalDetector S) (labels : ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S) :
    ∃ L : V →ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ w, h w = pencilValue (L w) := by
  obtain ⟨h0,⟨b,c,f,g,fit⟩,maxi⟩ := hm
  let D := detector b c f g
  refine ⟨D.comp V.subtype, ?_⟩
  intro w
  change h w = pencilValue (D w.val)
  have equiv : h w = 1 ↔ pencilValue (D w.val) = 1 := by
    constructor
    · intro hw
      simpa [D] using fit _ ((labels w).mp hw)
    · intro hw
      apply (labels w).mpr
      by_contra hn
      have nz : w.val⁻¹ ≠ 0 := by
        intro zero
        have w0 : w.val = 0 := inv_eq_zero.mp zero
        simp [w0,pencilValue] at hw
      apply maxi _ nz hn
      refine ⟨b,c,f,g,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hs
      · simpa only [inv_inv] using hw
      · exact fit z hs
  exact (by decide : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y) _ _ equiv

theorem large_maximal_local {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (L : V →ₗ[ZMod 2] (Fin 4 → ZMod 2)) :
    ∃ S : Finset K, maximalDetector S ∧ 8*S.card = 5 * 2 ^ Module.finrank (ZMod 2) K ∧
      ∀ x : V, pencilValue (L x) = 1 ↔ (x.val)⁻¹ ∈ S := by
  classical
  letI : Finite K := Module.finite_of_finite (ZMod 2)
  letI : Fintype K := Fintype.ofFinite K
  let u (i : Fin 4) : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj i).comp L
  obtain ⟨a,f,g,agree,ind⟩ := lift_four V room (u 0) (u 1) (u 2) (u 3)
  let M := rowCoordinates a f g
  have onto : Function.Surjective M := coordinates_onto a f g ind
  let S := (Finset.univ : Finset K).filter fun z => pencilValue (M z⁻¹) = 1
  have mem (z : K) : z ∈ S ↔ pencilValue (M z⁻¹) = 1 := by simp [S]
  have loc (x : V) : M x.val = L x := by
    obtain ⟨ha,hc⟩ := agree x 0
    obtain ⟨hb,hd⟩ := agree 0 x
    simp only [ZeroMemClass.coe_zero,mul_zero,add_zero,zero_add,map_zero] at ha hb hc hd
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  refine ⟨S,⟨?_,?_,?_⟩,?_,?_⟩
  · rw [mem]; simp [pencilValue]
  · refine ⟨1,a,f,g,?_⟩
    intro z hz
    rw [row_detector]
    exact (mem z).mp hz
  · rintro z _ hno ⟨b,c,f',g',hits⟩
    let R := detector b c f' g'
    apply hno
    rw [mem,pencil_rigidity M R onto]
    · exact hits z (Finset.mem_insert_self z S)
    · intro x hx
      have inS : x⁻¹ ∈ S := (mem _).mpr (by simpa only [inv_inv] using hx)
      simpa only [inv_inv] using hits x⁻¹ (Finset.mem_insert_of_mem inS)
  · let e : {x : K // pencilValue (M x⁻¹) = 1} ≃ {x : K // pencilValue (M x) = 1} :=
      { toFun := fun x => ⟨x.val⁻¹,x.property⟩
        invFun := fun x => ⟨x.val⁻¹,by simpa only [inv_inv] using x.property⟩
        left_inv := fun x => Subtype.ext (inv_inv _)
        right_inv := fun x => Subtype.ext (inv_inv _) }
    have sc : S.card = Nat.card {x : K // pencilValue (M x⁻¹) = 1} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [sc,Nat.card_congr e]
    exact pencil_count M onto
  · intro x
    rw [mem,inv_inv,loc]

def eligible {U : Type} [AddCommGroup U] [Module (ZMod 2) U] (h : U → ZMod 2) : Prop :=
  let polar := fun u v => h (u+v) + h u + h v
  let profiles := Nat.card (Set.range (fun u => polar u))
  let ones := Nat.card {w : U // h w = 1}
  h 0 = 0 ∧ (∀ u v w, polar (u+v) w = polar u w + polar v w) ∧
    (profiles ≤ 4 ∨ (profiles = 16 ∧ 8*ones = 5*2^Module.finrank (ZMod 2) U))

theorem from_local_classification (classify : ∀ (U : Type) [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (h : U → ZMod 2),
    (∃ L : U →ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ x, h x = pencilValue (L x)) ↔ eligible h) :
(
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
    ∀ V : Submodule F K,
    let d := Module.finrank F V
    2*d+4 ≤ k →
    ∀ h : V → F,
    let labels := fun (S : Finset K) => ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S
    let polar := fun (u v : V) => h (u+v) + h u + h v
    let profiles := Nat.card (Set.range (fun u : V => polar u))
    let ones := Nat.card {w : V // h w = 1}
    let admissible := h 0 = 0 ∧
      (∀ u v w : V, polar (u+v) w = polar u w + polar v w) ∧
      (profiles ≤ 4 ∨ (profiles = 16 ∧ 8*ones = 5*2^d))
    ((∃ S : Finset K, maximal basis bit S ∧ labels S) ↔ admissible) ∧
      (admissible → ∃ S : Finset K, maximal basis bit S ∧
        8*S.card = 5*2^k ∧ labels S)
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hb V d room h labels polar profiles ones admissible
  have bridge (S : Finset K) (h0 : (0 : K) ∉ S) : serves basis bit S ↔ feasible S := by
    rw [show serves basis bit S ↔ _ from PEqualNP.Outside.L_meta_29768 K k basis bit hb odd 1 S h0]
    constructor
    · rintro ⟨u,f,hits⟩
      refine ⟨u (0,0),u (0,1),f (0,0),f (0,1),?_⟩
      intro x hx
      rw [detector_at]
      exact (test_iff _).mp (hits x hx)
    · rintro ⟨b,c,f,g,hits⟩
      let u (j : Fin 1 × Fin 2) := (![b,c] : Fin 2 → K) j.2
      let rows (i : Fin 1 × Fin 2) := (![f,g] : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) i.2
      refine ⟨u,rows,?_⟩
      intro x hx
      apply (test_iff _).mpr
      exact (detector_at b c x⁻¹ f g).symm.trans (hits x hx)
  have max_iff (S : Finset K) : maximal basis bit S ↔ maximalDetector S := by
    change (0 ∉ S ∧ _ ∧ _) ↔ (0 ∉ S ∧ _ ∧ _)
    apply and_congr_right
    intro h0
    refine and_congr (bridge S h0) ?_
    apply forall_congr'
    intro z
    apply forall_congr'
    intro nz
    apply forall_congr'
    intro _
    exact not_congr (bridge (insert z S) (by simp [Ne.symm nz,h0]))
  have necessary : (∃ S : Finset K, maximal basis bit S ∧ labels S) → admissible := by
    rintro ⟨S,ms,ls⟩
    exact (classify V h).mp (maximal_local V h S ((max_iff S).mp ms) ls)
  have suff : admissible → ∃ S : Finset K, maximal basis bit S ∧ 8*S.card = 5*2^k ∧ labels S := by
    intro ok
    obtain ⟨L,eq⟩ := (classify V h).mpr ok
    obtain ⟨S,ms,size,tab⟩ := large_maximal_local V room L
    exact ⟨S,(max_iff S).mpr ms,size,fun w => (eq w) ▸ tab w⟩
  refine ⟨⟨necessary,?_⟩,suff⟩
  intro ok
  obtain ⟨S,ms,_,ls⟩ := suff ok
  exact ⟨S,ms,ls⟩

abbrev Four := Fin 4 → ZMod 2

def pairing (x y : Four) : ZMod 2 :=
  x 0*y 3 + x 3*y 0 + x 1*y 2 + x 2*y 1

theorem polar_value : ∀ x y : Four, pencilValue (x+y) + pencilValue x + pencilValue y = pairing x y := by
  decide +kernel

theorem pairing_add (x y z : Four) : pairing (x+y) z = pairing x z + pairing y z := by
  simp only [pairing,Pi.add_apply]
  ring

def dot4 (c x : Four) : ZMod 2 := x 0*c 0 + x 1*c 1 + x 2*c 2 + x 3*c 3

def planeRows (c x : Four) : ZMod 2 × ZMod 2 :=
  let rows (j s t : Fin 4) := (x s + c t * x j, x t + c s * x j)
  if c 0 = 1 then rows 3 1 2 else if c 3 = 1 then rows 0 1 2 else
    if c 1 = 1 then rows 2 0 3 else rows 1 0 3

theorem plane_pair : ∀ c : Four, c ≠ 0 → ∀ x z : Four, dot4 c x = 0 → dot4 c z = 0 →
    pairing x z = (planeRows c x).1 * (planeRows c z).2 + (planeRows c x).2 * (planeRows c z).1 := by
  decide +kernel

theorem pairing_separates : ∀ x y : Four, (∀ z, pairing x z = pairing y z) → x=y := by
  decide +kernel

theorem pencil_eligible {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [FiniteDimensional (ZMod 2) U]
    (L : U →ₗ[ZMod 2] Four) : eligible (fun x => pencilValue (L x)) := by
  classical
  dsimp only [eligible]
  simp only [map_add,polar_value]
  refine ⟨by simp [pencilValue],fun u v w => pairing_add _ _ _,?_⟩
  let p (b : Four) (x : U) := pairing b (L x)
  by_cases surj : Function.Surjective L
  · right
    refine ⟨?_,pencil_count L surj⟩
    change Nat.card (Set.range (p ∘ L)) = 16
    rw [surj.range_comp p,Nat.card_range_of_injective]
    · rw [Nat.card_eq_fintype_card]; decide
    · intro u v eq
      apply pairing_separates u v
      intro z
      obtain ⟨x,rfl⟩ := surj z
      exact congrFun eq x
  · left
    have proper : LinearMap.range L < ⊤ := lt_top_iff_ne_top.mpr
      (fun eq => surj (LinearMap.range_eq_top.mp eq))
    obtain ⟨h,hn,kill⟩ := (LinearMap.range L).exists_le_ker_of_lt_top proper
    let c (i : Fin 4) := h (Pi.basisFun (ZMod 2) (Fin 4) i)
    have expand (y : Four) : h y = dot4 c y := by
      conv_lhs => rw [← (Pi.basisFun (ZMod 2) (Fin 4)).sum_repr y]
      simp only [map_add,map_smul,Pi.basisFun_repr,smul_eq_mul,Fin.sum_univ_four,c,dot4]
    have cn : c ≠ 0 := by
      intro zero
      apply hn
      apply LinearMap.ext
      intro y
      change h y = 0
      rw [expand,zero]
      simp [dot4]
    have vanish (x : U) : dot4 c (L x) = 0 := (expand _).symm.trans (kill ⟨x,rfl⟩)
    let fn (b : ZMod 2 × ZMod 2) (x : U) := b.1 * (planeRows c (L x)).2 + b.2 * (planeRows c (L x)).1
    have incl : Set.range (p ∘ L) ⊆ Set.range fn := by
      rintro _ ⟨x,rfl⟩
      exact ⟨planeRows c (L x),funext (fun z => (plane_pair c cn _ _ (vanish x) (vanish z)).symm)⟩
    change Nat.card (Set.range (p ∘ L)) ≤ 4
    calc
      _ ≤ Nat.card (Set.range fn) := Nat.card_mono (Set.finite_range fn) incl
      _ ≤ Nat.card (ZMod 2 × ZMod 2) := Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := fn))
      _ = 4 := by rw [Nat.card_eq_fintype_card]; decide

variable {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
abbrev Bit := ZMod 2

def cross (h : U → Bit) (x y : U) := h (x+y) + h x + h y
def quadraticTable (h : U → Bit) := h 0 = 0 ∧ ∀ x y z, cross h (x+y) z = cross h x z + cross h y z

def asRow (f : U → Bit) (zero : f 0 = 0) (add : ∀ x y, f (x+y)=f x+f y) : U →ₗ[Bit] Bit where
  toFun := f
  map_add' := add
  map_smul' := by
    intro a x
    have casesBit : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
    rcases casesBit a with rfl | rfl <;> simp [zero]

theorem cross_sym (h : U → Bit) (x y : U) : cross h x y = cross h y x := by
  simp only [cross,add_comm x y]; abel

def polarRow (h : U → Bit) (hq : quadraticTable h) (v : U) : U →ₗ[Bit] Bit :=
  asRow (fun x => cross h x v) (by simp [cross,hq.1,CharTwo.add_self_eq_zero]) (fun x y => hq.2 x y v)

theorem cross_self (h : U → Bit) (zero : h 0 = 0) (x : U) : cross h x x = 0 := by
  have xx : x+x=0 := by rw [← two_smul (ZMod 2),show (2 : ZMod 2)=0 by decide,zero_smul]
  simp [cross,xx,zero,CharTwo.add_self_eq_zero]

def removePair (h : U → Bit) (A B : U →ₗ[Bit] Bit) (x : U) := h x + A x * B x

theorem cross_remove (h : U → Bit) (A B : U →ₗ[Bit] Bit) (x y : U) :
    cross (removePair h A B) x y = cross h x y + (A x * B y + B x * A y) := by
  have id : ∀ a b c d : Bit, (a+c)*(b+d)+a*b+c*d = a*d+b*c := by decide
  simp only [cross,removePair,map_add]
  rw [← id (A x) (B x) (A y) (B y)]
  abel

theorem quadratic_remove (h : U → Bit) (hq : quadraticTable h) (A B : U →ₗ[Bit] Bit) :
    quadraticTable (removePair h A B) := by
  refine ⟨by simp [removePair,hq.1],?_⟩
  intro x y z
  simp only [cross_remove,hq.2,map_add,add_mul]
  abel

theorem zero_cross_row (h : U → Bit) (hq : quadraticTable h) (hh : ∀ x y, cross h x y = 0) :
    ∃ f : U →ₗ[Bit] Bit, ∀ x, h x = f x := by
  refine ⟨asRow h hq.1 (fun x y => ?_),fun _ => rfl⟩
  exact CharTwo.add_eq_zero.mp (by simpa only [cross,add_assoc] using hh x y)

theorem peel_card [Finite U] (h : U → Bit) (hq : quadraticTable h) (u v : U) (uv : cross h u v = 1) :
    let A := polarRow h hq u
    let B := polarRow h hq v
    4 * Nat.card (Set.range (cross (removePair h A B))) ≤ Nat.card (Set.range (cross h)) := by
  classical
  intro A B
  let r := removePair h A B
  have au : A u=0 := cross_self _ hq.1 _
  have av : A v=1 := (cross_sym _ _ _).trans uv
  have bu : B u=1 := uv
  have bv : B v=0 := cross_self _ hq.1 _
  have ua (x : U) : cross h u x = A x := cross_sym _ _ _
  have vb (x : U) : cross h v x = B x := cross_sym _ _ _
  have pr (p : Set.range (cross r)) : p.val u = 0 ∧ p.val v = 0 := by
    obtain ⟨p,⟨x,rfl⟩⟩ := p
    constructor
    · change cross (removePair h A B) x u = 0
      rw [cross_remove,au,bu]
      change A x + _ = 0
      simp [CharTwo.add_self_eq_zero]
    · change cross (removePair h A B) x v = 0
      rw [cross_remove,av,bv]
      change B x + _ = 0
      simp [CharTwo.add_self_eq_zero]
  let encode (t : (Bit × Bit) × Set.range (cross r)) (x : U) := t.2.val x + (t.1.1 * A x + t.1.2 * B x)
  have mem (t : (Bit × Bit) × Set.range (cross r)) : encode t ∈ Set.range (cross h) := by
    rcases t with ⟨⟨s,t⟩,⟨_,⟨x,rfl⟩⟩⟩
    refine ⟨x + (s + B x) • u + (t + A x) • v,funext fun y => ?_⟩
    change cross h (x + (s + B x) • u + (t + A x) • v) y =
      cross (removePair h A B) x y + (s * A y + t * B y)
    rw [hq.2,hq.2,cross_remove]
    have scalar (w : U) (c : Bit) : cross h (c • w) y = c * cross h w y :=
      (polarRow h hq y).map_smul c w
    rw [scalar,scalar,ua,vb]
    ring
  have inj : Function.Injective encode := by
    rintro ⟨⟨s,t⟩,p⟩ ⟨⟨s',t'⟩,p'⟩ eq
    obtain ⟨pu,pv⟩ := pr p
    obtain ⟨qu,qv⟩ := pr p'
    have eu := congrFun eq u
    have ev := congrFun eq v
    simp only [encode,au,av,bu,bv,pu,pv,qu,qv,mul_zero,mul_one,add_zero,zero_add] at eu ev
    subst t'
    subst s'
    congr 1
    apply Subtype.ext
    funext x
    exact add_right_cancel (congrFun eq x)
  have bound := Nat.card_le_card_of_injective (fun t => (⟨encode t,mem t⟩ : Set.range (cross h)))
    (fun _ _ eq => inj (congrArg Subtype.val eq))
  rw [Nat.card_prod,show Nat.card (Bit × Bit)=4 by rw [Nat.card_eq_fintype_card]; decide] at bound
  exact bound

theorem normal_low [Finite U] (h : U → Bit) (hq : quadraticTable h) (small : Nat.card (Set.range (cross h)) ≤ 4) :
    ∃ f A B : U →ₗ[Bit] Bit, ∀ x, h x = f x + A x * B x := by
  classical
  by_cases zero : ∀ x y, cross h x y = 0
  · obtain ⟨f,eq⟩ := zero_cross_row h hq zero
    exact ⟨f,0,0,fun x => by simp [eq x]⟩
  · push Not at zero
    obtain ⟨u,v,nz⟩ := zero
    have uv : cross h u v = 1 := by
      have bit : ∀ b : Bit, b ≠ 0 → b=1 := by decide
      exact bit _ nz
    let A := polarRow h hq u
    let B := polarRow h hq v
    let r := removePair h A B
    have hr := quadratic_remove h hq A B
    have bound : 4 * Nat.card (Set.range (cross r)) ≤ Nat.card (Set.range (cross h)) := peel_card h hq u v uv
    have one : Nat.card (Set.range (cross r)) = 1 := by
      have pos := Nat.card_pos (α := Set.range (cross r))
      omega
    have sub := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨f,eq⟩ := zero_cross_row r hr (fun x y => by
      have e := sub.elim (Set.rangeFactorization (cross r) x) (Set.rangeFactorization (cross r) 0)
      have ey := congrFun (congrArg Subtype.val e) y
      change cross r x y = cross r 0 y at ey
      apply ey.trans
      change r (0+y) + r 0 + r y = 0
      rw [zero_add,show r 0 = 0 from hr.1,add_zero,CharTwo.add_self_eq_zero])
    exact ⟨f,A,B,fun x => by rw [← eq x]; exact (CharTwo.add_cancel_right _ _).symm⟩

theorem normal_high [Finite U] (h : U → Bit) (hq : quadraticTable h) (small : Nat.card (Set.range (cross h)) ≤ 16) :
    ∃ f A B C D : U →ₗ[Bit] Bit, ∀ x, h x = f x + A x * B x + C x * D x := by
  classical
  by_cases zero : ∀ x y, cross h x y = 0
  · obtain ⟨f,eq⟩ := zero_cross_row h hq zero
    exact ⟨f,0,0,0,0,fun x => by simp [eq x]⟩
  · push Not at zero
    obtain ⟨u,v,nz⟩ := zero
    have bit : ∀ b : Bit, b ≠ 0 → b=1 := by decide
    let C := polarRow h hq u
    let D := polarRow h hq v
    let r := removePair h C D
    have bound : 4 * Nat.card (Set.range (cross r)) ≤ Nat.card (Set.range (cross h)) := peel_card h hq u v (bit _ nz)
    obtain ⟨f,A,B,eq⟩ := normal_low r (quadratic_remove h hq C D) (by omega)
    exact ⟨f,A,B,C,D,fun x => by rw [← eq x]; exact (CharTwo.add_cancel_right _ _).symm⟩

theorem realize_low [Finite U] (h : U → Bit) (hq : quadraticTable h) (small : Nat.card (Set.range (cross h)) ≤ 4) :
    ∃ L : U →ₗ[Bit] Four, ∀ x, h x = pencilValue (L x) := by
  obtain ⟨f,A,B,eq⟩ := normal_low h hq small
  refine ⟨LinearMap.pi ![f,A,B,0],fun x => ?_⟩
  change h x = f x + 0 + f x * 0 + A x * B x
  simpa using eq x

def products (x : Four) := x 0 * x 3 + x 1 * x 2

def changeFour (c x : Four) : Four :=
  if c 0 * c 3 = 1 then ![x 0,x 1 + c 2 * x 2,x 2 + c 1 * x 1,x 3]
  else ![x 1,x 0 + c 3 * x 3,x 3 + c 0 * x 0,x 2]

def changeMap (c : Four) : Four →ₗ[Bit] Four where
  toFun := changeFour c
  map_add' := by
    have eq : ∀ c x y : Four, changeFour c (x+y) = changeFour c x + changeFour c y := by decide +kernel
    exact eq c
  map_smul' := by
    have eq : ∀ (c : Four) (a : Bit) (x : Four), changeFour c (a • x) = a • changeFour c x := by decide +kernel
    exact eq c

theorem four_weight : ∀ c : Four, (Finset.univ.filter (fun x => dot4 c x + products x = 1)).card = 10 →
    ∀ x, dot4 c x + products x = pencilValue (changeFour c x) := by decide +kernel

theorem transfer_density {W : Type} [AddCommGroup W] [Module Bit W] [Finite U]
    (L : U →ₗ[Bit] W) (onto : Function.Surjective L) (g : W → Bit)
    (density : 8 * Nat.card {x : U // g (L x) = 1} = 5 * Nat.card U) :
    8 * Nat.card {w : W // g w = 1} = 5 * Nat.card W := by
  have all := fiber_product_card L onto (fun _ => True)
  simp only [Nat.card_subtype_true] at all
  rw [fiber_product_card L onto (fun w => g w = 1),all,← Nat.mul_assoc,← Nat.mul_assoc] at density
  exact Nat.mul_right_cancel (Nat.card_pos (α := LinearMap.ker L)) density

theorem four_onto (h : U → Bit) (M : U →ₗ[Bit] Four) (f : U →ₗ[Bit] Bit)
    (formula : ∀ x, h x = f x + products (M x)) (rank : Nat.card (Set.range (cross h)) = 16) :
    Function.Surjective M := by
  let p (y : Set.range M) (z : U) := pairing y.val (M z)
  have eq : cross h = p ∘ Set.rangeFactorization M := by
    funext x y
    have calcBit : ∀ (x y : Four) (a b : Bit),
      (a+b+products (x+y))+(a+products x)+(b+products y)=pairing x y := by decide +kernel
    simp only [cross,formula,map_add]
    exact calcBit (M x) (M y) (f x) (f y)
  rw [eq,Set.rangeFactorization_surjective.range_comp p] at rank
  have lower : Nat.card Four ≤ Nat.card (Set.range M) := by
    rw [show Nat.card Four=16 by rw [Nat.card_eq_fintype_card]; decide,← rank]
    exact Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := p))
  have onto := (Subtype.val_injective (p := (· ∈ Set.range M))).bijective_of_nat_card_le lower
  intro y
  obtain ⟨⟨_,hy⟩,rfl⟩ := onto.2 y
  exact hy

theorem factor_weight [Finite U] (M : U →ₗ[Bit] Four) (onto : Function.Surjective M) (f : U →ₗ[Bit] Bit)
    (dens : 8 * Nat.card {x : U // f x + products (M x) = 1} = 5 * Nat.card U) :
    ∃ c : Four, (∀ x, f x = dot4 c (M x)) ∧
      (Finset.univ.filter (fun x => dot4 c x + products x = 1)).card = 10 := by
  classical
  have kill (x : U) (zero : M x = 0) : f x = 0 := by
    by_contra nz
    have bit : ∀ a : Bit, a ≠ 0 → a = 1 := by decide
    have fx := bit _ nz
    let J := M.prod f
    have joint : Function.Surjective J := by
      rintro ⟨y,t⟩
      obtain ⟨u,hu⟩ := onto y
      refine ⟨u + (t+f u) • x,?_⟩
      apply Prod.ext
      · change M (u+_) = y
        rw [map_add,map_smul,hu,zero,smul_zero,add_zero]
      · change f (u+_) = t
        rw [map_add,map_smul,fx,smul_eq_mul,mul_one,add_comm t,CharTwo.add_cancel_left]
    have bad := transfer_density J joint (fun y => y.2 + products y.1) dens
    have positives : Nat.card {y : Four × Bit // y.2 + products y.1 = 1} = 16 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    have total : Nat.card (Four × Bit) = 32 := by rw [Nat.card_eq_fintype_card]; decide
    rw [positives,total] at bad
    omega
  obtain ⟨sectionMap,hs⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right : Function.RightInverse sectionMap M := LinearMap.ext_iff.mp hs
  let ell := f.comp sectionMap
  let c (i : Fin 4) := ell (Pi.basisFun Bit (Fin 4) i)
  have expand (y : Four) : ell y = dot4 c y := by
    conv_lhs => rw [← (Pi.basisFun Bit (Fin 4)).sum_repr y]
    simp only [map_add,map_smul,Pi.basisFun_repr,smul_eq_mul,Fin.sum_univ_four,c,dot4]
  have eq (x : U) : f x = dot4 c (M x) := by
    have k := kill (x - sectionMap (M x)) (by rw [map_sub,right,sub_self])
    rw [map_sub,sub_eq_zero] at k
    exact k.trans (expand _)
  refine ⟨c,eq,?_⟩
  simp only [eq] at dens
  have result := transfer_density M onto (fun x => dot4 c x + products x) dens
  rw [show Nat.card Four = 16 by rw [Nat.card_eq_fintype_card]; decide] at result
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at result
  omega

theorem realize_high [FiniteDimensional Bit U] (h : U → Bit) (hq : quadraticTable h)
    (rank : Nat.card (Set.range (cross h)) = 16)
    (size : 8 * Nat.card {x : U // h x = 1} = 5 * 2 ^ Module.finrank Bit U) :
    ∃ L : U →ₗ[Bit] Four, ∀ x, h x = pencilValue (L x) := by
  letI : Finite U := Module.finite_of_finite (ZMod 2)
  obtain ⟨f,A,B,C,D,eq⟩ := normal_high h hq rank.le
  let M : U →ₗ[Bit] Four := LinearMap.pi ![A,C,D,B]
  have formula (x : U) : h x = f x + products (M x) := by
    change h x = f x + (A x * B x + C x * D x)
    rw [eq,add_assoc]
  have onto := four_onto h M f formula rank
  have all : Nat.card U = 2 ^ Module.finrank Bit U := by
    rw [Module.natCard_eq_pow_finrank (K := Bit),show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]]
  rw [← all] at size
  simp only [formula] at size
  obtain ⟨c,lin,num⟩ := factor_weight M onto f size
  refine ⟨(changeMap c).comp M,fun x => ?_⟩
  rw [formula,lin]
  exact four_weight c num (M x)

theorem classify (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (h : V → ZMod 2) :
    (∃ L : V →ₗ[ZMod 2] (Fin 4 → ZMod 2), ∀ x, h x = pencilValue (L x)) ↔ eligible h := by
  constructor
  · rintro ⟨L,eq⟩
    rw [show h = _ from funext eq]
    exact pencil_eligible L
  · rintro ⟨zero,add,small | ⟨rank,size⟩⟩
    · letI : Finite V := Module.finite_of_finite (ZMod 2)
      exact realize_low h ⟨zero,add⟩ small
    · exact realize_high h ⟨zero,add⟩ rank size

theorem char60331 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
    ∀ V : Submodule F K,
    let d := Module.finrank F V
    2*d+4 ≤ k →
    ∀ h : V → F,
    let labels := fun (S : Finset K) => ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S
    let polar := fun (u v : V) => h (u+v) + h u + h v
    let profiles := Nat.card (Set.range (fun u : V => polar u))
    let ones := Nat.card {w : V // h w = 1}
    let admissible := h 0 = 0 ∧
      (∀ u v w : V, polar (u+v) w = polar u w + polar v w) ∧
      (profiles ≤ 4 ∨ (profiles = 16 ∧ 8*ones = 5*2^d))
    ((∃ S : Finset K, maximal basis bit S ∧ labels S) ↔ admissible) ∧
      (admissible → ∃ S : Finset K, maximal basis bit S ∧
        8*S.card = 5*2^k ∧ labels S)) :=
  from_local_classification classify

abbrev Pull (h : U → Bit) : Prop := ∃ L : U →ₗ[Bit] Four, ∀ x, h x = pencilValue (L x)

abbrev LocalPull (h : U → Bit) : Prop := ∀ ι : Four →ₗ[Bit] U, Pull (fun y => h (ι y))

def qform (y : Four) : Bit := y 0 * y 1 + y 2 * y 3

theorem bit_cases (t : Bit) : t = 0 ∨ t = 1 := by
  revert t; decide

theorem bit_one_of_ne (t : Bit) (ht : t ≠ 0) : t = 1 := by
  rcases bit_cases t with rfl | rfl
  · exact absurd rfl ht
  · rfl

theorem vec_add_self (w : U) : w + w = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

theorem add_add_self (a b : U) : a + b + b = a := by
  rw [add_assoc, vec_add_self, add_zero]

theorem h_add (h : U → Bit) (x y : U) : h (x + y) = h x + h y + cross h x y := by
  unfold cross
  generalize h (x + y) = a
  generalize h x = b
  generalize h y = c
  revert a b c
  decide

theorem h_smul (h : U → Bit) (zero : h 0 = 0) (t : Bit) (x : U) : h (t • x) = t * h x := by
  rcases bit_cases t with rfl | rfl
  · simp [zero]
  · simp

theorem polarRow_apply (h : U → Bit) (hq : quadraticTable h) (v x : U) :
    polarRow h hq v x = cross h x v := rfl

theorem cr_add_left (h : U → Bit) (hq : quadraticTable h) (x y z : U) :
    cross h (x + y) z = cross h x z + cross h y z := hq.2 x y z

theorem cr_add_right (h : U → Bit) (hq : quadraticTable h) (x y z : U) :
    cross h x (y + z) = cross h x y + cross h x z := by
  rw [cross_sym, hq.2, cross_sym h y x, cross_sym h z x]

theorem cr_smul_left (h : U → Bit) (hq : quadraticTable h) (t : Bit) (x z : U) :
    cross h (t • x) z = t * cross h x z := by
  have e := (polarRow h hq z).map_smul t x
  rw [polarRow_apply, polarRow_apply, smul_eq_mul] at e
  exact e

theorem cr_smul_right (h : U → Bit) (hq : quadraticTable h) (t : Bit) (x z : U) :
    cross h x (t • z) = t * cross h x z := by
  rw [cross_sym, cr_smul_left h hq, cross_sym]

theorem cr_zero_right (h : U → Bit) (hq : quadraticTable h) (x : U) : cross h x 0 = 0 := by
  have e := cr_smul_right h hq 0 x x
  rwa [zero_smul, zero_mul] at e

noncomputable def comb4 (a b c d : U) : Four →ₗ[Bit] U := Fintype.linearCombination Bit ![a, b, c, d]

theorem comb4_apply (a b c d : U) (y : Four) :
    comb4 a b c d y = y 0 • a + y 1 • b + y 2 • c + y 3 • d := by
  simp [comb4, Fintype.linearCombination_apply, Fin.sum_univ_four]

theorem cr_comb_left (h : U → Bit) (hq : quadraticTable h) (a b c d : U) (y : Four) (v : U) :
    cross h (comb4 a b c d y) v = y 0 * cross h a v + y 1 * cross h b v +
      y 2 * cross h c v + y 3 * cross h d v := by
  rw [comb4_apply]
  simp only [cr_add_left h hq, cr_smul_left h hq]

theorem cr_comb_right (h : U → Bit) (hq : quadraticTable h) (a b c d : U) (y : Four) (v : U) :
    cross h v (comb4 a b c d y) = y 0 * cross h v a + y 1 * cross h v b +
      y 2 * cross h v c + y 3 * cross h v d := by
  rw [comb4_apply]
  simp only [cr_add_right h hq, cr_smul_right h hq]

theorem bit_cancel (a b : Bit) : a + (b + a) = b := by
  revert a b; decide

theorem vec_cancel (a b : U) : a + (a + b) = b := by
  rw [← add_assoc, vec_add_self, zero_add]

abbrev Frame (h : U → Bit) (p1 q1 p2 q2 : U) : Prop :=
  cross h p1 q1 = 1 ∧ cross h p2 q2 = 1 ∧ cross h p1 p2 = 0 ∧ cross h p1 q2 = 0 ∧
    cross h q1 p2 = 0 ∧ cross h q1 q2 = 0

def frameRead (h : U → Bit) (hq : quadraticTable h) (p1 q1 p2 q2 : U) : U →ₗ[Bit] Four :=
  LinearMap.pi ![polarRow h hq q1, polarRow h hq p1, polarRow h hq q2, polarRow h hq p2]

theorem frameRead_apply (h : U → Bit) (hq : quadraticTable h) (p1 q1 p2 q2 x : U) (i : Fin 4) :
    frameRead h hq p1 q1 p2 q2 x i = ![cross h x q1, cross h x p1, cross h x q2, cross h x p2] i := by
  fin_cases i <;> rfl

theorem frameRead_zero (h : U → Bit) (hq : quadraticTable h) (p1 q1 p2 q2 z : U)
    (hz : frameRead h hq p1 q1 p2 q2 z = 0) :
    cross h z q1 = 0 ∧ cross h z p1 = 0 ∧ cross h z q2 = 0 ∧ cross h z p2 = 0 := by
  have e0 := frameRead_apply h hq p1 q1 p2 q2 z 0
  have e1 := frameRead_apply h hq p1 q1 p2 q2 z 1
  have e2 := frameRead_apply h hq p1 q1 p2 q2 z 2
  have e3 := frameRead_apply h hq p1 q1 p2 q2 z 3
  rw [hz] at e0 e1 e2 e3
  simp at e0 e1 e2 e3
  exact ⟨e0.symm, e1.symm, e2.symm, e3.symm⟩

theorem frame_read_comb (h : U → Bit) (hq : quadraticTable h) (p1 q1 p2 q2 : U)
    (fr : Frame h p1 q1 p2 q2) (y : Four) :
    frameRead h hq p1 q1 p2 q2 (comb4 p1 q1 p2 q2 y) = y := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fr
  have s1 : cross h q1 p1 = 1 := (cross_sym h q1 p1).trans a1
  have s2 : cross h q2 p2 = 1 := (cross_sym h q2 p2).trans a2
  have s3 : cross h p2 p1 = 0 := (cross_sym h p2 p1).trans a3
  have s4 : cross h q2 p1 = 0 := (cross_sym h q2 p1).trans a4
  have s5 : cross h p2 q1 = 0 := (cross_sym h p2 q1).trans a5
  have s6 : cross h q2 q1 = 0 := (cross_sym h q2 q1).trans a6
  have z1 := cross_self h hq.1 p1
  have z2 := cross_self h hq.1 q1
  have z3 := cross_self h hq.1 p2
  have z4 := cross_self h hq.1 q2
  funext i
  rw [frameRead_apply]
  fin_cases i <;>
  · simp only [cr_comb_left h hq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      a1, a2, a3, a4, a5, a6, s1, s2, s3, s4, s5, s6, z1, z2, z3, z4]
    ring

theorem qform_not_pull : ¬ Pull qform := by
  rintro ⟨L, hL⟩
  have rad : ∀ y : Four, (∀ z : Four, qform (y + z) + qform y + qform z = 0) → y = 0 := by
    decide +kernel
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    apply rad
    intro z
    rw [hL, hL, hL, map_add, hy, zero_add]
    have p0 : pencilValue 0 = 0 := by decide
    rw [p0, add_zero, CharTwo.add_self_eq_zero]
  have bij : Function.Bijective L := inj.bijective_of_finite
  have six : Nat.card {y : Four // qform y = 1} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have ten : Nat.card {w : Four // pencilValue w = 1} = 10 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have same : Nat.card {y : Four // qform y = 1} = Nat.card {w : Four // pencilValue w = 1} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquiv (Equiv.ofBijective L bij) (fun y => by rw [hL]; rfl)
  omega

theorem pencil_zero : pencilValue 0 = 0 := by decide

theorem quadratic_of_local (h : U → Bit) (loc : LocalPull h) : quadraticTable h := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL⟩ := loc 0
    have e : h ((0 : Four →ₗ[Bit] U) 0) = pencilValue (L 0) := hL 0
    simp only [LinearMap.zero_apply, map_zero] at e
    rw [e, pencil_zero]
  · intro x y z
    obtain ⟨L, hL⟩ := loc (comb4 x y z 0)
    have hL' : ∀ t, h (comb4 x y z 0 t) = pencilValue (L t) := hL
    have cr : ∀ a b : Four, cross h (comb4 x y z 0 a) (comb4 x y z 0 b) =
        pairing (L a) (L b) := by
      intro a b
      unfold cross
      rw [← map_add, hL', hL', hL', map_add, polar_value]
    have ex : comb4 x y z 0 ![1, 0, 0, 0] = x := by
      rw [comb4_apply]; simp
    have ey : comb4 x y z 0 ![0, 1, 0, 0] = y := by
      rw [comb4_apply]; simp
    have ez : comb4 x y z 0 ![0, 0, 1, 0] = z := by
      rw [comb4_apply]; simp
    have k1 := cr (![1, 0, 0, 0] + ![0, 1, 0, 0]) ![0, 0, 1, 0]
    have k2 := cr ![1, 0, 0, 0] ![0, 0, 1, 0]
    have k3 := cr ![0, 1, 0, 0] ![0, 0, 1, 0]
    rw [map_add, ex, ey, ez] at k1
    rw [ex, ez] at k2
    rw [ey, ez] at k3
    rw [k1, k2, k3, map_add, pairing_add]

theorem no_frame_pull (h : U → Bit) (hq : quadraticTable h)
    (nf : ∀ p1 q1 p2 q2 : U, ¬ Frame h p1 q1 p2 q2) : Pull h := by
  by_cases hB : ∀ x y, cross h x y = 0
  · have add : ∀ x y, h (x + y) = h x + h y := fun x y => by rw [h_add h x y, hB, add_zero]
    refine ⟨LinearMap.pi ![asRow h hq.1 add, 0, 0, 0], fun x => ?_⟩
    simp only [pencilValue, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      LinearMap.zero_apply]
    change h x = h x + 0 + h x * 0 + 0 * 0
    ring
  · push Not at hB
    obtain ⟨u, v, huv⟩ := hB
    have uv : cross h u v = 1 := bit_one_of_ne _ huv
    have vu : cross h v u = 1 := (cross_sym h v u).trans uv
    have uu := cross_self h hq.1 u
    have vv := cross_self h hq.1 v
    let α := polarRow h hq v
    let β := polarRow h hq u
    have αe : ∀ x, α x = cross h x v := fun x => rfl
    have βe : ∀ x, β x = cross h x u := fun x => rfl
    let zm : U → U := fun x => x + (α x • u + β x • v)
    have zα : ∀ x, α (zm x) = 0 := by
      intro x
      simp only [zm, αe, βe]
      rw [cr_add_left h hq, cr_add_left h hq, cr_smul_left h hq, cr_smul_left h hq, uv, vv,
        mul_one, mul_zero, add_zero, CharTwo.add_self_eq_zero]
    have zβ : ∀ x, β (zm x) = 0 := by
      intro x
      simp only [zm, αe, βe]
      rw [cr_add_left h hq, cr_add_left h hq, cr_smul_left h hq, cr_smul_left h hq, vu, uu,
        mul_one, mul_zero, zero_add, CharTwo.add_self_eq_zero]
    have flat : ∀ x y, α x = 0 → β x = 0 → α y = 0 → β y = 0 → cross h x y = 0 := by
      intro x y ax bx ay b_y
      by_contra ne
      apply nf u v x y
      have xu : cross h u x = 0 := (cross_sym h u x).trans bx
      have yu : cross h u y = 0 := (cross_sym h u y).trans b_y
      have xv : cross h v x = 0 := (cross_sym h v x).trans ax
      have yv : cross h v y = 0 := (cross_sym h v y).trans ay
      exact ⟨uv, bit_one_of_ne _ ne, xu, yu, xv, yv⟩
    have zadd : ∀ x y, zm (x + y) = zm x + zm y := by
      intro x y
      simp only [zm, map_add, add_smul]
      abel
    let ℓ : U → Bit := fun x => h (zm x) + α x * h u + β x * h v
    have ℓ0 : ℓ 0 = 0 := by
      simp only [ℓ, zm, map_zero, zero_smul, add_zero, hq.1, zero_mul]
    have ℓadd : ∀ x y, ℓ (x + y) = ℓ x + ℓ y := by
      intro x y
      simp only [ℓ]
      rw [zadd, h_add h (zm x) (zm y), flat _ _ (zα x) (zβ x) (zα y) (zβ y), map_add, map_add]
      ring
    have split : ∀ x, h x = ℓ x + α x * β x := by
      intro x
      have hx : zm x + (α x • u + β x • v) = x := add_add_self x _
      have c0 : cross h (zm x) (α x • u + β x • v) = 0 := by
        rw [cr_add_right h hq, cr_smul_right h hq, cr_smul_right h hq]
        have e1 : cross h (zm x) u = 0 := zβ x
        have e2 : cross h (zm x) v = 0 := zα x
        rw [e1, e2, mul_zero, mul_zero, add_zero]
      have c1 : h (α x • u + β x • v) = α x * h u + β x * h v + α x * β x := by
        rw [h_add h, h_smul h hq.1, h_smul h hq.1, cr_smul_left h hq, cr_smul_right h hq, uv]
        ring
      calc h x = h (zm x + (α x • u + β x • v)) := by rw [hx]
        _ = ℓ x + α x * β x := by
          rw [h_add h, c0, c1]
          simp only [ℓ]
          ring
    refine ⟨LinearMap.pi ![asRow ℓ ℓ0 ℓadd, α, β, 0], fun x => ?_⟩
    simp only [pencilValue, LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      LinearMap.zero_apply]
    change h x = ℓ x + 0 + ℓ x * 0 + α x * β x
    rw [split]
    ring

theorem frame_pull (h : U → Bit) (loc : LocalPull h) (p1 q1 p2 q2 : U)
    (fr : Frame h p1 q1 p2 q2) : Pull h := by
  have hq := quadratic_of_local h loc
  let ι := comb4 p1 q1 p2 q2
  let M := frameRead h hq p1 q1 p2 q2
  have Mι : ∀ y, M (ι y) = y := frame_read_comb h hq p1 q1 p2 q2 fr

  have perp : ∀ z, M z = 0 → ∀ y, cross h (ι y) z = 0 := by
    intro z hz y
    obtain ⟨e0, e1, e2, e3⟩ := frameRead_zero h hq p1 q1 p2 q2 z hz
    rw [cr_comb_left h hq, cross_sym h p1 z, cross_sym h q1 z, cross_sym h p2 z,
      cross_sym h q2 z, e0, e1, e2, e3]
    ring
  by_cases bad : ∃ z, M z = 0 ∧ h z = 1
  · exfalso
    obtain ⟨z, hz, hz1⟩ := bad
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := fr

    have crq : ∀ y y' : Four, cross h (ι y) (ι y') =
        qform (y + y') + qform y + qform y' := by
      intro y y'
      have s1 : cross h q1 p1 = 1 := (cross_sym h q1 p1).trans a1
      have s2 : cross h q2 p2 = 1 := (cross_sym h q2 p2).trans a2
      have s3 : cross h p2 p1 = 0 := (cross_sym h p2 p1).trans a3
      have s4 : cross h q2 p1 = 0 := (cross_sym h q2 p1).trans a4
      have s5 : cross h p2 q1 = 0 := (cross_sym h p2 q1).trans a5
      have s6 : cross h q2 q1 = 0 := (cross_sym h q2 q1).trans a6
      have z1 := cross_self h hq.1 p1
      have z2 := cross_self h hq.1 q1
      have z3 := cross_self h hq.1 p2
      have z4 := cross_self h hq.1 q2
      show cross h (comb4 p1 q1 p2 q2 y) (comb4 p1 q1 p2 q2 y') = _
      rw [cr_comb_left h hq]
      simp only [cr_comb_right h hq,
        a1, a2, a3, a4, a5, a6, s1, s2, s3, s4, s5, s6, z1, z2, z3, z4, qform, Pi.add_apply]
      generalize y 0 = b0
      generalize y 1 = b1
      generalize y 2 = b2
      generalize y 3 = b3
      generalize y' 0 = c0
      generalize y' 1 = c1
      generalize y' 2 = c2
      generalize y' 3 = c3
      revert b0 b1 b2 b3 c0 c1 c2 c3
      decide
    let μ : Four → Bit := fun y => h (ι y) + qform y
    have μ0 : μ 0 = 0 := by
      simp only [μ, map_zero, hq.1, qform, Pi.zero_apply, mul_zero, add_zero]
    have μadd : ∀ y y', μ (y + y') = μ y + μ y' := by
      intro y y'
      simp only [μ]
      rw [map_add, h_add h, crq]
      generalize h (ι y) = a
      generalize h (ι y') = b
      generalize qform y = c
      generalize qform y' = d
      generalize qform (y + y') = e
      revert a b c d e
      decide
    let μL : Four →ₗ[Bit] Bit := asRow μ μ0 μadd
    let ι2 : Four →ₗ[Bit] U := ι + μL.smulRight z
    obtain ⟨L, hL⟩ := loc ι2
    apply qform_not_pull
    refine ⟨L, fun y => ?_⟩
    have e : h (ι2 y) = pencilValue (L y) := hL y
    have val : h (ι2 y) = qform y := by
      change h (ι y + μ y • z) = qform y
      rw [h_add h, h_smul h hq.1, hz1, cr_smul_right h hq, perp z hz y, mul_zero, add_zero,
        mul_one]
      simp only [μ]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← val]
    exact e
  · push Not at bad
    have kill : ∀ z, M z = 0 → h z = 0 := by
      intro z hz
      rcases bit_cases (h z) with e | e
      · exact e
      · exact absurd e (bad z hz)
    obtain ⟨L, hL⟩ := loc ι
    have hL' : ∀ t, h (ι t) = pencilValue (L t) := hL
    refine ⟨L ∘ₗ M, fun x => ?_⟩
    let z := x + ι (M x)
    have hz : M z = 0 := by
      simp only [z, map_add, Mι, vec_add_self]
    have back : ι (M x) + z = x := by
      simp only [z]
      rw [add_comm x, vec_cancel]
    calc h x = h (ι (M x) + z) := by rw [back]
      _ = h (ι (M x)) := by rw [h_add h, kill z hz, perp z hz, add_zero, add_zero]
      _ = pencilValue ((L ∘ₗ M) x) := hL' (M x)

theorem local_to_pull (h : U → Bit) (loc : LocalPull h) : Pull h := by
  by_cases fr : ∃ p1 q1 p2 q2 : U, Frame h p1 q1 p2 q2
  · obtain ⟨p1, q1, p2, q2, f⟩ := fr
    exact frame_pull h loc p1 q1 p2 q2 f
  · push Not at fr
    exact no_frame_pull h (quadratic_of_local h loc) fr

def qpolar (a b : Four) : Bit := a 0 * b 1 + a 1 * b 0 + a 2 * b 3 + a 3 * b 2

theorem qform_polar (a b : Four) : qform (a + b) + qform a + qform b = qpolar a b := by
  simp only [qform, qpolar, Pi.add_apply]
  generalize a 0 = a0
  generalize a 1 = a1
  generalize a 2 = a2
  generalize a 3 = a3
  generalize b 0 = b0
  generalize b 1 = b1
  generalize b 2 = b2
  generalize b 3 = b3
  revert a0 a1 a2 a3 b0 b1 b2 b3
  decide

theorem low_pull [FiniteDimensional Bit U] (M : U →ₗ[Bit] Four) (dim : Module.finrank Bit U ≤ 3) :
    Pull (fun x => qform (M x)) := by
  have cr : ∀ x y, cross (fun x => qform (M x)) x y = qpolar (M x) (M y) := by
    intro x y
    simp only [cross, map_add, qform_polar]
  have hq : quadraticTable (fun x => qform (M x)) := by
    refine ⟨by simp [qform], fun x y z => ?_⟩
    rw [cr, cr, cr, map_add]
    simp only [qpolar, Pi.add_apply]
    ring
  by_cases fr : ∃ p1 q1 p2 q2 : U, Frame (fun x => qform (M x)) p1 q1 p2 q2
  · exfalso
    obtain ⟨p1, q1, p2, q2, f⟩ := fr
    have inj : Function.Injective (comb4 p1 q1 p2 q2) := by
      intro a b e
      have := congrArg (frameRead _ hq p1 q1 p2 q2) e
      rwa [frame_read_comb _ hq p1 q1 p2 q2 f, frame_read_comb _ hq p1 q1 p2 q2 f] at this
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_fin_fun] at le
    omega
  · push Not at fr
    exact no_frame_pull _ hq fr

end PEqualNP.Outside.L_meta_60332

theorem PEqualNP.Outside.L_meta_60332 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
  k % 2 = 1 →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
    ∀ V : Submodule F K,
    let d := Module.finrank F V
    2*d+4 ≤ k →
    let realizes := fun (W : Submodule F K) (h : K → F) =>
      ∃ S : Finset K, maximal basis bit S ∧
        ∀ w ∈ W, h w = 1 ↔ w⁻¹ ∈ S
    (∀ h : K → F, realizes V h ↔
      ∀ W : Submodule F K, W ≤ V → Module.finrank F W ≤ 4 → realizes W h) ∧
    (4 ≤ d → ∃ h : K → F, ¬ realizes V h ∧
      ∀ W : Submodule F K, W ≤ V → Module.finrank F W ≤ 3 → realizes W h)) := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal odd basis bit hb V d room realizes
  have room' : 2 * Module.finrank F V + 4 ≤ k := room
  have F1 : ∀ W : Submodule F K, 2 * Module.finrank F W + 4 ≤ k → ∀ h : K → F,
      (realizes W h ↔ PEqualNP.Outside.L_meta_60332.Pull (fun w : W => h w)) := by
    intro W hW h
    have key := (PEqualNP.Outside.L_meta_60332.char60331 K odd basis bit hb W hW
      (fun w : W => h w)).1
    have cl := PEqualNP.Outside.L_meta_60332.classify W (fun w : W => h w)
    constructor
    · rintro ⟨S, hS, hl⟩
      exact cl.mpr (key.mp ⟨S, hS, fun w => hl w.1 w.2⟩)
    · intro p
      obtain ⟨S, hS, hl⟩ := key.mpr (cl.mp p)
      exact ⟨S, hS, fun w hw => hl ⟨w, hw⟩⟩
  refine ⟨fun h => ⟨fun hV W hWV _ => ?_, fun hloc => ?_⟩, fun hd => ?_⟩
  · obtain ⟨S, hS, hl⟩ := hV
    exact ⟨S, hS, fun w hw => hl w (hWV hw)⟩
  · apply (F1 V room h).mpr
    refine PEqualNP.Outside.L_meta_60332.local_to_pull _ (fun ι => ?_)
    let W : Submodule F K := Submodule.map V.subtype (LinearMap.range ι)
    have hWV : W ≤ V := Submodule.map_subtype_le V _
    have dimW : Module.finrank F W ≤ 4 := by
      have a := Submodule.finrank_map_le V.subtype (LinearMap.range ι)
      have b := LinearMap.finrank_range_le ι
      rw [Module.finrank_fin_fun] at b
      exact a.trans b
    have roomW : 2 * Module.finrank F W + 4 ≤ k := by
      have := Submodule.finrank_mono hWV
      omega
    obtain ⟨L, hL⟩ := (F1 W roomW h).mp (hloc W hWV dimW)
    let ψ : PEqualNP.Outside.L_meta_60332.Four →ₗ[ZMod 2] W :=
      LinearMap.codRestrict W (V.subtype ∘ₗ ι)
        (fun y => ⟨ι y, LinearMap.mem_range_self ι y, rfl⟩)
    exact ⟨L ∘ₗ ψ, fun y => hL (ψ y)⟩
  · classical
    have hd' : 4 ≤ Module.finrank F V := hd
    let b := Module.finBasis F V
    let s0 : PEqualNP.Outside.L_meta_60332.Four →ₗ[ZMod 2] V :=
      Fintype.linearCombination (ZMod 2) (fun i : Fin 4 => b (Fin.castLE hd' i))
    have s0inj : Function.Injective s0 :=
      (b.linearIndependent.comp _ (Fin.castLE_injective hd')).fintypeLinearCombination_injective
    obtain ⟨pr, hpr⟩ := LinearMap.exists_leftInverse_of_injective s0 (LinearMap.ker_eq_bot.mpr s0inj)
    have hπs : ∀ y, pr (s0 y) = y := fun y => LinearMap.congr_fun hpr y
    let h : K → F := fun w =>
      if hw : w ∈ V then PEqualNP.Outside.L_meta_60332.qform (pr ⟨w, hw⟩) else 0
    have hV : ∀ v : V, h v = PEqualNP.Outside.L_meta_60332.qform (pr v) := by
      intro v
      simp [h]
    refine ⟨h, ?_, ?_⟩
    · intro r
      obtain ⟨L, hL⟩ := (F1 V room h).mp r
      apply PEqualNP.Outside.L_meta_60332.qform_not_pull
      refine ⟨L ∘ₗ s0, fun y => ?_⟩
      calc PEqualNP.Outside.L_meta_60332.qform y
          = PEqualNP.Outside.L_meta_60332.qform (pr (s0 y)) := by rw [hπs]
        _ = h (s0 y) := (hV (s0 y)).symm
        _ = _ := hL (s0 y)
    · intro W hWV dimW
      have roomW : 2 * Module.finrank F W + 4 ≤ k := by
        have := Submodule.finrank_mono hWV
        omega
      apply (F1 W roomW h).mpr
      obtain ⟨L, hL⟩ :=
        PEqualNP.Outside.L_meta_60332.low_pull (pr ∘ₗ Submodule.inclusion hWV) dimW
      exact ⟨L, fun w => (hV (Submodule.inclusion hWV w)).trans (hL w)⟩
