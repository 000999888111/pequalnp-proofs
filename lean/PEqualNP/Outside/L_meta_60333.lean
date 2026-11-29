import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60333

-- Extension and quadratic normal forms adapted from df6eb56f2d6259a8ea6f67aa8d83a32fba96c3d7
-- lean/PEqualNP/Outside/L_meta_60331.lean.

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

section QuadraticNormalForms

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

end QuadraticNormalForms

abbrev Col (r : ℕ) := Fin r → ZMod 2

def localValue (x : Col 4) : ZMod 2 := x 0 + x 3 + x 0 * x 3 + x 1 * x 2

def Primitive {U : Type*} [AddCommGroup U] (h : U → ZMod 2) : Prop :=
  ∀ t, (∀ x, h (x + t) = h x) → t = 0

def Good {r : ℕ} (h : Col r → ZMod 2) : Prop :=
  Primitive h ∧ ∃ L : Col r →ₗ[ZMod 2] Col 4, h = localValue ∘ L

private abbrev SmallPairs (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
private abbrev SmallCoeffs (r : ℕ) := Col r × (SmallPairs r → ZMod 2)

private def smallEval {r : ℕ} (c : SmallCoeffs r) (x : Col r) : ZMod 2 :=
  (∑ i, c.1 i * x i) + ∑ p : SmallPairs r, c.2 p * (x p.val.1 * x p.val.2)

private def smallPolar {r : ℕ} (b : SmallPairs r → ZMod 2) (x y : Col r) : ZMod 2 :=
  ∑ p : SmallPairs r, b p * (x p.val.1 * y p.val.2 + y p.val.1 * x p.val.2)

private theorem small_cross_add {r : ℕ} (f g : Col r → ZMod 2) (x y : Col r) :
    cross (f + g) x y = cross f x y + cross g x y := by
  simp only [cross, Pi.add_apply]
  abel

private theorem small_cross_sum {r : ℕ} {I : Type*} (S : Finset I)
    (f : I → Col r → ZMod 2) (x y : Col r) :
    cross (∑ i ∈ S, f i) x y = ∑ i ∈ S, cross (f i) x y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cross]
  | @insert a S ha ih => rw [Finset.sum_insert ha, small_cross_add, ih, Finset.sum_insert ha]

private theorem small_eval_cross {r : ℕ} (c : SmallCoeffs r) (x y : Col r) :
    cross (smallEval c) x y = smallPolar c.2 x y := by
  have lin : ∀ (a b d : ZMod 2), a * (b + d) + a*b + a*d = 0 := by decide
  have quad : ∀ (a b d e f : ZMod 2),
      a*((b+e)*(d+f)) + a*(b*d) + a*(e*f) = a*(b*f+e*d) := by decide +kernel
  have h : smallEval c = (∑ i, fun z : Col r => c.1 i * z i) +
      ∑ p : SmallPairs r, fun z : Col r => c.2 p * (z p.val.1 * z p.val.2) := by
    funext z
    simp [smallEval, Finset.sum_apply]
  rw [h, small_cross_add, small_cross_sum, small_cross_sum]
  simp [cross, smallPolar, lin, quad, Pi.add_apply]

private theorem small_eval_quadratic {r : ℕ} (c : SmallCoeffs r) :
    quadraticTable (smallEval c) := by
  refine ⟨by simp [smallEval], ?_⟩
  intro x y z
  simp only [small_eval_cross, smallPolar, Pi.add_apply, add_mul, mul_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  abel

private noncomputable abbrev smallBasis (r : ℕ) := Pi.basisFun (ZMod 2) (Fin r)
private abbrev smallUnit {r : ℕ} (i : Fin r) : Col r := Pi.single i 1

private theorem small_basis_apply {r : ℕ} (i : Fin r) : smallBasis r i = smallUnit i :=
  Pi.basisFun_apply (R := ZMod 2) (η := Fin r) i

private theorem small_unit_apply {r : ℕ} (i j : Fin r) :
    smallUnit i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [smallUnit, Pi.single_apply, h, Ne.symm]

private theorem small_eval_unit {r : ℕ} (c : SmallCoeffs r) (i : Fin r) :
    smallEval c (smallUnit i) = c.1 i := by
  rw [smallEval, Finset.sum_eq_single i]
  · simp only [small_unit_apply, if_pos rfl, mul_one]
    suffices h : (∑ p : SmallPairs r,
        c.2 p * ((if i = p.val.1 then 1 else 0) * (if i = p.val.2 then 1 else 0))) = 0 by
      rw [h, add_zero]
      simp
    apply Finset.sum_eq_zero
    intro p _
    by_cases hi : i = p.val.1
    · have hj : i ≠ p.val.2 := fun e => (ne_of_lt p.property) (hi.symm.trans e)
      simp [hi, hj, ne_of_lt p.property]
    · simp [hi]
  · intro j _ hj
    simp [small_unit_apply, Ne.symm hj]
  · simp

private theorem small_polar_unit {r : ℕ} (b : SmallPairs r → ZMod 2) (p : SmallPairs r) :
    smallPolar b (smallUnit p.val.1) (smallUnit p.val.2) = b p := by
  rw [smallPolar, Finset.sum_eq_single p]
  · simp [small_unit_apply, ne_of_lt p.property, ne_of_gt p.property]
  · intro q _ hq
    have h₁ : ¬ (p.val.1 = q.val.1 ∧ p.val.2 = q.val.2) := by
      rintro ⟨h₁,h₂⟩
      exact hq (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    have h₂ : ¬ (p.val.2 = q.val.1 ∧ p.val.1 = q.val.2) := by
      rintro ⟨h₁,h₂⟩
      exact (not_lt_of_ge p.property.le) (h₁.trans_lt (q.property.trans_eq h₂.symm))
    simp only [small_unit_apply]
    split_ifs <;> simp_all
  · simp

private theorem small_eval_injective (r : ℕ) : Function.Injective (@smallEval r) := by
  intro c d eq
  apply Prod.ext
  · funext i
    simpa only [small_eval_unit] using congrFun eq (smallUnit i)
  · funext p
    have hp := congrArg (fun f => cross f (smallUnit p.val.1) (smallUnit p.val.2)) eq
    simpa only [small_eval_cross, small_polar_unit] using hp

private theorem small_eval_surj {r : ℕ} (h : Col r → ZMod 2) (hq : quadraticTable h) :
    ∃ c : SmallCoeffs r, smallEval c = h := by
  let c : SmallCoeffs r := (fun i => h (smallUnit i),
    fun p => cross h (smallUnit p.val.1) (smallUnit p.val.2))
  have cq := small_eval_quadratic c
  have hh : ∀ x y, cross (smallEval c) x y = cross h x y := by
    have e (i j : Fin r) : cross (smallEval c) (smallUnit i) (smallUnit j) =
        cross h (smallUnit i) (smallUnit j) := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [small_eval_cross, small_polar_unit _ (⟨(i,j),hij⟩ : SmallPairs r)]
      · rw [cross_self _ cq.1, cross_self _ hq.1]
      · rw [cross_sym (smallEval c) _ _, cross_sym h _ _, small_eval_cross,
          small_polar_unit _ (⟨(j,i),hji⟩ : SmallPairs r)]
    have row1 (j : Fin r) : polarRow (smallEval c) cq (smallUnit j) = polarRow h hq (smallUnit j) := by
      apply (smallBasis r).ext
      intro i
      rw [small_basis_apply]
      exact e i j
    intro x y
    have row2 : polarRow (smallEval c) cq x = polarRow h hq x := by
      apply (smallBasis r).ext
      intro j
      rw [small_basis_apply]
      change cross (smallEval c) (smallUnit j) x = cross h (smallUnit j) x
      rw [cross_sym (smallEval c), cross_sym h]
      exact DFunLike.congr_fun (row1 j) x
    rw [cross_sym (smallEval c) x y, cross_sym h x y]
    exact DFunLike.congr_fun row2 y
  let g := smallEval c + h
  have gz : g 0 = 0 := by simp [g,cq.1,hq.1]
  have gc (x y : Col r) : cross g x y = 0 := by
    rw [small_cross_add, hh, CharTwo.add_self_eq_zero]
  have ga : ∀ x y, g (x+y)=g x+g y := fun x y =>
    CharTwo.add_eq_zero.mp (by simpa only [cross,add_assoc] using gc x y)
  let G := asRow g gz ga
  have eq : G = 0 := by
    apply (smallBasis r).ext
    intro i
    rw [small_basis_apply]
    change smallEval c (smallUnit i) + h (smallUnit i) = 0
    rw [small_eval_unit]
    exact CharTwo.add_self_eq_zero _
  refine ⟨c, funext (fun x => CharTwo.add_eq_zero.mp ?_)⟩
  exact DFunLike.congr_fun eq x

private def smallProfile {r : ℕ} (b : SmallPairs r → ZMod 2) (x : Col r) : Col r :=
  fun i => smallPolar b x (smallUnit i)

private theorem small_profiles {r : ℕ} (c : SmallCoeffs r) :
    Nat.card (Set.range (cross (smallEval c))) =
      (Finset.univ.image (smallProfile c.2)).card := by
  classical
  have eq (x : Col r) : (fun f : Col r → ZMod 2 => fun i => f (smallUnit i))
      (cross (smallEval c) x) = smallProfile c.2 x := by
    funext i
    exact small_eval_cross c x (smallUnit i)
  let f : Set.range (cross (smallEval c)) → Set.range (smallProfile c.2) :=
    fun p => ⟨fun i => p.val (smallUnit i), by
      obtain ⟨x,hx⟩ := p.property
      exact ⟨x,(eq x).symm.trans (congrArg (fun f : Col r → ZMod 2 => fun i => f (smallUnit i)) hx)⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨⟨_,x,rfl⟩,Subtype.ext (eq x)⟩
  have inj : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
    apply Subtype.ext
    have q := small_eval_quadratic c
    have e : polarRow (smallEval c) q x = polarRow (smallEval c) q y := by
      apply (smallBasis r).ext
      intro i
      rw [small_basis_apply]
      change cross (smallEval c) (smallUnit i) x = cross (smallEval c) (smallUnit i) y
      rw [cross_sym (smallEval c) _ x, cross_sym (smallEval c) _ y]
      exact congrFun (congrArg Subtype.val he) i
    funext z
    change cross (smallEval c) x z = cross (smallEval c) y z
    rw [cross_sym (smallEval c) x z, cross_sym (smallEval c) y z]
    exact DFunLike.congr_fun e z
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)]
  let e : Set.range (smallProfile c.2) ≃ ↥(Finset.univ.image (smallProfile c.2)) :=
    Equiv.subtypeEquiv (Equiv.refl (Col r)) (fun x => by simp)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private def smallCheck {r : ℕ} (c : SmallCoeffs r) : Prop :=
  let A := (Finset.univ.image (smallProfile c.2)).card
  (A ≤ 4 ∨ (A = 16 ∧ 8 * (Finset.univ.filter (fun x => smallEval c x = 1)).card = 5 * 2^r)) ∧
  ∀ t : Col r, (smallEval c t = 0 ∧ smallProfile c.2 t = 0) → t = 0

private def smallCheckDec {r : ℕ} (c : SmallCoeffs r) : Decidable (smallCheck c) := by
  unfold smallCheck
  infer_instance

private theorem small_check_iff {r : ℕ} (c : SmallCoeffs r) : smallCheck c ↔ Good (smallEval c) := by
  have pullback : eligible (smallEval c) ↔ ∃ L : Col r →ₗ[ZMod 2] Col 4,
      smallEval c = localValue ∘ L := by
    constructor
    · rintro ⟨z,a,rk | ⟨rk,d⟩⟩
      · obtain ⟨L,hL⟩ := realize_low _ ⟨z,a⟩ rk
        exact ⟨L,funext hL⟩
      · obtain ⟨L,hL⟩ := realize_high _ ⟨z,a⟩ rk d
        exact ⟨L,funext hL⟩
    · rintro ⟨L,hL⟩
      rw [hL]
      exact pencil_eligible L
  have q := small_eval_quadratic c
  have basisRank : ∀ t : Col r, smallProfile c.2 t = 0 ↔ ∀ x, cross (smallEval c) t x = 0 := by
    intro t
    constructor
    · intro zero
      have eq : polarRow (smallEval c) q t = 0 := by
        apply (smallBasis r).ext
        intro i
        rw [small_basis_apply]
        change cross (smallEval c) (smallUnit i) t = 0
        rw [cross_sym (smallEval c), small_eval_cross]
        exact congrFun zero i
      intro x
      rw [cross_sym (smallEval c)]
      exact DFunLike.congr_fun eq x
    · intro hz
      funext i
      exact (small_eval_cross c t (smallUnit i)).symm.trans (hz (smallUnit i))
  have prim : (∀ t : Col r, (smallEval c t = 0 ∧ smallProfile c.2 t = 0) → t = 0) ↔
      Primitive (smallEval c) := by
    constructor
    · intro hc t ht
      have z : smallEval c t = 0 := by simpa [q.1] using ht 0
      apply hc t ⟨z,(basisRank t).2 ?_⟩
      intro x
      simp [cross,add_comm t x, ht x, z, CharTwo.add_self_eq_zero]
    · intro hp t ht
      apply hp t
      intro x
      have e := (basisRank t).1 ht.2 x
      rw [cross, ht.1, add_zero, add_comm t x] at e
      exact CharTwo.add_eq_zero.mp e
  unfold smallCheck Good
  rw [prim, ← pullback]
  rw [show Primitive (smallEval c) ∧ eligible (smallEval c) ↔
    eligible (smallEval c) ∧ Primitive (smallEval c) from and_comm]
  have rank := small_profiles c
  have ones : Nat.card {x : Col r // smallEval c x = 1} =
      (Finset.univ.filter (fun x => smallEval c x = 1)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have dim : Module.finrank (ZMod 2) (Col r) = r := by simp
  unfold eligible
  rw [dim, ones]
  change _ ↔ (smallEval c 0 = 0 ∧
    (∀ u v w, cross (smallEval c) (u+v) w =
      cross (smallEval c) u w + cross (smallEval c) v w) ∧
    (Nat.card (Set.range (cross (smallEval c))) ≤ 4 ∨
      Nat.card (Set.range (cross (smallEval c))) = 16 ∧ _)) ∧ _
  rw [rank]
  simp [q.1,q.2]

-- Group by the quadratic coefficients so that rank is tested for only 64 forms,
-- rather than independently for all 1024 polynomials in dimension four.
private def smallFastCount (r : ℕ) : ℕ :=
  ∑ b : SmallPairs r → ZMod 2,
    let A := (Finset.univ.image (smallProfile b)).card
    if A ≤ 4 then
      (Finset.univ.filter (fun a : Col r =>
        ∀ t : Col r, t ≠ 0 → smallProfile b t = 0 → smallEval (a,b) t ≠ 0)).card
    else if A = 16 then
      (Finset.univ.filter (fun a : Col r =>
        8 * (Finset.univ.filter (fun t => smallEval (a,b) t = 1)).card = 5 * 2^r ∧
        ∀ t : Col r, t ≠ 0 → smallProfile b t = 0 → smallEval (a,b) t ≠ 0)).card
    else 0

private theorem small_fast_count_eq (r : ℕ) :
    letI := smallCheckDec (r := r)
    (Finset.univ.filter (@smallCheck r)).card = smallFastCount r := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right, smallFastCount]
  apply Finset.sum_congr rfl
  intro b _
  have hp (a : Col r) :
      (∀ t : Col r, (smallEval (a,b) t = 0 ∧ smallProfile b t = 0) → t = 0) ↔
      (∀ t : Col r, t ≠ 0 → smallProfile b t = 0 → smallEval (a,b) t ≠ 0) := by
    constructor
    · exact fun h t ht hb he => ht (h t ⟨he,hb⟩)
    · intro h t ht
      by_contra ne
      exact h t ne ht.2 ht.1
  have co (P : Col r → Prop) [DecidablePred P] (e : ∀ a, smallCheck (a,b) ↔ P a) :
      (∑ a : Col r, @ite ℕ (smallCheck (a,b)) (smallCheckDec (a,b)) 1 0) =
        (Finset.univ.filter P).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : P a
    · rw [if_pos h, if_pos ((e a).mpr h)]
    · rw [if_neg h, if_neg (fun g => h ((e a).mp g))]
  by_cases lo : (Finset.univ.image (smallProfile b)).card ≤ 4
  · rw [if_pos lo]
    apply co
    intro a
    simpa only [smallCheck, lo, true_or, true_and] using hp a
  · rw [if_neg lo]
    by_cases hi : (Finset.univ.image (smallProfile b)).card = 16
    · rw [if_pos hi]
      apply co
      intro a
      simp only [smallCheck, hi, show ¬ (16 : ℕ) ≤ 4 by decide, false_or, true_and]
      exact and_congr_right (fun _ => hp a)
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro a _
      apply if_neg
      simp only [smallCheck, lo, hi, false_and, or_false, not_false_eq_true]

private theorem small_coeff_count (r : Fin 5) :
    letI := smallCheckDec (r := r.val)
    (Finset.univ.filter (@smallCheck r.val)).card = (![1,1,4,28,168] : Fin 5 → ℕ) r := by
  rw [small_fast_count_eq]
  fin_cases r <;> decide +kernel

theorem small_counts (r : Fin 5) :
    Nat.card {h : Col r.val → ZMod 2 // Good h} = (![1,1,4,28,168] : Fin 5 → ℕ) r := by
  letI := smallCheckDec (r := r.val)
  let f : {c : SmallCoeffs r.val // smallCheck c} → {h : Col r.val → ZMod 2 // Good h} :=
    fun c => ⟨smallEval c.val,(small_check_iff c.val).mp c.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro c d e
      exact Subtype.ext (small_eval_injective _ (congrArg Subtype.val e))
    · intro h
      have hq : quadraticTable h.val := by
        obtain ⟨L,hL⟩ := h.property.2
        rw [hL]
        exact ⟨(pencil_eligible L).1,(pencil_eligible L).2.1⟩
      obtain ⟨c,hc⟩ := small_eval_surj h.val hq
      exact ⟨⟨c,(small_check_iff c).mpr (by rw [hc]; exact h.property)⟩,Subtype.ext hc⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact small_coeff_count r

open scoped BigOperators

private def tuple_rows {U : Type} [AddCommGroup U] [Module (ZMod 2) U] {r : ℕ}
    (L : U →ₗ[ZMod 2] (Fin r → ZMod 2)) : Fin r → Module.Dual (ZMod 2) U :=
  fun i => (LinearMap.proj i).comp L

private theorem tuple_surjective_iff {U : Type} [AddCommGroup U] [Module (ZMod 2) U]
    {r : ℕ} (L : U →ₗ[ZMod 2] (Fin r → ZMod 2)) :
    Function.Surjective L ↔ LinearIndependent (ZMod 2) (tuple_rows L) := by
  classical
  let b := (Pi.basisFun (ZMod 2) (Fin r)).dualBasis
  have hrows : (L.dualMap ∘ ⇑b) = tuple_rows L := by
    funext i
    apply LinearMap.ext
    intro x
    simp only [Function.comp_apply, b, LinearMap.dualMap_apply, Module.Basis.dualBasis_apply,
      Pi.basisFun_repr, tuple_rows, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [← hrows, ← LinearMap.dualMap_injective_iff]
  refine ⟨fun h => b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h), ?_⟩
  intro h
  have hc : b.constr (ZMod 2) (L.dualMap ∘ ⇑b) = L.dualMap :=
    b.constr_self (ZMod 2) L.dualMap
  rw [← hc]
  exact b.injective_constr_of_linearIndependent h

private def tuple_onto_equiv (U : Type) [AddCommGroup U] [Module (ZMod 2) U] (r : ℕ) :
    {L : U →ₗ[ZMod 2] (Fin r → ZMod 2) // Function.Surjective L} ≃
      {s : Fin r → Module.Dual (ZMod 2) U // LinearIndependent (ZMod 2) s} where
  toFun L := ⟨tuple_rows L.val, (tuple_surjective_iff L.val).mp L.property⟩
  invFun s := by
    have hrows : tuple_rows (LinearMap.pi s.val) = s.val := by
      funext i
      exact LinearMap.ext fun _ => rfl
    exact ⟨LinearMap.pi s.val, (tuple_surjective_iff _).mpr (hrows.symm ▸ s.property)⟩
  left_inv L := Subtype.ext (LinearMap.ext fun _ => funext fun _ => rfl)
  right_inv s := Subtype.ext (funext fun _ => LinearMap.ext fun _ => rfl)

private theorem tuple_independent_count (V : Type) [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (r : ℕ) :
    Nat.card {s : Fin r → V // LinearIndependent (ZMod 2) s} =
      ∏ i ∈ Finset.range r, (2 ^ Module.finrank (ZMod 2) V - 2 ^ i) := by
  classical
  by_cases hr : r ≤ Module.finrank (ZMod 2) V
  · have hV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    letI : Finite V := Nat.finite_of_card_ne_zero (hV ▸ by positivity)
    rw [card_linearIndependent (K := ZMod 2) hr, ZMod.card]
    exact Fin.prod_univ_eq_prod_range (fun i => 2 ^ Module.finrank (ZMod 2) V - 2 ^ i) r
  · have hEmpty : IsEmpty {s : Fin r → V // LinearIndependent (ZMod 2) s} :=
      ⟨fun s => hr (by simpa only [Fintype.card_fin] using s.property.fintype_card_le_finrank)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hEmpty)]
    symm
    apply Finset.prod_eq_zero (i := Module.finrank (ZMod 2) V)
    · exact Finset.mem_range.mpr (lt_of_not_ge hr)
    · exact Nat.sub_self _

theorem onto_count (U : Type) [AddCommGroup U] [Module (ZMod 2) U]
    [FiniteDimensional (ZMod 2) U] (r : ℕ) :
    Nat.card {L : U →ₗ[ZMod 2] (Fin r → ZMod 2) // Function.Surjective L} =
      ∏ i ∈ Finset.range r, (2 ^ Module.finrank (ZMod 2) U - 2 ^ i) := by
  rw [Nat.card_congr (tuple_onto_equiv U r), tuple_independent_count, Subspace.dual_finrank_eq]


-- Period subspaces make the decomposition independent of the choice of coordinates.
section QuotientCount

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W]

def Pull (h : W → ZMod 2) : Prop :=
  ∃ L : W →ₗ[ZMod 2] Col 4, h = localValue ∘ L

def periods (h : W → ZMod 2) : Submodule (ZMod 2) W :=
  { carrier := {t | ∀ x, h (x+t) = h x},
    zero_mem' := by simp, add_mem' := by
      intro s t hs ht x
      rw [← add_assoc, ht, hs],
    smul_mem' := by
      intro a x hx
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with rfl | rfl
      · simp
      · simpa only [one_smul] using hx }

theorem mem_periods (h : W → ZMod 2) (t : W) : t ∈ periods h ↔ ∀ x, h (x+t)=h x := Iff.rfl

theorem period_eq {h : W → ZMod 2} {x y : W} (e : (periods h).mkQ x = (periods h).mkQ y) : h x = h y := by
  have m : x-y ∈ periods h := by
    rw [← Submodule.ker_mkQ (periods h), LinearMap.mem_ker, map_sub, e, sub_self]
  have t := (mem_periods h (x-y)).mp m y
  simpa only [add_comm y, sub_add_cancel] using t

theorem period_comp {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (g : X → ZMod 2) (hg : Primitive g) (L : W →ₗ[ZMod 2] X) (onto : Function.Surjective L) :
    periods (g ∘ L) = LinearMap.ker L := by
  ext t
  rw [mem_periods, LinearMap.mem_ker]
  simp only [Function.comp_apply, map_add]
  constructor
  · intro ht
    apply hg
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ht x
  · intro h x
    simp [h]

theorem period_codim_le [FiniteDimensional (ZMod 2) W] {h : W → ZMod 2} (hp : Pull h) :
    Module.finrank (ZMod 2) (W ⧸ periods h) ≤ 4 := by
  obtain ⟨L,rfl⟩ := hp
  have incl : LinearMap.ker L ≤ periods (localValue ∘ L) := by
    intro t ht x
    simp [LinearMap.mem_ker.mp ht]
  let Q : W ⧸ LinearMap.ker L →ₗ[ZMod 2] W ⧸ periods (localValue ∘ L) :=
    (LinearMap.ker L).liftQ (periods (localValue ∘ L)).mkQ (by rwa [Submodule.ker_mkQ])
  have onto : Function.Surjective Q := by
    intro y
    obtain ⟨x,rfl⟩ := (periods (localValue ∘ L)).mkQ_surjective y
    exact ⟨(LinearMap.ker L).mkQ x, rfl⟩
  calc
    _ ≤ Module.finrank (ZMod 2) (W ⧸ LinearMap.ker L) := LinearMap.finrank_le_finrank_of_surjective onto
    _ = Module.finrank (ZMod 2) (LinearMap.range L) := L.quotKerEquivRange.finrank_eq
    _ ≤ Module.finrank (ZMod 2) (Col 4) := Submodule.finrank_le _
    _ = 4 := Module.finrank_fin_fun _

abbrev Codim (W : Type) [AddCommGroup W] [Module (ZMod 2) W] (r : ℕ) :=
  {P : Submodule (ZMod 2) W // Module.finrank (ZMod 2) (W ⧸ P) = r}

noncomputable def qCoord [FiniteDimensional (ZMod 2) W] {r : ℕ} (P : Codim W r) :
    (W ⧸ P.val) ≃ₗ[ZMod 2] Col r :=
  Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (P.property.trans (Module.finrank_fin_fun _).symm))

noncomputable def qProjection [FiniteDimensional (ZMod 2) W] {r : ℕ} (P : Codim W r) :
    W →ₗ[ZMod 2] Col r := (qCoord P).toLinearMap.comp P.val.mkQ

theorem qProjection_onto [FiniteDimensional (ZMod 2) W] {r : ℕ} (P : Codim W r) :
    Function.Surjective (qProjection P) := (qCoord P).surjective.comp P.val.mkQ_surjective

theorem qProjection_ker [FiniteDimensional (ZMod 2) W] {r : ℕ} (P : Codim W r) :
    LinearMap.ker (qProjection P) = P.val := by
  ext x
  rw [LinearMap.mem_ker, ← Submodule.ker_mkQ P.val, LinearMap.mem_ker]
  change qCoord P (P.val.mkQ x) = 0 ↔ _
  rw [← (qCoord P).map_zero, (qCoord P).injective.eq_iff]

noncomputable def formFromData [FiniteDimensional (ZMod 2) W] (r : Fin 5)
    (a : Codim W r.val × {g : Col r.val → ZMod 2 // Good g}) :
    {h : W → ZMod 2 // Pull h ∧ Module.finrank (ZMod 2) (W ⧸ periods h) = r.val} := by
  rcases a with ⟨P, g⟩
  refine ⟨g.val ∘ qProjection P, ?_, ?_⟩
  · obtain ⟨L,eg⟩ := g.property.2
    refine ⟨L.comp (qProjection P), ?_⟩
    rw [eg]; rfl
  · rw [period_comp g.val g.property.1 (qProjection P) (qProjection_onto P), qProjection_ker]
    exact P.property

noncomputable def formEquiv [FiniteDimensional (ZMod 2) W] (r : Fin 5) :
    (Codim W r.val × {g : Col r.val → ZMod 2 // Good g}) ≃
    {h : W → ZMod 2 // Pull h ∧ Module.finrank (ZMod 2) (W ⧸ periods h) = r.val} :=
  Equiv.ofBijective (formFromData r) (by
    constructor
    · rintro ⟨P,g⟩ ⟨Q,f⟩ e
      have raw : g.val ∘ qProjection P = f.val ∘ qProjection Q := congrArg Subtype.val e
      have first : P = Q := by
        apply Subtype.ext
        have pe := congrArg periods raw
        rwa [period_comp _ g.property.1 _ (qProjection_onto P),
          period_comp _ f.property.1 _ (qProjection_onto Q), qProjection_ker, qProjection_ker] at pe
      subst Q
      exact Prod.ext rfl (Subtype.ext ((qProjection_onto P).injective_comp_right raw))
    · rintro ⟨h, hp, dim⟩
      let P : Codim W r.val := ⟨periods h,dim⟩
      let Q := qProjection P
      obtain ⟨s,hs⟩ := Q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (qProjection_onto P))
      have right : Function.RightInverse s Q := LinearMap.ext_iff.mp hs
      have agree (x : W) : h (s (Q x)) = h x := by
        apply period_eq
        apply (qCoord P).injective
        exact right (Q x)
      have prim : Primitive (h ∘ s) := by
        intro t ht
        have per : s t ∈ periods h := by
          intro x
          have e := ht (Q x)
          change h (s (Q x+t)) = h (s (Q x)) at e
          rw [map_add, agree] at e
          rw [← agree (x+s t), map_add Q, right, map_add s]
          exact e
        have ze : Q (s t) = 0 := LinearMap.mem_ker.mp (by rwa [qProjection_ker])
        rwa [right] at ze
      have ggood : Good (h ∘ s) := by
        obtain ⟨L,e⟩ := hp
        exact ⟨prim, L.comp s, by rw [e]; rfl⟩
      exact ⟨⟨P, ⟨h ∘ s, ggood⟩⟩, Subtype.ext (funext agree)⟩)

noncomputable def patternPartition [FiniteDimensional (ZMod 2) W] :
    {h : W → ZMod 2 // Pull h} ≃
    (Σ r : Fin 5, {h : W → ZMod 2 // Pull h ∧ Module.finrank (ZMod 2) (W ⧸ periods h) = r.val}) where
  toFun h := ⟨⟨_, Nat.lt_succ_of_le (period_codim_le h.property)⟩, ⟨h.val,h.property,rfl⟩⟩
  invFun a := ⟨a.2.val,a.2.property.1⟩
  left_inv h := rfl
  right_inv := by
    rintro ⟨r,h,hp,dim⟩
    have er : (⟨Module.finrank (ZMod 2) (W ⧸ periods h),
        Nat.lt_succ_of_le (period_codim_le hp)⟩ : Fin 5) = r := Fin.ext dim
    cases er
    rfl

end QuotientCount

section SurjectionCount

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

noncomputable def mapsFromKernel {r : ℕ} (a : Codim W r × (Col r ≃ₗ[ZMod 2] Col r)) :
    {L : W →ₗ[ZMod 2] Col r // Function.Surjective L} :=
  ⟨a.2.toLinearMap.comp (qProjection a.1), a.2.surjective.comp (qProjection_onto a.1)⟩

theorem mapsFromKernel_ker {r : ℕ} (a : Codim W r × (Col r ≃ₗ[ZMod 2] Col r)) :
    LinearMap.ker (mapsFromKernel a).val = a.1.val := by
  rw [← qProjection_ker a.1]
  ext x
  simp only [LinearMap.mem_ker, mapsFromKernel, LinearMap.comp_apply, LinearEquiv.coe_coe]
  constructor
  · intro h
    apply a.2.injective
    simpa only [a.2.map_zero] using h
  · intro h
    rw [h, a.2.map_zero]

noncomputable def mapsEquiv (r : ℕ) :
    (Codim W r × (Col r ≃ₗ[ZMod 2] Col r)) ≃
    {L : W →ₗ[ZMod 2] Col r // Function.Surjective L} :=
  Equiv.ofBijective mapsFromKernel (by
    constructor
    · rintro ⟨P,a⟩ ⟨Q,b⟩ eq
      have first : P = Q := by
        apply Subtype.ext
        have aux := congrArg (fun x => LinearMap.ker x.val) eq
        simpa only [mapsFromKernel_ker] using aux
      subst Q
      refine Prod.ext rfl (LinearEquiv.ext fun y => ?_)
      obtain ⟨x,rfl⟩ := qProjection_onto P y
      exact DFunLike.congr_fun (congrArg Subtype.val eq) x
    · rintro ⟨L,onto⟩
      let e := L.quotKerEquivOfSurjective onto
      let P : Codim W r := ⟨LinearMap.ker L,e.finrank_eq.trans (Module.finrank_fin_fun _)⟩
      refine ⟨⟨P,(qCoord P).symm.trans e⟩, Subtype.ext (LinearMap.ext fun x => ?_)⟩
      change e ((qCoord P).symm ((qCoord P) (P.val.mkQ x))) = L x
      rw [LinearEquiv.symm_apply_apply]
      exact L.quotKerEquivOfSurjective_apply_mk onto x)

noncomputable def automorphismEquiv (r : ℕ) :
    (Col r ≃ₗ[ZMod 2] Col r) ≃ {L : Col r →ₗ[ZMod 2] Col r // Function.Surjective L} where
  toFun e := ⟨e.toLinearMap,e.surjective⟩
  invFun L := LinearEquiv.ofBijective L.val (L.property.bijective_of_nat_card_le le_rfl)
  left_inv e := LinearEquiv.ext fun _ => rfl
  right_inv L := Subtype.ext (LinearMap.ext fun _ => rfl)

theorem quotient_count (r : ℕ) :
    Nat.card (Codim W r) * (∏ i ∈ Finset.range r, (2^r-2^i)) =
      ∏ i ∈ Finset.range r, (2^Module.finrank (ZMod 2) W-2^i) := by
  have e := Nat.card_congr (mapsEquiv (W := W) r)
  rwa [Nat.card_prod, Nat.card_congr (automorphismEquiv r), onto_count (Col r) r,
    Module.finrank_fin_fun, onto_count W r] at e

theorem pull_count (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] :
    let n := 2 ^ Module.finrank (ZMod 2) W
    Nat.card {h : W → ZMod 2 // Pull h} =
      n * (1 + (n-1)*(n-2)/6) + ((n-1)*(n-2)*(n-4)*(n-8))/120 := by
  classical
  letI : Finite W := Module.finite_of_finite (ZMod 2)
  let n := 2 ^ Module.finrank (ZMod 2) W
  change _ = n * (1 + (n-1)*(n-2)/6) + ((n-1)*(n-2)*(n-4)*(n-8))/120
  rw [Nat.card_congr (patternPartition (W := W)), Nat.card_sigma]
  simp_rw [← Nat.card_congr (formEquiv _), Nat.card_prod, small_counts]
  let A (r : ℕ) := Nat.card (Codim W r)
  have b0 := quotient_count (W := W) 0
  have b1 := quotient_count (W := W) 1
  have b2 := quotient_count (W := W) 2
  have b3 := quotient_count (W := W) 3
  have b4 := quotient_count (W := W) 4
  norm_num [Finset.prod_range_succ] at b0 b1 b2 b3 b4
  have c0 : A 0 = 1 := by simpa [A] using b0
  have c1 : A 1 = n-1 := by simpa [A,n] using b1
  have c2 : 6 * A 2 = (n-1)*(n-2) := by simpa [A,n,Nat.mul_comm] using b2
  have c3 : 168 * A 3 = (n-1)*(n-2)*(n-4) := by simpa [A,n,Nat.mul_comm] using b3
  have c4 : 20160 * A 4 = (n-1)*(n-2)*(n-4)*(n-8) := by
    simpa [A,n,Nat.mul_comm] using b4
  have e2 : (n-1)*(n-2)/6 = A 2 := by rw [← c2]; omega
  have e4 : ((n-1)*(n-2)*(n-4)*(n-8))/120 = 168*A 4 := by rw [← c4]; omega
  have ne : 0 < n := pow_pos (by decide) _
  have e3 : 4 * A 2 + 28 * A 3 = n * A 2 := by
    rw [← c2] at c3
    have eq : 28 * A 3 = (n-4)*A 2 := by
      have e : 6 * (28 * A 3) = 6 * ((n-4)*A 2) := by
        convert c3 using 1 <;> ring
      omega
    rw [eq, ← Nat.add_mul]
    by_cases four : 4 ≤ n
    · congr 1; omega
    · have az : A 2 = 0 := by
        have pn : n = 1 ∨ n = 2 := by
          by_cases d2 : 2 ≤ Module.finrank (ZMod 2) W
          · exact (four (Nat.pow_le_pow_right (by decide : 0 < 2) d2)).elim
          · have d01 : Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 := by omega
            rcases d01 with h|h <;> simp [n,h]
        rcases pn with h|h <;> rw [h] at c2 <;> norm_num at c2 <;> omega
      simp [az]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change A 0 * 1 + (A 1 * 1 + (A 2 * 4 + (A 3 * 28 + A 4 * 168))) = _
  rw [c0,c1,e2,e4,Nat.mul_add,Nat.mul_one]
  omega

end SurjectionCount


theorem pattern_count_of_maximal (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K)
    (M : Finset K → Prop) (hm : ∀ S, M S ↔ maximalDetector S) :
    let n := 2 ^ Module.finrank (ZMod 2) V
    Nat.card {h : V → ZMod 2 // ∃ S : Finset K, M S ∧ ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S} =
      n * (1 + (n-1)*(n-2)/6) + ((n-1)*(n-2)*(n-4)*(n-8))/120 := by
  have equiv (h : V → ZMod 2) :
      (∃ S : Finset K, M S ∧ ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S) ↔ Pull h := by
    constructor
    · rintro ⟨S,ms,ls⟩
      obtain ⟨L,eq⟩ := maximal_local V h S ((hm S).mp ms) ls
      exact ⟨L,funext eq⟩
    · rintro ⟨L,eq⟩
      obtain ⟨S,ms,_,ls⟩ := large_maximal_local V room L
      refine ⟨S,(hm S).mpr ms,fun w => ?_⟩
      rw [eq]
      exact ls w
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl (V → ZMod 2)) equiv)).trans (pull_count V)

theorem detector_minors {K : Type} [Field K] [Algebra (ZMod 2) K] (S : Finset K) :
    (∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ S,
        let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) := fun i j => f i (z⁻¹ * u j)
        ∃ U : Finset (Fin 1), U.Nonempty ∧
          (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
            (fun J => J.image Prod.fst = U)),
            Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔ feasible S := by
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

theorem replace_feasible {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    (P : Finset K → Prop) (bridge : ∀ S, (0 : K) ∉ S → (P S ↔ feasible S)) (S : Finset K) :
    ((0 : K) ∉ S ∧ P S ∧ ∀ z : K, z ≠ 0 → z ∉ S → ¬ P (insert z S)) ↔ maximalDetector S := by
  have clean (h : (0 : K) ∉ S) (z : K) (hz : z ≠ 0) : (0 : K) ∉ insert z S := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h' => hz h'.symm,h⟩
  constructor
  · rintro ⟨h0, hp, hmax⟩
    refine ⟨h0, (bridge S h0).mp hp,fun z hz hn hf => ?_⟩
    exact hmax z hz hn ((bridge (insert z S) (clean h0 z hz)).mpr hf)
  · rintro ⟨h0, hf, hmax⟩
    refine ⟨h0, (bridge S h0).mpr hf,fun z hz hn hp => ?_⟩
    exact hmax z hz hn ((bridge (insert z S) (clean h0 z hz)).mp hp)

def circuitsServe {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (Y : Finset K) : Prop :=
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
serves basis bit Y

def circuitsMax {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (S : Finset K) : Prop :=
  (0 : K) ∉ S ∧ circuitsServe basis bit S ∧
    ∀ z : K, z ≠ 0 → z ∉ S → ¬ circuitsServe basis bit (insert z S)

theorem circuitsCount (K : Type) [Field K] [DecidableEq K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (odd : Module.finrank (ZMod 2) K % 2 = 1)
    (basis : Module.Basis (Fin (Module.finrank (ZMod 2) K)) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (hb : bit ≠ 0) (V : Submodule (ZMod 2) K)
    (room : 2 * Module.finrank (ZMod 2) V + 4 ≤ Module.finrank (ZMod 2) K) :
    let n := 2 ^ Module.finrank (ZMod 2) V
    Nat.card {h : V → ZMod 2 // ∃ S : Finset K, circuitsMax basis bit S ∧ ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S} =
      n * (1 + (n-1)*(n-2)/6) + ((n-1)*(n-2)*(n-4)*(n-8))/120 := by
  have bridge (S : Finset K) (h0 : (0 : K) ∉ S) : circuitsServe basis bit S ↔ feasible S :=
    (PEqualNP.Outside.L_meta_29768 K (Module.finrank (ZMod 2) K) basis bit hb odd 1 S h0).trans (detector_minors S)
  exact pattern_count_of_maximal K V room (circuitsMax basis bit) (replace_feasible (circuitsServe basis bit) bridge)

def posted60333 : Prop :=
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
    let patterns := {h : V → F // ∃ S : Finset K, maximal basis bit S ∧
      ∀ w : V, h w = 1 ↔ (w.val)⁻¹ ∈ S}
    let n : ℕ := 2^d
    Nat.card patterns = n * (1 + (n-1)*(n-2)/6) +
      ((n-1)*(n-2)*(n-4)*(n-8))/120

end PEqualNP.Outside.L_meta_60333

open PEqualNP.Outside.L_meta_60333

theorem PEqualNP.Outside.L_meta_60333 : posted60333 := circuitsCount
