import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59381

abbrev V := Fin 4 → ZMod 2

abbrev detects (x : V) : Prop :=
  x 0 + x 3 + x 0 * x 3 - x 1 * x 2 ≠ 0

theorem zero_blind : ¬ detects 0 := by unfold detects; decide

def va : V := ![1,0,0,0]
def vb : V := ![0,0,0,1]
def vw : V := ![1,1,1,0]

def visible : Finset V := Finset.univ.filter (fun v => detects v)
def Na : Finset V := Finset.univ.filter (fun v => detects v ∧ detects (v + va))
def Nb : Finset V := Finset.univ.filter (fun v => detects v ∧ detects (v + vb))

theorem mem_visible (v : V) : v ∈ visible ↔ detects v := by simp [visible]
theorem mem_Na (v : V) : v ∈ Na ↔ detects v ∧ detects (v + va) := by simp [Na]
theorem mem_Nb (v : V) : v ∈ Nb ↔ detects v ∧ detects (v + vb) := by simp [Nb]

theorem card_visible : visible.card = 10 := by decide +kernel
theorem card_Na : Na.card = 6 := by decide +kernel
theorem card_Nb : Nb.card = 6 := by decide +kernel

theorem forced_a (y : V) (h : ∀ v ∈ Na, detects (v + y)) : y = 0 ∨ y = va := by
  have c : ∀ y : V, (∀ v ∈ Na, (v+y) ∈ visible) → y = 0 ∨ y = va := by decide +kernel
  exact c y (fun v hv => (mem_visible _).mpr (h v hv))

theorem forced_b (y : V) (h : ∀ v ∈ Nb, detects (v + y)) : y = 0 ∨ y = vb := by
  have c : ∀ y : V, (∀ v ∈ Nb, (v+y) ∈ visible) → y = 0 ∨ y = vb := by decide +kernel
  exact c y (fun v hv => (mem_visible _).mpr (h v hv))

theorem va_vis : detects va := by unfold detects va; decide
theorem vw_blind : ¬ detects vw := by unfold detects vw; decide
theorem vw_a : detects (vw + va) := by
  have c : (vw + va) ∈ visible := by decide +kernel
  exact (mem_visible _).mp c
theorem va_b (x : V) (hx : x = 0 ∨ x = va) : detects (va + vb + x) := by
  have c : (va + vb + 0) ∈ visible ∧ (va + vb + va) ∈ visible := by decide +kernel
  rcases hx with rfl | rfl
  · exact (mem_visible _).mp c.1
  · exact (mem_visible _).mp c.2

theorem clash (y x : V) (hy : y = 0 ∨ y = vb) (hx : x = 0 ∨ x = va)
    (h1 : detects (va + y + x)) (h2 : detects (vw + y + x)) : False := by
  have c : ¬ ((va + 0 + 0) ∈ visible ∧ (vw + 0 + 0) ∈ visible) ∧
      ¬ ((va + 0 + va) ∈ visible ∧ (vw + 0 + va) ∈ visible) ∧
      ¬ ((va + vb + 0) ∈ visible ∧ (vw + vb + 0) ∈ visible) ∧
      ¬ ((va + vb + va) ∈ visible ∧ (vw + vb + va) ∈ visible) := by decide +kernel
  rw [← mem_visible] at h1 h2
  rcases hy with rfl | rfl <;> rcases hx with rfl | rfl
  · exact c.1 ⟨h1, h2⟩
  · exact c.2.1 ⟨h1, h2⟩
  · exact c.2.2.1 ⟨h1, h2⟩
  · exact c.2.2.2 ⟨h1, h2⟩

def det (n : Nat) : Bool :=
  (n % 2 + n / 8 % 2 + (n % 2) * (n / 8 % 2) + (n / 2 % 2) * (n / 4 % 2)) % 2 == 1

def dec (n : Nat) : V :=
  ![(n : ZMod 2), ((n/2 : Nat) : ZMod 2), ((n/4 : Nat) : ZMod 2), ((n/8 : Nat) : ZMod 2)]

def enc (v : V) : Nat := (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val

theorem dec_enc : ∀ v : V, enc v < 16 ∧ dec (enc v) = v := by decide +kernel

theorem det_spec : ∀ n < 16, (det n = true ↔ dec n ∈ visible) := by decide +kernel

theorem dec_xor : ∀ m < 16, ∀ n < 16, Nat.xor m n < 16 ∧ dec (Nat.xor m n) = dec m + dec n := by
  decide +kernel

def pick (c : Bool) (n : Nat) : Nat := if c then n else 0

def comb (p q s t m : Nat) : Nat :=
  Nat.xor (Nat.xor (Nat.xor (pick (m % 2 == 1) p) (pick (m / 2 % 2 == 1) q))
    (pick (m / 4 % 2 == 1) s)) (pick (m / 8 % 2 == 1) t)

def vl : List Nat := (List.range 16).filter det

def check : Bool :=
  vl.all fun p => vl.all fun q => vl.all fun s => !(det (Nat.xor q s)) || vl.all fun t =>
    !(det (Nat.xor p t) && det (Nat.xor (Nat.xor p q) t) && det (Nat.xor q t) &&
      det (Nat.xor (Nat.xor p s) t) && det (Nat.xor s t)) ||
    (List.range 16).all fun m => m == 0 || comb p q s t m != 0

theorem check_true : check = true := by decide +kernel

def vcomb (a b c d : V) (m : Nat) : V :=
  (if m % 2 == 1 then a else 0) + (if m / 2 % 2 == 1 then b else 0) +
    (if m / 4 % 2 == 1 then c else 0) + (if m / 8 % 2 == 1 then d else 0)

theorem basis_span : ∀ x : V, ∃ m ∈ Finset.range 16,
    x = vcomb (dec 1) (dec 3) (dec 5) (dec 8) m ∧ (m = 0 → x = 0) := by
  unfold vcomb
  decide +kernel

theorem preserve_injective (A : V →ₗ[ZMod 2] V) (hA : ∀ v, detects v → detects (A v)) :
    Function.Injective A := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  set p := enc (A (dec 1)) with hp
  set q := enc (A (dec 3)) with hq
  set s := enc (A (dec 5)) with hs
  set t := enc (A (dec 8)) with ht
  have lp : p < 16 ∧ dec p = A (dec 1) := dec_enc _
  have lq : q < 16 ∧ dec q = A (dec 3) := dec_enc _
  have ls : s < 16 ∧ dec s = A (dec 5) := dec_enc _
  have lt' : t < 16 ∧ dec t = A (dec 8) := dec_enc _
  have good : ∀ n < 16, ∀ v : V, detects v → dec n = A v → det n = true := by
    intro n hn v hv e
    rw [det_spec n hn, mem_visible, e]
    exact hA v hv
  have mem : ∀ n < 16, det n = true → n ∈ vl := fun n hn h =>
    List.mem_filter.mpr ⟨List.mem_range.mpr hn, h⟩
  have base : ∀ n ∈ [1,3,5,8,6,9,10,11,12,13], detects (dec n) := by
    intro n hn
    have c : ∀ n ∈ [1,3,5,8,6,9,10,11,12,13], dec n ∈ visible := by decide +kernel
    exact (mem_visible _).mp (c n hn)
  have two : ∀ m n k : Nat, m < 16 → n < 16 → ∀ u v : V, dec m = A u → dec n = A v →
      Nat.xor m n = k → k < 16 ∧ dec k = A (u + v) := by
    intro m n k hm hn u v e1 e2 e
    obtain ⟨h1, h2⟩ := dec_xor m hm n hn
    subst e
    exact ⟨h1, by rw [h2, e1, e2, map_add]⟩
  have sums : dec 3 + dec 5 = dec 6 ∧ dec 1 + dec 8 = dec 9 ∧ dec 1 + dec 3 + dec 8 = dec 10 ∧
      dec 3 + dec 8 = dec 11 ∧ dec 1 + dec 5 + dec 8 = dec 12 ∧ dec 5 + dec 8 = dec 13 := by
    decide +kernel
  obtain ⟨s6, s9, s10, s11, s12, s13⟩ := sums
  have g1 := good p lp.1 _ (base 1 (by simp)) lp.2
  have g3 := good q lq.1 _ (base 3 (by simp)) lq.2
  have g5 := good s ls.1 _ (base 5 (by simp)) ls.2
  have g8 := good t lt'.1 _ (base 8 (by simp)) lt'.2
  have c6 := two q s _ lq.1 ls.1 _ _ lq.2 ls.2 rfl
  have g6 := good _ c6.1 _ (base 6 (by simp)) (s6 ▸ c6.2)
  have c9 := two p t _ lp.1 lt'.1 _ _ lp.2 lt'.2 rfl
  have g9 := good _ c9.1 _ (base 9 (by simp)) (s9 ▸ c9.2)
  have cpq := two p q _ lp.1 lq.1 _ _ lp.2 lq.2 rfl
  have c10 := two _ t _ cpq.1 lt'.1 _ _ cpq.2 lt'.2 rfl
  have g10 := good _ c10.1 _ (base 10 (by simp)) (s10 ▸ c10.2)
  have c11 := two q t _ lq.1 lt'.1 _ _ lq.2 lt'.2 rfl
  have g11 := good _ c11.1 _ (base 11 (by simp)) (s11 ▸ c11.2)
  have cps := two p s _ lp.1 ls.1 _ _ lp.2 ls.2 rfl
  have c12 := two _ t _ cps.1 lt'.1 _ _ cps.2 lt'.2 rfl
  have g12 := good _ c12.1 _ (base 12 (by simp)) (s12 ▸ c12.2)
  have c13 := two s t _ ls.1 lt'.1 _ _ ls.2 lt'.2 rfl
  have g13 := good _ c13.1 _ (base 13 (by simp)) (s13 ▸ c13.2)
  obtain ⟨m, hm, hxm, hm0⟩ := basis_span x
  rw [Finset.mem_range] at hm
  apply hm0
  by_contra hne
  have h := check_true
  unfold check at h
  have h1 := List.all_eq_true.mp h p (mem p lp.1 g1)
  have h2 := List.all_eq_true.mp h1 q (mem q lq.1 g3)
  have h3 := List.all_eq_true.mp h2 s (mem s ls.1 g5)
  rw [g6] at h3
  simp only [Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 t (mem t lt'.1 g8)
  rw [g9, g10, g11, g12, g13] at h4
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 m (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h5
  have hc : comb p q s t m ≠ 0 := h5.resolve_left hne
  have pk : ∀ (c : Bool) (n : Nat) (u : V), n < 16 → dec n = A u →
      pick c n < 16 ∧ dec (pick c n) = A (if c then u else 0) := by
    intro c n u hn e
    cases c
    · refine ⟨by simp [pick], ?_⟩
      have z : dec 0 = 0 := by decide +kernel
      simp [pick, z]
    · exact ⟨by simpa [pick] using hn, by simpa [pick] using e⟩
  have k1 := pk (m % 2 == 1) p _ lp.1 lp.2
  have k2 := pk (m / 2 % 2 == 1) q _ lq.1 lq.2
  have k3 := pk (m / 4 % 2 == 1) s _ ls.1 ls.2
  have k4 := pk (m / 8 % 2 == 1) t _ lt'.1 lt'.2
  have a1 := two _ _ _ k1.1 k2.1 _ _ k1.2 k2.2 rfl
  have a2 := two _ _ _ a1.1 k3.1 _ _ a1.2 k3.2 rfl
  have a3 := two _ _ _ a2.1 k4.1 _ _ a2.2 k4.2 rfl
  have final : dec (comb p q s t m) = A x := by
    rw [hxm]
    exact a3.2
  rw [hx] at final
  have z : ∀ n < 16, dec n = 0 → n = 0 := by decide +kernel
  exact hc (z _ a3.1 final)

abbrev F := ZMod 2
abbrev Tag (A C : ℕ) := Fin A ⊕ Fin C
abbrev Src (B : ℕ) := Fin B
abbrev Pay (C : ℕ) := Option (Fin C)
abbrev Row (ι : Type) := ι → F
abbrev E (A B C : ℕ) := Row (Tag A C) × Row (Src B) × Row (Pay C)
abbrev W (A B C : ℕ) := V × E A B C
abbrev Arr (A B C : ℕ) := Fin A → Fin B → Fin C → Bool
def unit {ι : Type} [DecidableEq ι] (i : ι) : Row ι := Pi.single i 1

theorem unit_ne {ι : Type} [DecidableEq ι] (i : ι) : unit i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unit] at this

theorem unit_inj {ι : Type} [DecidableEq ι] : Function.Injective (unit (ι := ι)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [unit, hne] at this
def pay {A B C : ℕ} (M : Arr A B C) (i : Fin A) (j : Fin B) : Row (Pay C) := fun q => q.elim 1 (fun l => if M i j l then 1 else 0)
def key {C : ℕ} (l j : Fin C) : Pay C := if j = l then none else some j
lemma key_inj {C} (l : Fin C) : Function.Injective (key l) := by
  intro a b h
  by_cases ha : a = l <;> by_cases hb : b = l <;> simp_all [key]
inductive Idx (A B C : ℕ) where
| frame : visible → Idx A B C
| tag : Nb → Tag A C → Idx A B C
| src : Na → Src B → Idx A B C
| pad : Na → Pay C → Idx A B C
| info : Fin A → Fin B → Idx A B C
| route : Fin C → Fin C → Idx A B C
  deriving DecidableEq, Fintype

def pt {A B C : ℕ} (M : Arr A B C) : Idx A B C → W A B C
| .frame v => (v,0,0,0)
| .tag v t => (v,unit t,0,0)
| .src v j => (v,0,unit j,0)
| .pad v q => (v,0,0,unit q)
| .info i j => (va,unit (.inl i),unit j,pay M i j)
| .route l j => (va,unit (.inr l),0,unit (key l j))
lemma zero_ne_unit {ι : Type} [DecidableEq ι] (i : ι) : 0 ≠ unit i := (unit_ne i).symm
lemma pt_inj {A B C : ℕ} (M : Arr A B C) : Function.Injective (pt M) := by
  intro a b h
  cases a <;> cases b <;> simp only [pt, Prod.mk.injEq, unit_inj.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Subtype.coe_inj, unit_ne, zero_ne_unit, false_and, and_false, true_and, and_true] at h <;> first | contradiction | grind [key_inj, Function.Injective]
open scoped Classical
noncomputable def sample {A B C} (M : Arr A B C) : Finset (W A B C) := Finset.univ.image (pt M)
lemma sample_card {A B C} (M : Arr A B C) : (sample M).card = 10+6*(1+A+B+2*C)+A*B+C^2 := by
  rw [sample, Finset.card_image_of_injective _ (pt_inj M),Finset.card_univ]
  rw [← Fintype.card_congr (Idx.proxyTypeEquiv A B C)]
  simp [Idx.proxyType, Tag, Src, Pay, card_visible, card_Na, card_Nb] <;> ring

def QL {A B} (C : ℕ) (i : Fin A) (j : Fin B) : W A B C := (vw,unit (.inl i), unit j,0)
def QR (A B : ℕ) {C} (l : Fin C) : W A B C := (vw,unit (.inr l),0,unit (some l))
lemma pt_ne {A B C} (M : Arr A B C) (a : Idx A B C) : pt M a ≠ 0 := by
  cases a <;> simp [pt, Prod.ext_iff, unit_ne, ZeroMemClass.coe_eq_zero]
  intro h
  rename_i v
  exact zero_blind (h ▸ (mem_visible _).mp v.property)
lemma ql_out {A B C} (M : Arr A B C) (i : Fin A) (j : Fin B) : QL C i j ∉ sample M := by
  rintro h
  unfold sample at h
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
  have ne : va ≠ vw := fun h => vw_blind (h ▸ va_vis)
  cases a <;> simp [pt,QL, Prod.mk.injEq,unit_ne, zero_ne_unit,ne] at he
lemma qr_out {A B C} (M : Arr A B C) (l : Fin C) : QR A B l ∉ sample M := by
  rintro h
  unfold sample at h
  obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
  have ne : va ≠ vw := fun h => vw_blind (h ▸ va_vis)
  cases a <;> simp [pt,QR, Prod.mk.injEq,unit_ne, zero_ne_unit,ne] at he
def Feasible {A B C} (Y : Finset (W A B C)) := ∃ L : W A B C →ₗ[F] V, ∀ w ∈ Y, detects (L w)
noncomputable def dot {ι : Type} [Fintype ι] (a : Row ι) : Row ι →ₗ[F] F := ∑ i, a i • LinearMap.proj i
lemma dot_unit {ι : Type} [Fintype ι] [DecidableEq ι] (a : Row ι) (i : ι) : dot a (unit i) = a i := by simp [dot,unit,Pi.single_apply]
noncomputable def D {A B C} (t : Row (Tag A C)) (s : Row (Src B)) (p : Row (Pay C)) : W A B C →ₗ[F] V :=
  LinearMap.coprod LinearMap.id ((dot t).smulRight vb |>.coprod (((dot s).smulRight va).coprod ((dot p).smulRight va)))
lemma D_apply {A B C} (t : Row (Tag A C)) (s : Row (Src B)) (p : Row (Pay C)) (v x y z) :
  D t s p (v,x,y,z) = v + ((dot t x) • vb + ((dot s y) • va + (dot p z) • va)) := rfl
lemma coeff {ι : Type} [Fintype ι] [DecidableEq ι] (L : Row ι →ₗ[F] V) (v : V)
    (hu : ∀ i, L (unit i) = 0 ∨ L (unit i) = v) : ∃ a : Row ι, ∀ x, L x = dot a x • v := by
  have h : ∀ i, ∃ c : F, L (unit i) = c • v := fun i => (hu i).elim (fun h => ⟨0,by simpa using h⟩) (fun h => ⟨1,by simpa using h⟩)
  choose a ha using h
  refine ⟨a, fun x => ?_⟩
  have decomp : x = ∑ i, x i • unit i := by ext j; simp [unit,Pi.single_apply]
  conv_lhs => rw [decomp]
  simp [map_sum,map_smul,ha,dot,Finset.sum_smul,smul_smul,mul_comm]
lemma norm {A B C} (M : Arr A B C) (Y : Finset (W A B C)) (sub : sample M ⊆ Y) (fe : Feasible Y) :
    ∃ t s p, ∀ w ∈ Y, detects (D t s p w) := by
  obtain ⟨L0,h0⟩ := fe
  have rowmem (a : Idx A B C) : pt M a ∈ Y := sub (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let frameMap : V →ₗ[F] V := L0.comp (LinearMap.inl _ _ _)
  have hA : ∀ v, detects v → detects (frameMap v) := by intro v hv; exact h0 _ (rowmem (.frame ⟨v,(mem_visible _).mpr hv⟩))
  let e := LinearEquiv.ofInjectiveEndo frameMap (preserve_injective frameMap hA)
  have es : ∀ v : V, detects v → detects (e.symm v) := by
    intro v hv
    have himg : visible.image frameMap = visible := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact (mem_visible _).mpr (hA x ((mem_visible _).mp hx))
      · rw [Finset.card_image_of_injective _ (preserve_injective frameMap hA)]
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (himg.symm ▸ (mem_visible v).mpr hv : v ∈ visible.image frameMap)
    subst v
    rw [show e.symm (frameMap x) = x from e.symm_apply_apply x]; exact (mem_visible _).mp hx
  let L := e.symm.toLinearMap.comp L0
  let it : Row (Tag A C) →ₗ[F] W A B C := (LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)
  let ii : Row (Src B) × Row (Pay C) →ₗ[F] W A B C := (LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _)
  let T := L.comp it
  let S := L.comp (ii.comp (LinearMap.inl _ _ _))
  let P := L.comp (ii.comp (LinearMap.inr _ _ _))
  have split (v : V) (x y z) : L (v,x,y,z) = v + (T x + (S y + P z)) := by
    have hx : ((v,x,y,z) : W A B C) = (v,0) + (it x + (ii (y,0) + ii (0,z))) := by ext <;> simp [it,ii]
    rw [hx,map_add,map_add,map_add]
    exact congrArg (· + (T x + (S y + P z))) (e.symm_apply_apply v)
  have hs (a : Idx A B C) := es _ (h0 _ (rowmem a))
  obtain ⟨t,ht⟩ := coeff T vb (fun i => forced_b _ (by
    intro v hv; have h := hs (.tag ⟨v,hv⟩ i); change detects (L (v,unit i,0,0)) at h; simpa only [split,map_zero,add_zero] using h))
  obtain ⟨s,hS⟩ := coeff S va (fun i => forced_a _ (by
    intro v hv; have h := hs (.src ⟨v,hv⟩ i); change detects (L (v,0,unit i,0)) at h; simpa only [split,map_zero,add_zero,zero_add] using h))
  obtain ⟨p,hP⟩ := coeff P va (fun i => forced_a _ (by
    intro v hv; have h := hs (.pad ⟨v,hv⟩ i); change detects (L (v,0,0,unit i)) at h; simpa only [split,map_zero,zero_add] using h))
  refine ⟨t,s,p,?_⟩
  rintro ⟨v,x,y,z⟩ hw
  rw [D_apply, ← ht, ← hS, ← hP, ← split]; exact es _ (h0 _ hw)
lemma info_test : ∀ b x y : F, detects (va + (b • vb + (x • va + y • va))) ↔ b = 1 ∨ x = y := by decide +kernel
lemma query_test : ∀ b x y : F, detects (vw + (b • vb + (x • va + y • va))) ↔ b = 0 ∧ x ≠ y := by decide +kernel
lemma dot_swap {ι : Type} [Fintype ι] (a b : Row ι) : dot a b = dot b a := by simp [dot,mul_comm]
lemma dot_pick {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x) : dot (unit i) x = x i := by rw [dot_swap,dot_unit]
lemma Fcases : ∀ a : F, a ≠ 0 → a = 1 := by decide
lemma pad_test_a (v : Na) (x : F) : detects (v.val + x • va) := by
  have h := (mem_Na _).mp v.property
  by_cases hx : x = 0
  · simpa [hx] using h.1
  · simpa [Fcases _ hx] using h.2
lemma pad_test_b (v : Nb) (x : F) : detects (v.val + x • vb) := by
  have h := (mem_Nb _).mp v.property
  by_cases hx : x = 0
  · simpa [hx] using h.1
  · simpa [Fcases _ hx] using h.2
lemma sat {A B C} (M : Arr A B C) (t : Row (Tag A C)) (s : Row (Src B)) (p : Row (Pay C))
    (a : ∀ i j, t (.inl i) = 1 ∨ s j = dot p (pay M i j))
    (b : ∀ l j, t (.inr l) = 1 ∨ p (key l j) = 0) :
    ∀ w ∈ sample M, detects (D t s p w) := by
  intro w hw; unfold sample at hw; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
  cases i with
  | frame v => simpa [pt,D_apply] using (mem_visible _).mp v.property
  | tag v i => simpa [pt,D_apply,dot_unit] using pad_test_b v (t i)
  | src v i => simpa [pt,D_apply,dot_unit] using pad_test_a v (s i)
  | pad v i => simpa [pt,D_apply,dot_unit] using pad_test_a v (p i)
  | info i j => simpa only [pt,D_apply,dot_unit,info_test] using a i j
  | route l j => simpa only [pt,D_apply,dot_unit,map_zero,info_test] using (b l j).imp_right Eq.symm
lemma ql_sat {A B C} (t : Row (Tag A C)) (s : Row (Src B)) (p : Row (Pay C)) (i : Fin A) (j : Fin B) :
    detects (D t s p (QL C i j)) ↔ t (.inl i) = 0 ∧ s j ≠ 0 := by simp only [QL,D_apply,query_test,dot_unit,map_zero]
lemma qr_sat {A B C} (t : Row (Tag A C)) (s : Row (Src B)) (p : Row (Pay C)) (l : Fin C) :
    detects (D t s p (QR A B l)) ↔ t (.inr l) = 0 ∧ p (some l) ≠ 0 := by simp only [QR,D_apply,query_test,dot_unit,map_zero,ne_comm (a := (0 : F)) (b := p (some l))]
lemma left_fe {A B C} (M : Arr A B C) (i : Fin A) (j : Fin B) : Feasible (insert (QL C i j) (sample M)) := by
  let t : Row (Tag A C) := fun x => if x = .inl i then 0 else 1
  let s : Row (Src B) := fun _ => 1
  let p : Row (Pay C) := unit none
  refine ⟨D t s p, fun w hw => ?_⟩
  rcases Finset.mem_insert.mp hw with rfl | hw
  · apply (ql_sat ..).mpr; simp [t,s]
  · apply sat M t s p _ _ _ hw
    · intro a b; right; rw [show p = unit none from rfl,dot_pick]; rfl
    · intro a b; left; simp [t]
lemma right_fe {A B C} (M : Arr A B C) (l : Fin C) : Feasible (insert (QR A B l) (sample M)) := by
  let t : Row (Tag A C) := fun x => if x = .inr l then 0 else 1
  let p : Row (Pay C) := unit (some l)
  refine ⟨D t 0 p, fun w hw => ?_⟩
  rcases Finset.mem_insert.mp hw with rfl | hw
  · apply (qr_sat ..).mpr; simp [t,p,unit]
  · apply sat M t 0 p _ _ _ hw
    · intro a b; left; simp [t]
    · intro a b; by_cases ha : a = l
      · subst a; right; by_cases hb : b = l <;> simp [p,key,unit,Pi.single_apply,hb]
      · left; simp [t,ha]
lemma pair_fe {A B C} (M : Arr A B C) (i : Fin A) (j : Fin B) (l : Fin C) : Feasible (insert (QL C i j) (insert (QR A B l) (sample M))) ↔ M i j l = true := by
  let Y := insert (QL C i j) (insert (QR A B l) (sample M))
  constructor
  · intro h
    have sub : sample M ⊆ Y := fun w hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    obtain ⟨t,s,p,ok⟩ := norm M Y sub h
    have hl := (ql_sat ..).mp (ok _ (Finset.mem_insert_self _ _))
    have hr := (qr_sat ..).mp (ok _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have each (a : Idx A B C) := ok _ (sub (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    have rr (b : Fin C) := each (.route l b)
    simp only [pt,D_apply,info_test,dot_unit,map_zero,hr.1,zero_ne_one,false_or] at rr
    have ep : p = unit (some l) := by
      funext q; cases q with
      | none => simpa [key,unit,Pi.single_apply] using (rr l).symm
      | some b => by_cases hb : b = l
                  · subst b; simpa [unit] using Fcases _ hr.2
                  · simpa [key,hb,unit,Pi.single_apply] using (rr b).symm
    have inf := each (.info i j)
    simp only [pt,D_apply,info_test,dot_unit,hl.1,zero_ne_one,false_or,ep,dot_pick] at inf
    by_contra! hf
    exact hl.2 (by simpa [pay,hf] using inf)
  · intro hm
    let t : Row (Tag A C) := fun x => if x = .inl i ∨ x = .inr l then 0 else 1
    let s : Row (Src B) := fun b => if M i b l then 1 else 0
    let p : Row (Pay C) := unit (some l)
    refine ⟨D t s p, fun w hw => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply (ql_sat ..).mpr; simp [t,s,hm]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · apply (qr_sat ..).mpr; simp [t,p,unit]
    · apply sat M t s p _ _ _ hw
      · intro a b; by_cases ha : a = i
        · subst a; right; rw [show p = unit (some l) from rfl,dot_pick]; rfl
        · left; simp [t,ha]
      · intro a b; by_cases ha : a = l
        · subst a; right; by_cases hb : b = l <;> simp [p,key,unit,Pi.single_apply,hb]
        · left; simp [t,ha]

noncomputable def detector {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) : K →ₗ[ZMod 2] V :=
  LinearMap.pi ![(f 0).comp (LinearMap.mulRight _ (u 0)),
    (f 0).comp (LinearMap.mulRight _ (u 1)), (f 1).comp (LinearMap.mulRight _ (u 0)),
    (f 1).comp (LinearMap.mulRight _ (u 1))]

theorem detector_apply {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) :
    detector u f x = ![f 0 (x*u 0), f 0 (x*u 1), f 1 (x*u 0), f 1 (x*u 1)] := by
  ext i
  fin_cases i <;> rfl

abbrev IJ := Fin 1 × Fin 2

def named (v : V) (i j : IJ) : ZMod 2 :=
  ![![v 0, v 1], ![v 2, v 3]] i.2 j.2

noncomputable def oneMinor (v : V) (J : Finset IJ) : ZMod 2 :=
  Matrix.det (Matrix.of (named v) |>.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))

theorem all_minors : ∀ v : V,
    (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter
       (fun J => J.image Prod.fst = Finset.univ)), oneMinor v J) ≠ 0 ↔ detects v := by
  unfold detects
  decide

def pack (H : Matrix IJ IJ (ZMod 2)) : V :=
  ![H (0,0) (0,0), H (0,0) (0,1), H (0,1) (0,0), H (0,1) (0,1)]

theorem named_pack (H : Matrix IJ IJ (ZMod 2)) : Matrix.of (named (pack H)) = H := by
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl

theorem minor_iff (H : Matrix IJ IJ (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset IJ).powerset.filter (fun J => J.image Prod.fst = U)),
        Matrix.det (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0)
      ↔ detects (pack H) := by
  have h := all_minors (pack H)
  simp only [oneMinor, named_pack] at h
  constructor
  · rintro ⟨U, hU, hsum⟩
    have he : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      apply Finset.eq_univ_of_forall
      intro x
      rwa [Subsingleton.elim x a]
    exact h.mp (he ▸ hsum)
  · intro hp
    exact ⟨Finset.univ, Finset.univ_nonempty, h.mpr hp⟩

theorem embed {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {A B C k : ℕ} (hk : Module.finrank (ZMod 2) K = k) (h : 2*(5+A+B+2*C) ≤ k) :
    ∃ (em : W A B C →ₗ[ZMod 2] K) (g : K), Function.Injective em ∧
      Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)) := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hdim : P.dim = k := by
    rw [← hk, Module.finrank_eq_card_basis P.basis, Fintype.card_fin]
  let n := 5+A+B+2*C
  have hn : n + n ≤ P.dim := by omega
  have fW : Module.finrank (ZMod 2) (W A B C) = n := by
    simp [W, E, Row, V, Tag, Src, Pay, Module.finrank_prod, Module.finrank_pi_fintype]
    omega
  let c : W A B C ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [fW, Module.finrank_fin_fun])
  let low : Fin n → Fin P.dim := fun i => ⟨i.val, by omega⟩
  let em0 : (Fin n → ZMod 2) →ₗ[ZMod 2] K := Fintype.linearCombination (ZMod 2) (fun i => P.basis (low i))
  let em := em0.comp c.toLinearMap
  let g := P.gen ^ n
  refine ⟨em, g, ?_⟩
  have key : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)) := by
    let idx : Fin n ⊕ Fin n → Fin P.dim :=
      Sum.elim low (fun i => ⟨n + i.val, by omega⟩)
    have idxinj : Function.Injective idx := by
      rintro (a | a) (b | b) h
      · have := congrArg Fin.val h
        exact congrArg Sum.inl (Fin.ext this)
      · have := congrArg Fin.val h
        simp only [idx, low, Sum.elim_inl, Sum.elim_inr] at this
        omega
      · have := congrArg Fin.val h
        simp only [idx, low, Sum.elim_inl, Sum.elim_inr] at this
        omega
      · have := congrArg Fin.val h
        simp only [idx, Sum.elim_inr] at this
        exact congrArg Sum.inr (Fin.ext (by omega))
    have li : LinearIndependent (ZMod 2) (fun j => P.basis (idx j)) :=
      P.basis.linearIndependent.comp idx idxinj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [LinearMap.mem_ker, LinearMap.coprod_apply] at hxy
    have hs : ∑ j, (Sum.elim (c x) (c y) j) • P.basis (idx j) = 0 := by
      rw [Fintype.sum_sum_type]
      rw [← hxy]
      congr 1
      change _ = g * em0 (c y)
      simp only [em0, Fintype.linearCombination_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [idx, low, g, Sum.elim_inr, mul_smul_comm, P.basis_eq_pow, pow_add]
    have z := Fintype.linearIndependent_iff.mp li _ hs
    have hx : c x = 0 := funext (fun i => z (Sum.inl i))
    have hy : c y = 0 := funext (fun i => z (Sum.inr i))
    rw [c.map_eq_zero_iff] at hx hy
    rw [hx, hy]
    rfl
  refine ⟨?_, key⟩
  intro x y h
  have := key (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using h)
  exact (Prod.mk.inj this).1

theorem realize {K : Type} [Field K] [Algebra (ZMod 2) K] {A B C : ℕ}
    (em : W A B C →ₗ[ZMod 2] K) (g : K)
    (inj : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)))
    (L : W A B C →ₗ[ZMod 2] V) :
    ∃ (u : Fin 2 → K) (f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2)), ∀ w, detector u f (em w) = L w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr inj)
  have left : ∀ x, π (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em) x) = x :=
    fun x => LinearMap.congr_fun hπ x
  let f : Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun a =>
    (LinearMap.coprod ((LinearMap.proj (if a = 0 then 0 else 2)).comp L)
      ((LinearMap.proj (if a = 0 then 1 else 3)).comp L)).comp π
  refine ⟨![1, g], f, fun w => ?_⟩
  have e1 : π (em w) = (w, 0) := by
    have := left (w, 0)
    simpa using this
  have e2 : π (g * em w) = (0, w) := by
    have := left (0, w)
    simpa using this
  rw [detector_apply]
  have m1 : em w * ![1, g] 0 = em w := by simp
  have m2 : em w * ![1, g] 1 = g * em w := by simp [mul_comm]
  rw [m1, m2]
  ext i
  fin_cases i <;> simp [f, e1, e2]


end PEqualNP.Outside.L_meta_59381

open PEqualNP.Outside.L_meta_59381 in
theorem PEqualNP.Outside.L_meta_59381 : (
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
  k % 2 = 1 → ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    2*(5+a+b+2*c) ≤ k →
    ∃ (L : Fin a × Fin b → K) (R : Fin c → K),
      Function.Injective L ∧ Function.Injective R ∧ (∀ s t, L s ≠ R t) ∧
      (∀ s, L s ≠ 0) ∧ (∀ t, R t ≠ 0) ∧
      ∀ M : (Fin a × Fin b) → Fin c → Bool, ∃ Z : Finset K,
        (0 : K) ∉ Z ∧ Z.card = 10+6*(1+a+b+2*c)+a*b+c^2 ∧
        (∀ s, L s ∉ Z) ∧ (∀ t, R t ∉ Z) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          serves basis bit Z ∧ (∀ s, serves basis bit (insert (L s) Z)) ∧
          (∀ t, serves basis bit (insert (R t) Z)) ∧ ∀ s t,
          (serves basis bit (insert (L s) (insert (R t) Z)) ↔ M s t = true)) := by
  classical
  intro nonlinear depths fits F K _ _ _ _ k serves odd A B C hA hB hC hk
  obtain ⟨em,g,eminj,shift⟩ := embed (K := K) (A := A) (B := B) (C := C) rfl hk
  let z : W A B C → K := fun w => (em w)⁻¹
  have inj : Function.Injective z := inv_injective.comp eminj
  have nz (w : W A B C) (hw : w ≠ 0) : z w ≠ 0 := by
    intro h
    exact hw (eminj ((inv_eq_zero.mp h).trans (map_zero em).symm))
  let q (ij : Fin A × Fin B) := QL C ij.1 ij.2
  let u := QR A B (C := C)
  have nx (i) : q i ≠ 0 := by simp [q,QL,Prod.ext_iff,unit_ne]
  have ny (j) : u j ≠ 0 := by simp [u,QR,Prod.ext_iff,unit_ne]
  refine ⟨z ∘ q,z ∘ u,inj.comp ?_,inj.comp ?_,fun s t => inj.ne ?_,fun i => nz _ (nx i),fun j => nz _ (ny j),?_⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simpa [q,QL,unit_inj.eq_iff] using h
  · intro l l' h
    simpa [u,QR,unit_inj.eq_iff] using h
  · simp [q,u,QL,QR,unit_inj.eq_iff]
  intro M
  let T : Arr A B C := fun i j l => M (i,j) l
  let S := sample T
  have ns : ∀ w ∈ S, w ≠ 0 := by
    intro w hw; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show w ∈ Finset.univ.image (pt T) from hw); exact pt_ne _ _
  have out (w) (h : w ∉ S) : z w ∉ S.image z := by
    intro hw; obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hw; exact h (inj e ▸ hv)
  refine ⟨S.image z,?_,(Finset.card_image_of_injective _ inj).trans (sample_card T),fun ij => out _ (ql_out T ij.1 ij.2),fun l => out _ (qr_out T l),?_⟩
  · intro h; obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h; exact nz _ (ns _ hw) e
  intro basis bit hbit
  have spec (Y : Finset (W A B C)) (hY : ∀ w ∈ Y, w ≠ 0) : serves basis bit (Y.image z) ↔ Feasible Y := by
    have h0 : (0 : K) ∉ Y.image (fun w => (em w)⁻¹) := by
      intro h
      obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h
      exact nz w (hY w hw) e
    have char : serves basis bit (Y.image (fun w => (em w)⁻¹)) ↔ _ :=
      PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 (Y.image (fun w => (em w)⁻¹)) h0
    rw [char]
    constructor
    · rintro ⟨u, f, hh⟩
      refine ⟨(PEqualNP.Outside.L_meta_59381.detector (fun j => u (0,j)) (fun i => f (0,i))).comp em, ?_⟩
      intro w hw
      have h1 := (PEqualNP.Outside.L_meta_59381.minor_iff _).mp
        (hh _ (Finset.mem_image_of_mem _ hw))
      rw [LinearMap.comp_apply, PEqualNP.Outside.L_meta_59381.detector_apply]
      simpa only [PEqualNP.Outside.L_meta_59381.pack, inv_inv] using h1
    · rintro ⟨L, hL⟩
      obtain ⟨u, f, huf⟩ := PEqualNP.Outside.L_meta_59381.realize em g shift L
      refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      apply (PEqualNP.Outside.L_meta_59381.minor_iff _).mpr
      have h1 := hL w hw
      rw [← huf w, PEqualNP.Outside.L_meta_59381.detector_apply] at h1
      simpa only [PEqualNP.Outside.L_meta_59381.pack, inv_inv] using h1
  have nn {a : W A B C} {S' : Finset (W A B C)} (ha : a ≠ 0) (hn : ∀ b ∈ S', b ≠ 0) : ∀ b ∈ insert a S', b ≠ 0 := by
    intro b hb; rcases Finset.mem_insert.mp hb with rfl | hb; exact ha; exact hn _ hb
  obtain ⟨L,hL⟩ := right_fe T (⟨0,hC⟩ : Fin C)
  refine ⟨(spec S ns).mpr ⟨L,fun w hw => hL w (Finset.mem_insert_of_mem hw)⟩,?_,?_,?_⟩
  · intro ij; simpa only [Finset.image_insert,Function.comp_apply] using (spec _ (nn (nx ij) ns)).mpr (left_fe T ij.1 ij.2)
  · intro l; simpa only [Finset.image_insert,Function.comp_apply] using (spec _ (nn (ny l) ns)).mpr (right_fe T l)
  · intro ij l; simpa only [Finset.image_insert,Function.comp_apply] using (spec _ (nn (nx ij) (nn (ny l) ns))).trans (pair_fe T ij.1 ij.2 l)
