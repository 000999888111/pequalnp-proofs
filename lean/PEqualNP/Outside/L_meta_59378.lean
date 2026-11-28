import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59378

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

abbrev Row (r : ℕ) := Fin r → ZMod 2
abbrev E (r : ℕ) := Row r × Row r × Row r
abbrev W (r : ℕ) := V × E r
abbrev Arr (r : ℕ) := Fin r → Fin r → Row r

def unit {r : ℕ} (i : Fin r) : Row r := Pi.single i 1

theorem unit_ne {r : ℕ} (i : Fin r) : unit i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unit] at this

theorem unit_inj {r : ℕ} : Function.Injective (unit (r := r)) := by
  intro i j h
  by_contra hne
  have := congrFun h i
  simp [unit, hne] at this

def fr (r : ℕ) : Finset (W r) := visible.image (fun v => (v, 0))
def padT (r : ℕ) : Finset (W r) :=
  (Nb ×ˢ (Finset.univ : Finset (Fin r))).image (fun x => (x.1, (unit x.2, 0, 0)))
def padS (r : ℕ) : Finset (W r) :=
  (Na ×ˢ (Finset.univ : Finset (Fin r))).image (fun x => (x.1, (0, unit x.2, 0)))
def padP (r : ℕ) : Finset (W r) :=
  (Na ×ˢ (Finset.univ : Finset (Fin r))).image (fun x => (x.1, (0, 0, unit x.2)))
def gen {r : ℕ} (M : Arr r) : Finset (W r) :=
  (Finset.univ : Finset (Fin r × Fin r)).image (fun x => (va, (unit x.1, unit x.2, M x.1 x.2)))

def sample {r : ℕ} (M : Arr r) : Finset (W r) := fr r ∪ padT r ∪ padS r ∪ padP r ∪ gen M

theorem mem_sample {r : ℕ} (M : Arr r) (w : W r) : w ∈ sample M ↔
    (∃ v, detects v ∧ w = (v, 0)) ∨
    (∃ v i, v ∈ Nb ∧ w = (v, (unit i, 0, 0))) ∨
    (∃ v i, v ∈ Na ∧ w = (v, (0, unit i, 0))) ∨
    (∃ v i, v ∈ Na ∧ w = (v, (0, 0, unit i))) ∨
    (∃ t i, w = (va, (unit t, unit i, M t i))) := by
  simp only [sample, fr, padT, padS, padP, gen, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, and_true, true_and, Prod.exists, mem_visible, or_assoc]
  simp only [eq_comm]

theorem sample_card {r : ℕ} (M : Arr r) : (sample M).card = 10+18*r+r^2 := by
  have c1 : (fr r).card = 10 := by
    rw [fr, Finset.card_image_of_injective, card_visible]
    intro a b h
    exact (Prod.mk.inj h).1
  have c2 : (padT r).card = 6 * r := by
    rw [padT, Finset.card_image_of_injective, Finset.card_product, card_Nb, Finset.card_univ,
      Fintype.card_fin]
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, unit_inj h.2.1]
  have c3 : (padS r).card = 6 * r := by
    rw [padS, Finset.card_image_of_injective, Finset.card_product, card_Na, Finset.card_univ,
      Fintype.card_fin]
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, unit_inj h.2.2.1]
  have c4 : (padP r).card = 6 * r := by
    rw [padP, Finset.card_image_of_injective, Finset.card_product, card_Na, Finset.card_univ,
      Fintype.card_fin]
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, unit_inj h.2.2.2]
  have c5 : (gen M).card = r * r := by
    rw [gen, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Prod.mk.injEq] at h
    rw [unit_inj h.2.1, unit_inj h.2.2.1]
  have d1 : Disjoint (fr r) (padT r) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [fr, padT, Finset.mem_image] at h1 h2
    obtain ⟨v, _, rfl⟩ := h1
    obtain ⟨x, _, h⟩ := h2
    exact unit_ne x.2 (congrArg (fun z : W r => z.2.1) h)
  have d2 : Disjoint (fr r ∪ padT r) (padS r) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [fr, padT, padS, Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨x, _, rfl⟩ := h2
    rcases h1 with ⟨v, _, h⟩ | ⟨y, _, h⟩
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.1) h).symm
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.1) h).symm
  have d3 : Disjoint (fr r ∪ padT r ∪ padS r) (padP r) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [fr, padT, padS, padP, Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨x, _, rfl⟩ := h2
    rcases h1 with (⟨v, _, h⟩ | ⟨y, _, h⟩) | ⟨y, _, h⟩
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.2) h).symm
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.2) h).symm
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.2) h).symm
  have d4 : Disjoint (fr r ∪ padT r ∪ padS r ∪ padP r) (gen M) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [fr, padT, padS, padP, gen, Finset.mem_union, Finset.mem_image] at h1 h2
    obtain ⟨x, _, rfl⟩ := h2
    rcases h1 with ((⟨v, _, h⟩ | ⟨y, _, h⟩) | ⟨y, _, h⟩) | ⟨y, _, h⟩
    · exact unit_ne x.1 (congrArg (fun z : W r => z.2.1) h).symm
    · exact unit_ne x.2 (congrArg (fun z : W r => z.2.2.1) h).symm
    · exact unit_ne x.1 (congrArg (fun z : W r => z.2.1) h).symm
    · exact unit_ne x.1 (congrArg (fun z : W r => z.2.1) h).symm
  rw [sample, Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
    Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, c2, c3, c4, c5]
  ring

theorem sample_ne {r : ℕ} (M : Arr r) (w : W r) (h : w ∈ sample M) : w ≠ 0 := by
  intro h0
  subst h0
  rcases (mem_sample M 0).mp h with ⟨v, hv, e⟩ | ⟨v, i, _, e⟩ | ⟨v, i, _, e⟩ | ⟨v, i, _, e⟩ | ⟨t, i, e⟩
  · have : (0 : V) = v := (Prod.mk.inj e).1
    exact zero_blind (this ▸ hv)
  · exact unit_ne i (congrArg (fun z : W r => z.2.1) e).symm
  · exact unit_ne i (congrArg (fun z : W r => z.2.2.1) e).symm
  · exact unit_ne i (congrArg (fun z : W r => z.2.2.2) e).symm
  · exact unit_ne t (congrArg (fun z : W r => z.2.1) e).symm

def query {r : ℕ} (t i : Fin r) (q : Row r) : W r := (vw, (unit t, unit i, q))

theorem query_ne {r : ℕ} (t i : Fin r) (q : Row r) : query t i q ≠ 0 := by
  intro h
  exact unit_ne t (congrArg (fun z : W r => z.2.1) h)

theorem query_not_mem {r : ℕ} (M : Arr r) (t i : Fin r) (q : Row r) : query t i q ∉ sample M := by
  intro h
  rcases (mem_sample M _).mp h with ⟨v, _, e⟩ | ⟨v, j, _, e⟩ | ⟨v, j, _, e⟩ | ⟨v, j, _, e⟩ | ⟨s, j, e⟩
  · exact unit_ne t (congrArg (fun z : W r => z.2.1) e)
  · exact unit_ne i (congrArg (fun z : W r => z.2.2.1) e)
  · exact unit_ne t (congrArg (fun z : W r => z.2.1) e)
  · exact unit_ne t (congrArg (fun z : W r => z.2.1) e)
  · have : vw = va := congrArg (fun z : W r => z.1) e
    exact vw_blind (this ▸ va_vis)

def Feasible {r : ℕ} (Y : Finset (W r)) : Prop :=
  ∃ L : W r →ₗ[ZMod 2] V, ∀ w ∈ Y, detects (L w)

def form {r : ℕ} (c : Fin r → ZMod 2) : Row r →ₗ[ZMod 2] ZMod 2 :=
  ∑ j, (c j) • LinearMap.proj j

theorem form_unit {r : ℕ} (c : Fin r → ZMod 2) (i : Fin r) : form c (unit i) = c i := by
  simp [form, unit, Pi.single_apply]

def witness {r : ℕ} (M : Arr r) (t c : Fin r) (lam : ZMod 2) : W r →ₗ[ZMod 2] V :=
  let tag : W r →ₗ[ZMod 2] Row r := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  let src : W r →ₗ[ZMod 2] Row r :=
    (LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  let pay : W r →ₗ[ZMod 2] Row r :=
    (LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  let beta := (form (fun s => if s = t then 0 else 1)).comp tag
  let mu := lam • ((form (fun j => M t j c)).comp src + (LinearMap.proj c).comp pay)
  LinearMap.fst _ _ _ + beta.smulRight vb + mu.smulRight va

theorem witness_apply {r : ℕ} (M : Arr r) (t c : Fin r) (lam : ZMod 2) (v : V) (a b p : Row r) :
    witness M t c lam (v, (a, b, p)) =
      v + (form (fun s => if s = t then 0 else 1) a) • vb +
        (lam * (form (fun j => M t j c) b + p c)) • va := rfl

theorem zmod_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem add_self2 : ∀ x : ZMod 2, x + x = 0 := by decide

theorem smul_va (x : ZMod 2) : x • va = 0 ∨ x • va = va := by
  rcases zmod_cases x with h | h <;> simp [h]

theorem witness_sample {r : ℕ} (M : Arr r) (t c : Fin r) (lam : ZMod 2) :
    ∀ w ∈ sample M, detects (witness M t c lam w) := by
  intro w hw
  have padA : ∀ v ∈ Na, ∀ x : ZMod 2, detects (v + x • va) := by
    intro v hv x
    rcases zmod_cases x with h | h
    · simpa [h] using ((mem_Na v).mp hv).1
    · simpa [h] using ((mem_Na v).mp hv).2
  rcases (mem_sample M w).mp hw with ⟨v, hv, rfl⟩ | ⟨v, i, hv, rfl⟩ | ⟨v, i, hv, rfl⟩ |
      ⟨v, i, hv, rfl⟩ | ⟨s, j, rfl⟩
  · have e : ((v, 0) : W r) = (v, (0, 0, 0)) := rfl
    rw [e, witness_apply]
    simpa using hv
  · rw [witness_apply]
    simp only [map_zero, Pi.zero_apply, add_zero, mul_zero, zero_smul, form_unit]
    split_ifs
    · simpa using ((mem_Nb v).mp hv).1
    · simpa using ((mem_Nb v).mp hv).2
  · rw [witness_apply]
    simp only [map_zero, zero_smul, add_zero, Pi.zero_apply]
    exact padA v hv _
  · rw [witness_apply]
    simp only [map_zero, zero_smul, add_zero, zero_add]
    exact padA v hv _
  · rw [witness_apply]
    simp only [form_unit]
    by_cases h : s = t
    · subst h
      simp only [if_true, zero_smul, add_zero, add_self2, mul_zero]
      exact va_vis
    · simp only [if_neg h, one_smul]
      exact va_b _ (smul_va _)

theorem sample_feasible {r : ℕ} (hr : 0 < r) (M : Arr r) : Feasible (sample M) :=
  ⟨witness M ⟨0, hr⟩ ⟨0, hr⟩ 0, witness_sample M _ _ _⟩

theorem query_feasible {r : ℕ} (M : Arr r) (t i : Fin r) (q : Row r) (hq : q ≠ M t i) :
    Feasible (insert (query t i q) (sample M)) := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hq
  refine ⟨witness M t c 1, ?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · rw [query, witness_apply]
    simp only [form_unit, if_true, zero_smul, add_zero, one_mul]
    have h1 : M t i c + q c = 1 := by
      have k : ∀ x y : ZMod 2, x ≠ y → y + x = 1 := by decide
      exact k _ _ hc
    rw [h1, one_smul]
    exact vw_a
  · exact witness_sample M t c 1 w hw

theorem query_infeasible {r : ℕ} (M : Arr r) (t i : Fin r) :
    ¬ Feasible (insert (query t i (M t i)) (sample M)) := by
  rintro ⟨L0, h0⟩
  let A : V →ₗ[ZMod 2] V := L0.comp (LinearMap.inl _ _ _)
  have hA : ∀ v, detects v → detects (A v) := by
    intro v hv
    exact h0 (v, 0) (Finset.mem_insert_of_mem ((mem_sample M _).mpr (Or.inl ⟨v, hv, rfl⟩)))
  have inj := preserve_injective A hA
  let e : V ≃ₗ[ZMod 2] V := LinearEquiv.ofInjectiveEndo A inj
  have es : ∀ v, detects v → detects (e.symm v) := by
    intro v hv
    have himg : visible.image A = visible := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact (mem_visible _).mpr (hA x ((mem_visible _).mp hx))
      · rw [Finset.card_image_of_injective _ inj]
    have : v ∈ visible.image A := himg.symm ▸ (mem_visible v).mpr hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp this
    have : e.symm (A x) = x := e.symm_apply_apply x
    rw [this]
    exact (mem_visible _).mp hx
  let L : W r →ₗ[ZMod 2] V := e.symm.toLinearMap.comp L0
  have h : ∀ w ∈ insert (query t i (M t i)) (sample M), detects (L w) :=
    fun w hw => es _ (h0 w hw)
  have hs : ∀ w ∈ sample M, detects (L w) := fun w hw => h w (Finset.mem_insert_of_mem hw)
  have split : ∀ (v : V) (x : E r), L (v, x) = v + L (0, x) := by
    intro v x
    have : ((v, x) : W r) = (v, 0) + (0, x) := by simp
    rw [this, map_add]
    congr 1
    exact e.symm_apply_apply v
  let G : E r →ₗ[ZMod 2] V := L.comp (LinearMap.inr _ _ _)
  have hG : ∀ x : E r, L (0, x) = G x := fun _ => rfl
  have fT : G (unit t, 0, 0) = 0 ∨ G (unit t, 0, 0) = vb := by
    apply forced_b
    intro v hv
    rw [← hG, ← split]
    exact hs _ ((mem_sample M _).mpr (Or.inr (Or.inl ⟨v, t, hv, rfl⟩)))
  have fS : G (0, unit i, 0) = 0 ∨ G (0, unit i, 0) = va := by
    apply forced_a
    intro v hv
    rw [← hG, ← split]
    exact hs _ ((mem_sample M _).mpr (Or.inr (Or.inr (Or.inl ⟨v, i, hv, rfl⟩))))
  have fP : ∀ j, G (0, 0, unit j) = 0 ∨ G (0, 0, unit j) = va := by
    intro j
    apply forced_a
    intro v hv
    rw [← hG, ← split]
    exact hs _ ((mem_sample M _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, j, hv, rfl⟩)))))
  have closed : ∀ x y : V, (x = 0 ∨ x = va) → (y = 0 ∨ y = va) → x + y = 0 ∨ x + y = va := by
    intro x y hx hy
    have two : va + va = 0 := by decide +kernel
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [two]
  let P : Row r →ₗ[ZMod 2] V :=
    G.comp ((LinearMap.inr _ _ _).comp (LinearMap.inr _ _ _))
  have hP : ∀ p : Row r, P p = 0 ∨ P p = va := by
    intro p
    have decomp : p = ∑ j, (p j) • unit j := by
      ext k
      simp [unit, Pi.single_apply]
    rw [decomp, map_sum]
    refine Finset.sum_induction _ (fun x => x = 0 ∨ x = va) closed (Or.inl rfl) ?_
    intro j _
    rw [map_smul]
    rcases zmod_cases (p j) with h | h
    · exact Or.inl (by rw [h, zero_smul])
    · rw [h, one_smul]
      exact fP j
  have fx : G (0, unit i, M t i) = 0 ∨ G (0, unit i, M t i) = va := by
    have d : ((0, unit i, M t i) : E r) = (0, unit i, 0) + (0, 0, M t i) := by simp
    rw [d, map_add]
    exact closed _ _ fS (hP (M t i))
  have total : ∀ v : V, L (v, (unit t, unit i, M t i)) =
      v + G (unit t, 0, 0) + G (0, unit i, M t i) := by
    intro v
    rw [split, hG, add_assoc, ← map_add]
    congr 2
    simp
  have g := hs _ ((mem_sample M _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, i, rfl⟩)))))
  have k := h _ (Finset.mem_insert_self (query t i (M t i)) _)
  unfold query at k
  rw [total] at g k
  exact clash _ _ fT fx g k

theorem shatter {r b : ℕ} (hr : 0 < r) {K : Type} [DecidableEq K] (z : W r → K)
    (zinj : Function.Injective z) (zero : K) (hz0 : ∀ w, w ≠ 0 → z w ≠ zero)
    (serves : Finset K → Prop)
    (spec : ∀ Y : Finset (W r), (∀ w ∈ Y, w ≠ 0) → (serves (Y.image z) ↔ Feasible Y))
    (encode : Finset K → Fin (2^b)) (decode : Fin (2^b) → K → Prop)
    (hyp : ∀ Z : Finset K, zero ∉ Z → Z.card = 10+18*r+r^2 →
      serves Z → ∀ y : K, y ≠ zero → y ∉ Z →
        (decode (encode Z) y ↔ serves (insert y Z))) :
    r^3 ≤ b := by
  have use : ∀ (M : Arr r) (t i : Fin r) (q : Row r),
      (decode (encode ((sample M).image z)) (z (query t i q)) ↔
        Feasible (insert (query t i q) (sample M))) := by
    intro M t i q
    have h1 : zero ∉ (sample M).image z := by
      intro h
      obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h
      exact hz0 w (sample_ne M w hw) e
    have h2 : ((sample M).image z).card = 10+18*r+r^2 := by
      rw [Finset.card_image_of_injective _ zinj, sample_card]
    have h3 := (spec _ (sample_ne M)).mpr (sample_feasible hr M)
    have h4 : z (query t i q) ∉ (sample M).image z := by
      intro h
      obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h
      exact query_not_mem M t i q (zinj e ▸ hw)
    rw [hyp _ h1 h2 h3 _ (hz0 _ (query_ne t i q)) h4, ← Finset.image_insert]
    apply spec
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact query_ne t i q
    · exact sample_ne M w hw
  have inj : Function.Injective (fun M : Arr r => encode ((sample M).image z)) := by
    intro M M' he
    change encode ((sample M).image z) = encode ((sample M').image z) at he
    funext t i
    by_contra hne
    have a := (use M t i (M' t i)).mpr (query_feasible M t i _ (Ne.symm hne))
    rw [he] at a
    exact query_infeasible M' t i ((use M' t i (M' t i)).mp a)
  have card := Fintype.card_le_of_injective _ inj
  have e : Fintype.card (Arr r) = 2^(r^3) := by
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [e, Fintype.card_fin] at card
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp card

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
    {r k : ℕ} (hk : Module.finrank (ZMod 2) K = k) (h : 2*(4+3*r) ≤ k) :
    ∃ (em : W r →ₗ[ZMod 2] K) (g : K), Function.Injective em ∧
      Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)) := by
  let P := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K
  have hdim : P.dim = k := by
    rw [← hk, Module.finrank_eq_card_basis P.basis, Fintype.card_fin]
  let n := 4+3*r
  have hn : n + n ≤ P.dim := by omega
  have fW : Module.finrank (ZMod 2) (W r) = n := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  let c : W r ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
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

theorem realize {K : Type} [Field K] [Algebra (ZMod 2) K] {r : ℕ}
    (em : W r →ₗ[ZMod 2] K) (g : K)
    (inj : Function.Injective (em.coprod ((LinearMap.mulLeft (ZMod 2) g).comp em)))
    (L : W r →ₗ[ZMod 2] V) :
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

end PEqualNP.Outside.L_meta_59378

theorem PEqualNP.Outside.L_meta_59378 : (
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
  k % 2 = 1 → ∀ r : ℕ, 0 < r → 2*(4+3*r) ≤ k →
    ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
      ∀ (b : ℕ) (encode : Finset K → Fin (2^b)) (decode : Fin (2^b) → K → Prop),
        (∀ Z : Finset K, (0 : K) ∉ Z → Z.card = 10+18*r+r^2 →
          serves basis bit Z → ∀ z : K, z ≠ 0 → z ∉ Z →
            (decode (encode Z) z ↔ serves basis bit (insert z Z))) →
          r^3 ≤ b
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd r hr hk basis bit hbit b encode decode hyp
  obtain ⟨em, g, eminj, shift⟩ :=
    PEqualNP.Outside.L_meta_59378.embed (K := K) (r := r) (k := k) rfl hk
  have nz : ∀ w : PEqualNP.Outside.L_meta_59378.W r, w ≠ 0 → (em w)⁻¹ ≠ 0 := by
    intro w hw h
    rw [inv_eq_zero] at h
    exact hw (eminj (h.trans (map_zero em).symm))
  refine PEqualNP.Outside.L_meta_59378.shatter hr (K := K) (fun w => (em w)⁻¹)
    (inv_injective.comp eminj) 0 nz
    (serves basis bit) ?_ encode decode hyp
  intro Y hY
  have h0 : (0 : K) ∉ Y.image (fun w => (em w)⁻¹) := by
    intro h
    obtain ⟨w, hw, e⟩ := Finset.mem_image.mp h
    exact nz w (hY w hw) e
  have char : serves basis bit (Y.image (fun w => (em w)⁻¹)) ↔ _ :=
    PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 (Y.image (fun w => (em w)⁻¹)) h0
  rw [char]
  constructor
  · rintro ⟨u, f, hh⟩
    refine ⟨(PEqualNP.Outside.L_meta_59378.detector (fun j => u (0,j)) (fun i => f (0,i))).comp em, ?_⟩
    intro w hw
    have h1 := (PEqualNP.Outside.L_meta_59378.minor_iff _).mp
      (hh _ (Finset.mem_image_of_mem _ hw))
    rw [LinearMap.comp_apply, PEqualNP.Outside.L_meta_59378.detector_apply]
    simpa only [PEqualNP.Outside.L_meta_59378.pack, inv_inv] using h1
  · rintro ⟨L, hL⟩
    obtain ⟨u, f, huf⟩ := PEqualNP.Outside.L_meta_59378.realize em g shift L
    refine ⟨(fun j => u j.2), (fun i => f i.2), ?_⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    apply (PEqualNP.Outside.L_meta_59378.minor_iff _).mpr
    have h1 := hL w hw
    rw [← huf w, PEqualNP.Outside.L_meta_59378.detector_apply] at h1
    simpa only [PEqualNP.Outside.L_meta_59378.pack, inv_inv] using h1
