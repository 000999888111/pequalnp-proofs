import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61222

open Classical

abbrev V (p : ℕ) := Fin (p + 1) × Fin 3
abbrev C (p : ℕ) := V p → Fin 3

def Ext {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (G : SimpleGraph (V p)) : Prop :=
  (∀ i a b, a ≠ b → G.Adj (i, a) (i, b)) ∧
  (∀ i a, G.Adj (par i, a) (i.succ, σ i a))

def IsLegal {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (c : C p) : Prop :=
  (∀ a, c (0, a) = a) ∧
  (∀ i, Function.Injective (fun a => c (i, a))) ∧
  (∀ i a, c (par i, a) ≠ c (i.succ, σ i a))

noncomputable def legalSet {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3)) :
    Finset (C p) :=
  Finset.univ.filter (IsLegal par σ)

noncomputable def partOf {p : ℕ} (c : C p) (a : Fin 3) : Finset (V p) :=
  Finset.univ.filter (fun v : V p => c v = a)

def Works {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (F : Finset (Finset (V p))) : Prop :=
  ∀ G : SimpleGraph (V p), Ext par σ G →
    ((∃ c : C p, ∀ x y, G.Adj x y → c x ≠ c y) ↔
     ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
       ∃ b : V p → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)

def cyc1 (x : Fin 3) : Fin 3 := ⟨(x.val + 1) % 3, by omega⟩
def cyc2 (x : Fin 3) : Fin 3 := ⟨(x.val + 2) % 3, by omega⟩
def stepColor (b : Bool) (x : Fin 3) : Fin 3 := if b then cyc1 x else cyc2 x

lemma derangement_unique (u fc fd : Fin 3 → Fin 3) (a : Fin 3)
    (hu : Function.Injective u) (hfc : Function.Injective fc) (hfd : Function.Injective fd)
    (hc_ne : ∀ x, fc x ≠ u x) (hd_ne : ∀ x, fd x ≠ u x)
    (hiff : ∀ x, fc x = a ↔ fd x = a) :
    ∀ x, fc x = fd x := by
  have hu01 : (u 0).val ≠ (u 1).val := fun h => by have := hu (Fin.ext h); omega
  have hu02 : (u 0).val ≠ (u 2).val := fun h => by have := hu (Fin.ext h); omega
  have hu12 : (u 1).val ≠ (u 2).val := fun h => by have := hu (Fin.ext h); omega
  have hc01 : (fc 0).val ≠ (fc 1).val := fun h => by have := hfc (Fin.ext h); omega
  have hc02 : (fc 0).val ≠ (fc 2).val := fun h => by have := hfc (Fin.ext h); omega
  have hc12 : (fc 1).val ≠ (fc 2).val := fun h => by have := hfc (Fin.ext h); omega
  have hd01 : (fd 0).val ≠ (fd 1).val := fun h => by have := hfd (Fin.ext h); omega
  have hd02 : (fd 0).val ≠ (fd 2).val := fun h => by have := hfd (Fin.ext h); omega
  have hd12 : (fd 1).val ≠ (fd 2).val := fun h => by have := hfd (Fin.ext h); omega
  have hcu0 : (fc 0).val ≠ (u 0).val := fun h => hc_ne 0 (Fin.ext h)
  have hcu1 : (fc 1).val ≠ (u 1).val := fun h => hc_ne 1 (Fin.ext h)
  have hcu2 : (fc 2).val ≠ (u 2).val := fun h => hc_ne 2 (Fin.ext h)
  have hdu0 : (fd 0).val ≠ (u 0).val := fun h => hd_ne 0 (Fin.ext h)
  have hdu1 : (fd 1).val ≠ (u 1).val := fun h => hd_ne 1 (Fin.ext h)
  have hdu2 : (fd 2).val ≠ (u 2).val := fun h => hd_ne 2 (Fin.ext h)
  have hi0 : (fc 0).val = a.val ↔ (fd 0).val = a.val :=
    ⟨fun h => congrArg Fin.val ((hiff 0).mp (Fin.ext h)), fun h => congrArg Fin.val ((hiff 0).mpr (Fin.ext h))⟩
  have hi1 : (fc 1).val = a.val ↔ (fd 1).val = a.val :=
    ⟨fun h => congrArg Fin.val ((hiff 1).mp (Fin.ext h)), fun h => congrArg Fin.val ((hiff 1).mpr (Fin.ext h))⟩
  have hi2 : (fc 2).val = a.val ↔ (fd 2).val = a.val :=
    ⟨fun h => congrArg Fin.val ((hiff 2).mp (Fin.ext h)), fun h => congrArg Fin.val ((hiff 2).mpr (Fin.ext h))⟩
  intro x
  apply Fin.ext
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> omega

lemma derangement_dichotomy (u fc : Fin 3 → Fin 3) (hu : Function.Injective u)
    (hfc : Function.Injective fc) (hc_ne : ∀ x, fc x ≠ u x) :
    (∀ x, fc x = cyc1 (u x)) ∨ (∀ x, fc x = cyc2 (u x)) := by
  have hu01 : (u 0).val ≠ (u 1).val := fun h => by have := hu (Fin.ext h); omega
  have hu02 : (u 0).val ≠ (u 2).val := fun h => by have := hu (Fin.ext h); omega
  have hu12 : (u 1).val ≠ (u 2).val := fun h => by have := hu (Fin.ext h); omega
  have hc01 : (fc 0).val ≠ (fc 1).val := fun h => by have := hfc (Fin.ext h); omega
  have hc02 : (fc 0).val ≠ (fc 2).val := fun h => by have := hfc (Fin.ext h); omega
  have hc12 : (fc 1).val ≠ (fc 2).val := fun h => by have := hfc (Fin.ext h); omega
  have hcu0 : (fc 0).val ≠ (u 0).val := fun h => hc_ne 0 (Fin.ext h)
  have hcu1 : (fc 1).val ≠ (u 1).val := fun h => hc_ne 1 (Fin.ext h)
  have hcu2 : (fc 2).val ≠ (u 2).val := fun h => hc_ne 2 (Fin.ext h)
  by_cases h0 : (fc 0).val = ((u 0).val + 1) % 3
  · left; intro x; apply Fin.ext; dsimp only [cyc1]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> omega
  · right; intro x; apply Fin.ext; dsimp only [cyc2]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> omega

lemma stepColor_inj (b : Bool) : Function.Injective (stepColor b) := by
  revert b; decide

lemma stepColor_ne (b : Bool) (x : Fin 3) : stepColor b x ≠ x := by
  revert b x; decide

lemma cyc12_distinct (a : Fin 3) : a ≠ cyc1 a ∧ a ≠ cyc2 a ∧ cyc1 a ≠ cyc2 a := by
  revert a; decide

lemma part1_unique {p : ℕ} {par : Fin p → Fin (p + 1)} {σ : Fin p → Equiv.Perm (Fin 3)}
    (hpar : ∀ i, par i < i.succ)
    {c d : C p} (hc : IsLegal par σ c) (hd : IsLegal par σ d)
    {a b : Fin 3} (hpart : partOf c a = partOf d b) :
    c = d ∧ a = b := by
  have hmem_iff : ∀ v : V p, c v = a ↔ d v = b := by
    intro v
    have := Finset.ext_iff.mp hpart v
    simpa only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hab : a = b := by
    have h0 := (hmem_iff (0, a)).mp (hc.1 a)
    rw [hd.1 a] at h0
    exact h0
  subst hab
  refine ⟨?_, rfl⟩
  have hrow : ∀ (m : ℕ) (hm : m < p + 1) (x : Fin 3), c (⟨m, hm⟩, x) = d (⟨m, hm⟩, x) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm x
      cases m with
      | zero =>
        change c (0, x) = d (0, x)
        rw [hc.1 x, hd.1 x]
      | succ k =>
        let i : Fin p := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
        have hi_succ : (⟨k + 1, hm⟩ : Fin (p + 1)) = i.succ := rfl
        rw [hi_succ]
        have hlt : (par i).val < k + 1 := hpar i
        have hpar_eq : ∀ z : Fin 3, c (par i, z) = d (par i, z) :=
          fun z => ih (par i).val hlt (par i).isLt z
        let u : Fin 3 → Fin 3 := fun z => c (par i, z)
        let fc : Fin 3 → Fin 3 := fun z => c (i.succ, σ i z)
        let fd : Fin 3 → Fin 3 := fun z => d (i.succ, σ i z)
        have hu_inj : Function.Injective u := hc.2.1 (par i)
        have hfc_inj : Function.Injective fc := (hc.2.1 i.succ).comp (σ i).injective
        have hfd_inj : Function.Injective fd := (hd.2.1 i.succ).comp (σ i).injective
        have hfc_ne : ∀ z, fc z ≠ u z := fun z h => hc.2.2 i z h.symm
        have hfd_ne : ∀ z, fd z ≠ u z := by
          intro z h
          dsimp only [fd, u] at h
          rw [hpar_eq z] at h
          exact hd.2.2 i z h.symm
        have hiff_a : ∀ z, fc z = a ↔ fd z = a := fun z => hmem_iff (i.succ, σ i z)
        have heq_f := derangement_unique u fc fd a hu_inj hfc_inj hfd_inj hfc_ne hfd_ne hiff_a ((σ i).symm x)
        dsimp only [fc, fd] at heq_f
        rwa [(σ i).apply_symm_apply] at heq_f
  funext ⟨k, x⟩
  exact hrow k.val k.isLt x

def buildRow {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) :
    ∀ m : ℕ, m < p + 1 → Fin 3 → Fin 3
  | 0, _, a => a
  | k + 1, hm, a =>
    let i : Fin p := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
    stepColor (bits i) (buildRow par σ hpar bits (par i).val (par i).isLt ((σ i).symm a))
termination_by m => m
decreasing_by
  have h := hpar ⟨k, Nat.lt_of_succ_lt_succ hm⟩
  change (par ⟨k, Nat.lt_of_succ_lt_succ hm⟩).val < k + 1 at h
  omega

lemma buildRow_zero {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) (hm : 0 < p + 1) (a : Fin 3) :
    buildRow par σ hpar bits 0 hm a = a := by
  conv_lhs => unfold buildRow

lemma buildRow_succ {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) (i : Fin p) (a : Fin 3) :
    buildRow par σ hpar bits (i.val + 1) i.succ.isLt a =
      stepColor (bits i) (buildRow par σ hpar bits (par i).val (par i).isLt ((σ i).symm a)) := by
  conv_lhs => unfold buildRow

def buildColoring {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) (v : V p) : Fin 3 :=
  buildRow par σ hpar bits v.1.val v.1.isLt v.2

lemma buildColoring_legal {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) :
    IsLegal par σ (buildColoring par σ hpar bits) := by
  have hinj : ∀ (m : ℕ) (hm : m < p + 1),
      Function.Injective (fun a => buildRow par σ hpar bits m hm a) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero =>
        intro a b h
        dsimp only at h
        rw [buildRow_zero, buildRow_zero] at h
        exact h
      | succ k =>
        let i : Fin p := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
        have hlt : (par i).val < k + 1 := hpar i
        have hu_inj : Function.Injective (fun a => buildRow par σ hpar bits (par i).val (par i).isLt ((σ i).symm a)) :=
          (ih (par i).val hlt (par i).isLt).comp (σ i).symm.injective
        intro a b h
        change buildRow par σ hpar bits (i.val + 1) i.succ.isLt a =
          buildRow par σ hpar bits (i.val + 1) i.succ.isLt b at h
        rw [buildRow_succ, buildRow_succ] at h
        exact hu_inj (stepColor_inj (bits i) h)
  refine ⟨fun a => buildRow_zero par σ hpar bits (by omega) a,
    fun i => hinj i.val i.isLt, fun i a => ?_⟩
  dsimp only [buildColoring]
  change buildRow par σ hpar bits (par i).val (par i).isLt a ≠
    buildRow par σ hpar bits (i.val + 1) i.succ.isLt (σ i a)
  rw [buildRow_succ, (σ i).symm_apply_apply]
  exact (stepColor_ne (bits i) _).symm

noncomputable def readBits {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (c : C p) (i : Fin p) : Bool :=
  decide (c (i.succ, σ i 0) = cyc1 (c (par i, 0)))

lemma readBits_buildColoring {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (bits : Fin p → Bool) :
    readBits par σ (buildColoring par σ hpar bits) = bits := by
  funext i
  dsimp only [readBits, buildColoring]
  change decide (buildRow par σ hpar bits (i.val + 1) i.succ.isLt (σ i 0) =
    cyc1 (buildRow par σ hpar bits (par i).val (par i).isLt 0)) = bits i
  rw [buildRow_succ, (σ i).symm_apply_apply]
  set x0 := buildRow par σ hpar bits (par i).val (par i).isLt 0
  cases h : bits i
  · dsimp only [stepColor, Bool.false_eq_true, ↓reduceIte]
    have hne : cyc2 x0 ≠ cyc1 x0 := by
      intro heq; have hv := congrArg Fin.val heq; dsimp only [cyc1, cyc2] at hv; omega
    exact decide_eq_false hne
  · dsimp only [stepColor, ↓reduceIte]
    exact decide_eq_true rfl

lemma buildColoring_readBits {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) {c : C p} (hc : IsLegal par σ c) :
    buildColoring par σ hpar (readBits par σ c) = c := by
  have hrow : ∀ (m : ℕ) (hm : m < p + 1) (a : Fin 3),
      buildRow par σ hpar (readBits par σ c) m hm a = c (⟨m, hm⟩, a) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm a
      cases m with
      | zero =>
        rw [buildRow_zero]
        exact (hc.1 a).symm
      | succ k =>
        let i : Fin p := ⟨k, Nat.lt_of_succ_lt_succ hm⟩
        have hlt : (par i).val < k + 1 := hpar i
        change buildRow par σ hpar (readBits par σ c) (i.val + 1) i.succ.isLt a = c (i.succ, a)
        rw [buildRow_succ, ih (par i).val hlt (par i).isLt ((σ i).symm a)]
        let u : Fin 3 → Fin 3 := fun x => c (par i, x)
        let fc : Fin 3 → Fin 3 := fun x => c (i.succ, σ i x)
        have hu_inj : Function.Injective u := hc.2.1 (par i)
        have hfc_inj : Function.Injective fc := (hc.2.1 i.succ).comp (σ i).injective
        have hfc_ne : ∀ x, fc x ≠ u x := fun x h => hc.2.2 i x h.symm
        have hdich := derangement_dichotomy u fc hu_inj hfc_inj hfc_ne
        dsimp only [readBits]
        change stepColor (decide (fc 0 = cyc1 (u 0))) (u ((σ i).symm a)) = c (i.succ, a)
        rcases hdich with h1 | h2
        · have h0 : fc 0 = cyc1 (u 0) := h1 0
          have hx : fc ((σ i).symm a) = cyc1 (u ((σ i).symm a)) := h1 ((σ i).symm a)
          dsimp only [fc] at hx
          rw [(σ i).apply_symm_apply] at hx
          rw [decide_eq_true h0]
          dsimp only [stepColor, ↓reduceIte]
          exact hx.symm
        · have h0 : fc 0 = cyc2 (u 0) := h2 0
          have hne0 : cyc2 (u 0) ≠ cyc1 (u 0) := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only [cyc1, cyc2] at hv; omega
          have hnot : fc 0 ≠ cyc1 (u 0) := h0 ▸ hne0
          have hx : fc ((σ i).symm a) = cyc2 (u ((σ i).symm a)) := h2 ((σ i).symm a)
          dsimp only [fc] at hx
          rw [(σ i).apply_symm_apply] at hx
          rw [decide_eq_false hnot]
          dsimp only [stepColor, Bool.false_eq_true, ↓reduceIte]
          exact hx.symm
  funext ⟨k, a⟩
  exact hrow k.val k.isLt a

lemma card_legalSet {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) :
    (legalSet par σ).card = 2 ^ p := by
  have hbij : (legalSet par σ).card = (Finset.univ : Finset (Fin p → Bool)).card := by
    refine Finset.card_bij (fun c _ => readBits par σ c) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c1 hc1 c2 hc2 heq
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      rw [← buildColoring_readBits par σ hpar h1, ← buildColoring_readBits par σ hpar h2, heq]
    · intro bits _
      refine ⟨buildColoring par σ hpar bits,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, buildColoring_legal par σ hpar bits⟩,
        readBits_buildColoring par σ hpar bits⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

lemma fin2_not_three_distinct (x y z : Fin 2) : ¬(x ≠ y ∧ x ≠ z ∧ y ≠ z) := by
  revert x y z; decide

lemma two_color_other (a x y : Fin 3) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y) :
    (if x = cyc1 a then (0 : Fin 2) else 1) ≠ (if y = cyc1 a then (0 : Fin 2) else 1) := by
  revert a x y hxa hya hxy; decide

lemma inv3_props (x0 x1 x2 : Fin 3) (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) :
    let inv := fun y : Fin 3 => if y = x0 then (0 : Fin 3) else if y = x1 then 1 else 2
    inv x0 = 0 ∧ inv x1 = 1 ∧ inv x2 = 2 ∧ Function.Injective inv := by
  revert x0 x1 x2 h01 h02 h12; decide

lemma works_iff {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (F : Finset (Finset (V p))) :
    Works par σ F ↔ ∀ c ∈ legalSet par σ, ∃ a : Fin 3, partOf c a ∈ F := by
  constructor
  · intro hw c hc_mem
    have hc : IsLegal par σ c := (Finset.mem_filter.mp hc_mem).2
    let Gc : SimpleGraph (V p) :=
      { Adj := fun x y => c x ≠ c y
        symm := ⟨fun _ _ h => Ne.symm h⟩
        loopless := ⟨fun _ h => h rfl⟩ }
    have hExt : Ext par σ Gc := ⟨fun i a b hab h => hab (hc.2.1 i h), hc.2.2⟩
    obtain ⟨A, hAF, hA_ind, b, hb⟩ := (hw Gc hExt).mp ⟨c, fun _ _ h => h⟩
    have hA_same : ∀ x ∈ A, ∀ y ∈ A, c x = c y :=
      fun x hx y hy => Classical.not_not.mp (hA_ind x hx y hy)
    have hno3 : ∀ x y z : V p, x ∉ A → y ∉ A → z ∉ A → ¬(c x ≠ c y ∧ c x ≠ c z ∧ c y ≠ c z) := by
      intro x y z hx hy hz ⟨hxy, hxz, hyz⟩
      exact fin2_not_three_distinct (b x) (b y) (b z)
        ⟨hb x hx y hy hxy, hb x hx z hz hxz, hb y hy z hz hyz⟩
    have hroot_mem : (0, (0 : Fin 3)) ∈ A ∨ (0, (1 : Fin 3)) ∈ A ∨ (0, (2 : Fin 3)) ∈ A := by
      by_contra hnot
      push_neg at hnot
      apply hno3 (0, 0) (0, 1) (0, 2) hnot.1 hnot.2.1 hnot.2.2
      rw [hc.1 0, hc.1 1, hc.1 2]
      decide
    have hex_a : ∃ a : Fin 3, ((0 : Fin (p + 1)), a) ∈ A := by
      rcases hroot_mem with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    rcases hex_a with ⟨a, haA⟩
    refine ⟨a, ?_⟩
    have hEq : partOf c a = A := by
      ext v
      simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcv
        by_contra hvA
        let a1 := cyc1 a
        let a2 := cyc2 a
        have ⟨hne1, hne2, hne12⟩ := cyc12_distinct a
        have ha1_not : ((0 : Fin (p + 1)), a1) ∉ A := by
          intro h1
          have := hA_same (0, a) haA (0, a1) h1
          rw [hc.1 a, hc.1 a1] at this
          exact hne1 this
        have ha2_not : ((0 : Fin (p + 1)), a2) ∉ A := by
          intro h2
          have := hA_same (0, a) haA (0, a2) h2
          rw [hc.1 a, hc.1 a2] at this
          exact hne2 this
        apply hno3 v (0, a1) (0, a2) hvA ha1_not ha2_not
        rw [hcv, hc.1 a1, hc.1 a2]
        exact ⟨hne1, hne2, hne12⟩
      · intro hvA
        have := hA_same v hvA (0, a) haA
        rwa [hc.1 a] at this
    rwa [hEq]
  · intro hF G hExt
    constructor
    · rintro ⟨c0, hc0⟩
      have h01 : c0 (0, 0) ≠ c0 (0, 1) := hc0 (0, 0) (0, 1) (hExt.1 0 0 1 (by decide))
      have h02 : c0 (0, 0) ≠ c0 (0, 2) := hc0 (0, 0) (0, 2) (hExt.1 0 0 2 (by decide))
      have h12 : c0 (0, 1) ≠ c0 (0, 2) := hc0 (0, 1) (0, 2) (hExt.1 0 1 2 (by decide))
      let inv := fun y : Fin 3 => if y = c0 (0, 0) then (0 : Fin 3) else if y = c0 (0, 1) then 1 else 2
      have ⟨hi0, hi1, hi2, hinv_inj⟩ := inv3_props (c0 (0, 0)) (c0 (0, 1)) (c0 (0, 2)) h01 h02 h12
      let c : C p := fun v => inv (c0 v)
      have hc_prop : ∀ x y : V p, G.Adj x y → c x ≠ c y :=
        fun x y hadj heq => hc0 x y hadj (hinv_inj heq)
      have hc_leg : IsLegal par σ c := by
        refine ⟨?_, ?_, ?_⟩
        · intro a
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
          · exact hi0
          · exact hi1
          · exact hi2
        · intro i a1 a2 heq
          by_contra hne
          exact hc_prop (i, a1) (i, a2) (hExt.1 i a1 a2 hne) heq
        · intro i a
          exact hc_prop (par i, a) (i.succ, σ i a) (hExt.2 i a)
      obtain ⟨a, haF⟩ := hF c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_leg⟩)
      refine ⟨partOf c a, haF, ?_, ?_⟩
      · intro x hx y hy hadj
        simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact hc_prop x y hadj (hx.trans hy.symm)
      · refine ⟨fun v => if c v = cyc1 a then 0 else 1, fun x hx y hy hadj => ?_⟩
        simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        exact two_color_other a (c x) (c y) hx hy (hc_prop x y hadj)
    · rintro ⟨A, _, hA_ind, b, hb⟩
      let c : C p := fun v => if v ∈ A then 2 else ⟨(b v).val, by have := (b v).isLt; omega⟩
      refine ⟨c, fun x y hadj => ?_⟩
      dsimp only [c]
      split_ifs with hx hy hy
      · exact (hA_ind x hx y hy hadj).elim
      · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := (b y).isLt; omega
      · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; have := (b x).isLt; omega
      · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
        exact hb x hx y hy hadj (Fin.ext hv)

lemma card_ge_of_works {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (F : Finset (Finset (V p))) (hw : Works par σ F) :
    2 ^ p ≤ F.card := by
  have hF := (works_iff par σ F).mp hw
  let ch : C p → Fin 3 := fun c =>
    if h : ∃ a : Fin 3, partOf c a ∈ F then Classical.choose h else 0
  have hch_mem : ∀ c ∈ legalSet par σ, partOf c (ch c) ∈ F := by
    intro c hc
    have hex := hF c hc
    dsimp only [ch]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hinj : Set.InjOn (fun c => partOf c (ch c)) (legalSet par σ : Set (C p)) := by
    intro c1 hc1 c2 hc2 heq
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    exact (part1_unique hpar h1 h2 heq).1
  have hsub : (legalSet par σ).image (fun c => partOf c (ch c)) ⊆ F :=
    Finset.image_subset_iff.mpr hch_mem
  calc 2 ^ p = (legalSet par σ).card := (card_legalSet par σ hpar).symm
    _ = ((legalSet par σ).image (fun c => partOf c (ch c))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ F.card := Finset.card_le_card hsub

lemma works_and_card_iff {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) (F : Finset (Finset (V p))) :
    Works par σ F ∧ F.card = 2 ^ p ↔
      ∃ choice : C p → Fin 3, F = (legalSet par σ).image (fun c => partOf c (choice c)) := by
  constructor
  · rintro ⟨hw, hcard⟩
    have hF := (works_iff par σ F).mp hw
    let ch : C p → Fin 3 := fun c =>
      if h : ∃ a : Fin 3, partOf c a ∈ F then Classical.choose h else 0
    have hch_mem : ∀ c ∈ legalSet par σ, partOf c (ch c) ∈ F := by
      intro c hc
      have hex := hF c hc
      dsimp only [ch]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have hinj : Set.InjOn (fun c => partOf c (ch c)) (legalSet par σ : Set (C p)) := by
      intro c1 hc1 c2 hc2 heq
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      exact (part1_unique hpar h1 h2 heq).1
    have hsub : (legalSet par σ).image (fun c => partOf c (ch c)) ⊆ F :=
      Finset.image_subset_iff.mpr hch_mem
    have himg_card : ((legalSet par σ).image (fun c => partOf c (ch c))).card = 2 ^ p := by
      rw [Finset.card_image_of_injOn hinj, card_legalSet par σ hpar]
    refine ⟨ch, (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩
  · rintro ⟨choice, rfl⟩
    have hinj : Set.InjOn (fun c => partOf c (choice c)) (legalSet par σ : Set (C p)) := by
      intro c1 hc1 c2 hc2 heq
      have h1 := (Finset.mem_filter.mp hc1).2
      have h2 := (Finset.mem_filter.mp hc2).2
      exact (part1_unique hpar h1 h2 heq).1
    refine ⟨?_, ?_⟩
    · rw [works_iff]
      intro c hc
      exact ⟨choice c, Finset.mem_image_of_mem _ hc⟩
    · rw [Finset.card_image_of_injOn hinj, card_legalSet par σ hpar]

lemma card_optimal_banks {p : ℕ} (par : Fin p → Fin (p + 1)) (σ : Fin p → Equiv.Perm (Fin 3))
    (hpar : ∀ i, par i < i.succ) :
    ((Finset.univ : Finset (Finset (Finset (V p)))).filter
      (fun F => Works par σ F ∧ F.card = 2 ^ p)).card = 3 ^ (2 ^ p) := by
  let L := legalSet par σ
  let Opt := (Finset.univ : Finset (Finset (Finset (V p)))).filter
    (fun F => Works par σ F ∧ F.card = 2 ^ p)
  let mkBank : (↥L → Fin 3) → Finset (Finset (V p)) :=
    fun g => L.attach.image (fun c => partOf c.1 (g c))
  have hmk_eq : ∀ g : ↥L → Fin 3,
      mkBank g = L.image (fun c => partOf c (if hc : c ∈ L then g ⟨c, hc⟩ else 0)) := by
    intro g
    ext A
    simp only [mkBank, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [dif_pos hc]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [dif_pos hc]
  have hbij : Opt.card = (Finset.univ : Finset (↥L → Fin 3)).card := by
    refine (Finset.card_bij (fun g _ => mkBank g) ?_ ?_ ?_).symm
    · intro g _
      simp only [Opt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [works_and_card_iff par σ hpar]
      exact ⟨fun c => if hc : c ∈ L then g ⟨c, hc⟩ else 0, hmk_eq g⟩
    · intro g1 _ g2 _ heq
      funext ⟨c, hc⟩
      have hmem1 : partOf c (g1 ⟨c, hc⟩) ∈ mkBank g1 :=
        Finset.mem_image_of_mem _ (Finset.mem_attach L ⟨c, hc⟩)
      rw [heq] at hmem1
      rcases Finset.mem_image.mp hmem1 with ⟨⟨c', hc'⟩, _, hpart⟩
      have h1 := (Finset.mem_filter.mp hc).2
      have h2 := (Finset.mem_filter.mp hc').2
      obtain ⟨hce, hae⟩ := part1_unique hpar h2 h1 hpart
      subst hce
      exact hae.symm
    · intro F hF
      simp only [Opt, Finset.mem_filter, Finset.mem_univ, true_and] at hF
      obtain ⟨choice, hF_eq⟩ := (works_and_card_iff par σ hpar F).mp hF
      refine ⟨fun c => choice c.1, Finset.mem_univ _, ?_⟩
      rw [hmk_eq, hF_eq]
      refine Finset.image_congr (fun c hc => ?_)
      have hc' : c ∈ L := hc
      rw [dif_pos hc']
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    card_legalSet par σ hpar]

end PEqualNP.Outside.L_meta_61222

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_61222 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (p : Nat) (par : Fin p → Fin (p+1)) (σ : Fin p → Equiv.Perm (Fin 3)),
  (∀ i, par i < i.succ) →
  let V := Fin (p+1) × Fin 3
  let C := V → Fin 3
  let ext := fun (G : SimpleGraph V) =>
    (∀ i a b, a ≠ b → G.Adj (i,a) (i,b)) ∧
    (∀ i a, G.Adj (par i,a) (i.succ,σ i a))
  let legal := (Finset.univ : Finset C).filter (fun c =>
    (∀ a, c (0,a) = a) ∧
    (∀ i, Function.Injective (fun a => c (i,a))) ∧
    (∀ i a, c (par i,a) ≠ c (i.succ,σ i a)))
  let part := fun (c : C) (a : Fin 3) => Finset.univ.filter (fun v : V => c v = a)
  let works := fun (F : Finset (Finset V)) =>
    ∀ G : SimpleGraph V, ext G →
      ((∃ c : C, ∀ x y, G.Adj x y → c x ≠ c y) ↔
       ∃ A ∈ F, (∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) ∧
         ∃ b : V → Fin 2, ∀ x ∉ A, ∀ y ∉ A, G.Adj x y → b x ≠ b y)
  (∀ c ∈ legal, ∀ d ∈ legal, ∀ a b, part c a = part d b → c = d ∧ a = b) ∧
  (∀ F, works F ↔ ∀ c ∈ legal, ∃ a, part c a ∈ F) ∧
  (∀ F, works F → 2^p ≤ F.card) ∧
  (∀ F, works F ∧ F.card = 2^p ↔
    ∃ choice : C → Fin 3, F = legal.image (fun c => part c (choice c))) ∧
  ((Finset.univ : Finset (Finset (Finset V))).filter
    (fun F => works F ∧ F.card = 2^p)).card = 3^(2^p) := by
  intro p par σ hpar V C ext legal part works
  have hpart_eq : part = PEqualNP.Outside.L_meta_61222.partOf (p := p) := by
    funext c a
    apply Finset.ext; intro v
    simp only [part, PEqualNP.Outside.L_meta_61222.partOf, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlegal_eq : legal = PEqualNP.Outside.L_meta_61222.legalSet par σ := by
    apply Finset.ext; intro c
    simp only [legal, PEqualNP.Outside.L_meta_61222.legalSet,
      PEqualNP.Outside.L_meta_61222.IsLegal, Finset.mem_filter, Finset.mem_univ, true_and]
  have hworks_eq : works = PEqualNP.Outside.L_meta_61222.Works par σ := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc d hd a b hp
    have hc' : PEqualNP.Outside.L_meta_61222.IsLegal par σ c := by
      rw [hlegal_eq] at hc
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hc |>.2
    have hd' : PEqualNP.Outside.L_meta_61222.IsLegal par σ d := by
      rw [hlegal_eq] at hd
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hd |>.2
    rw [hpart_eq] at hp
    exact PEqualNP.Outside.L_meta_61222.part1_unique hpar hc' hd' hp
  · intro F
    rw [hworks_eq, hlegal_eq, hpart_eq]
    exact PEqualNP.Outside.L_meta_61222.works_iff par σ F
  · intro F hw
    rw [hworks_eq] at hw
    exact PEqualNP.Outside.L_meta_61222.card_ge_of_works par σ hpar F hw
  · intro F
    rw [hworks_eq, hlegal_eq, hpart_eq]
    refine (PEqualNP.Outside.L_meta_61222.works_and_card_iff par σ hpar F).trans ?_
    refine exists_congr (fun choice => ?_)
    constructor <;> rintro rfl <;> (apply Finset.ext; intro A; simp only [Finset.mem_image]; rfl)
  · convert PEqualNP.Outside.L_meta_61222.card_optimal_banks par σ hpar using 1
    congr 1
    apply Finset.ext; intro F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hworks_eq]
